#!/usr/bin/env python3
""
import json, sys, time, os
AR = sys.argv[:]
import pm_leafserver_v1 as PL  # noqa: E402
sys.argv = AR
import fast_on; fast_on.on(PL)  # noqa: E402
if os.environ.get('PF_MF', '1') == '1':
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    try: import mixtm4_fast_v3 as _MF; _MF.install()
    except (ImportError, OSError) as q: print('no C arithmetic', q, file=sys.stderr)
import numpy as np  # noqa: E402
import ff_server_h2_v1 as FF  # noqa: E402  (helpers kits, places, coefs, pack)
RS, T_, C_, CE = PL.RS, PL.RS.T_, PL.RS.C_, PL.RS.CE
ROWS, ROUT = RS.PRG['RowsFM1']; NU = 11


def mul_block(p, A1, x, A2, y):
    L = len(p); return p + [('m', A1, A2), ('m', x, y), ('m', 0, L + 1), ('a', L, L + 2), ('m', A1, y), ('m', x, A2), ('a', L + 4, L + 5)], L + 3, L + 6


def pow_emit(A, x, j, p):
    if j == 0: return p, A, x
    p, P, Q = pow_emit(A, x, j - 1, p); return mul_block(p, P, Q, A, x)


def step(kind, img, p, ins):
    ""
    L = len(p); get = lambda a: img[a] if a < len(img) else (0, None); t = ins[0]  # noqa: E731
    if t == 'v':
        i = ins[1]
        if i < 3: return p + [('v', i)], (L, None)
        if i < 9:
            kd = kind[i - 3]
            if kd == 'zero': return p + [('v', i)], (L, None)
            if kd == 'one': return p + [('v', i), ('c', 1, 0)], (L, L + 1)
            return p + [('v', i), ('v', 9 + kd[1])], (L, L + 1)
        return p + [('c', 0, 0)], (L, None)
    if t == 'c': return p + [('c', ins[1], ins[2])], (L, None)
    if t == 'd': return p + [('d', ins[1], ins[2], ins[3])], (L, None)
    if t in ('a', 's', 'm'):
        (A1, x), (A2, y) = get(ins[1]), get(ins[2])
        if t == 'a':
            if x is None and y is None: return p + [('a', A1, A2)], (L, None)
            if y is None: return p + [('a', A1, A2)], (L, x)
            if x is None: return p + [('a', A1, A2)], (L, y)
            return p + [('a', A1, A2), ('a', x, y)], (L, L + 1)
        if t == 's':
            if x is None and y is None: return p + [('s', A1, A2)], (L, None)
            if y is None: return p + [('s', A1, A2)], (L, x)
            if x is None: return p + [('s', A1, A2), ('n', y)], (L, L + 1)
            return p + [('s', A1, A2), ('s', x, y)], (L, L + 1)
        if x is None and y is None: return p + [('m', A1, A2)], (L, None)
        if y is None: return p + [('m', A1, A2), ('m', x, A2)], (L, L + 1)
        if x is None: return p + [('m', A1, A2), ('m', A1, y)], (L, L + 1)
        p2, A, B = mul_block(p, A1, x, A2, y); return p2, (A, B)
    if t == 'n':
        A1, x = get(ins[1]); return (p + [('n', A1)], (L, None)) if x is None else (p + [('n', A1), ('n', x)], (L, L + 1))
    if t == 'k':
        A1, x = get(ins[1]); return (p + [('k', A1, ins[2], ins[3])], (L, None)) if x is None else (p + [('k', A1, ins[2], ins[3]), ('k', x, ins[2], ins[3])], (L, L + 1))
    if t == 'p':
        A1, x = get(ins[1]); m = ins[2]
        if x is None: return p + [('p', A1, m)], (L, None)
        if m == 0: return p + [('c', 1, 0)], (L, None)
        p2, P, Q = pow_emit(A1, x, m - 1, p); return p2, (P, Q)
    raise ValueError(ins)


PP = {}


def prog(xi):
    if xi not in PP:
        kind = ['zero' if j == 0 else 'one' if j == xi else ('var', j - 1 if j < xi else j - 2) for j in range(6)]; p, img = [('v', 13)], []
        for ins in ROWS: p, im = step(kind, img, p, tuple(ins)); img.append(im)
        PP[xi] = p, [img[o][0] for o in ROUT] + [img[o][1] for o in ROUT if img[o][1] is not None]
        assert len(PP[xi][1]) == NU
    return PP[xi]


def feval(P, O, par, u):
    """values and Jacobian of the pair system in floating point"""
    R = []; ev = list(par) + list(u); Z = np.zeros(NU, complex)
    for ins in P:
        t = ins[0]
        if t == 'v':
            i = ins[1]; v = ev[i] if i < len(ev) else 0; g = Z
            if 3 <= i < 3 + NU: g = Z.copy(); g[i - 3] = 1
        elif t == 'c': v, g = complex(ins[1], ins[2]), Z
        elif t == 'd': v, g = complex(ins[1], ins[2]) / 2.0 ** ins[3], Z
        elif t == 'a': v, g = R[ins[1]][0] + R[ins[2]][0], R[ins[1]][1] + R[ins[2]][1]
        elif t == 's': v, g = R[ins[1]][0] - R[ins[2]][0], R[ins[1]][1] - R[ins[2]][1]
        elif t == 'm': v, g = R[ins[1]][0] * R[ins[2]][0], R[ins[1]][0] * R[ins[2]][1] + R[ins[2]][0] * R[ins[1]][1]
        elif t == 'n': v, g = -R[ins[1]][0], -R[ins[1]][1]
        elif t == 'k': v, g = R[ins[1]][0] * complex(ins[2], ins[3]), R[ins[1]][1] * complex(ins[2], ins[3])
        else: a, m = R[ins[1]], ins[2]; v, g = a[0] ** m, m * a[0] ** (m - 1) * a[1]
        R.append((v, g))
    return np.array([R[o][0] for o in O]), np.array([R[o][1] for o in O])


def scale(K, z): return complex(T_.tonat(0) + CE.c0(K, z[0]), CE.c0(K, z[1])) / 2.0 ** K.S
def ints(z): return int(round(z.real * 2 ** 64)), int(round(z.imag * 2 ** 64))


def serve(q):
    W, xi, pc, h = int(q.get('W', 160)), int(q['xi']), [int(v) for v in q['pc']], [int(v) for v in q['h']]; KM = PL.kit(q['K']); env = PL.models(q['env14']); Ks = FF.kits(W); P, O = prog(xi); a = dict(kind=None, why=None); one = 2 ** 64
    par = [complex(v / one) for v in pc]; u = np.array([scale(KM, env[3 + j]) for j in range(NU)]); hist = []
    for _ in range(12):
        F, J = feval(P, O, par, u); d = np.linalg.solve(J, F); u = u - d; hist.append(float(max(abs(d) / (abs(u) + 1e-30))))
        if hist[-1] < 1e-14: break
    F, J = feval(P, O, par, u); Y0 = np.linalg.inv(J); a['newton'] = hist[-4:]; a['move'] = float(max(abs(u[j] - scale(KM, env[3 + j])) / (abs(u[j]) + 1e-30) for j in range(NU)))
    if not hist[-1] < 1e-9: a['why'] = 'no root'; return a
    t0 = time.time(); X, Y = C_.newton(Ks, 3, NU, 8, 4, pc, h, [ints(v) for v in u], [[ints(v) for v in row] for row in Y0], P, O); a['t_newton'] = round(time.time() - t0, 2); chk = lambda r, R: C_.checkCore(Ks[12], Ks[7], Ks[8], Ks[4], 3, NU, P, O, pc, h, r[:NU], r[NU:], X, R, detail=True)[:4]  # noqa: E731
    img = lambda A, B, r: [A[i] + sum(B[i][j] * r[j] for j in range(2 * NU)) // one + 1 for i in range(2 * NU)]  # noqa: E731
    t0 = time.time(); K8, K4 = Ks[8], Ks[4]; w, n = FF.pack([FF.coefs(K8, int(p.v)) for z in X for p in z], 8); tx, pl = '(SWXC.V2.cX %d SWXC.V2.pl8a %s %d)' % (len(X), w, n), FF.places(K4); need = [0] * (2 * NU)
    for j in range(NU):
        d = T_.csub(Ks[12], T_.ccast(KM, Ks[12], env[3 + j]), T_.ccast(Ks[8], Ks[12], X[j])); need[j], need[NU + j] = T_.mag1(Ks[12], d[0]), T_.mag1(Ks[12], d[1])
    a['need'] = float(max(need) / one); last = None
    for m in (36, 44, 0):
        # the narrow radii first, then the rounded preconditioner
        r = [1] * (2 * NU); ok = False; fin = None
        o, R, mx = [], [], 1
        for z in Y:
            t = max(0, 64 - m) if m else 0; qq = [[(c + (1 << t >> 1)) >> t for c in FF.coefs(K4, int(p.v))] for y in z for p in y]; o.append((t, qq)); v = [T_.PM(sum((c << t) << p for c, p in zip(cc, pl)), 0, 0) for cc in qq]; R.append([(v[2 * i], v[2 * i + 1]) for i in range(len(v) // 2)])
        for _ in range(14):
            ok, wr, A, B = chk(r, R)
            if ok: break
            r = [max(p, (9 * q_) // 8 + 4) for p, q_ in zip(r, img(A, B, r))]
            if max(r) > 1 << 62: break
        a.setdefault('tight', []).append(['%d' % m, bool(ok), float(max(r) / one), float(wr)])
        fl = r if ok else [1] * (2 * NU); w0 = [max(p + (p >> 20) + 4096, q_) for p, q_ in zip(need, fl)]; rad, steps, fin = list(w0), [], None; TOL = float(q.get('tol', 3e-9))
        for _ in range(16):
            if max(rad) / one < TOL: break
            _o, wr, A, B = chk(rad, R); last = float(wr); nd = img(A, B, rad); s_ = [max(min(p, q_), t) for p, q_, t in zip(rad, nd, fl)]
            if max(s_) < 0.7 * max(rad) or not steps and any(p < 0.97 * q_ for p, q_ in zip(s_, rad)) or any(p < 0.5 * q_ and q_ / one > TOL for p, q_ in zip(s_, rad)): steps.append(['N', s_]); rad = s_; continue
            hm = [(v + 1) // 2 for v in rad]; _o, _w, A1, B1 = chk(hm, R); s_ = [max(min(rad[i], A[i] + sum((B[i][j] + B1[i][j]) * rad[j] for j in range(2 * NU)) // (2 * one) + 1), fl[i]) for i in range(2 * NU)]
            if any(p < 0.9 * q_ and q_ / one > TOL for p, q_ in zip(s_, rad)): steps.append(['H', hm, s_]); rad = s_; continue
            break
        a['steps_n'] = [z[0] for z in steps]; a['tube'] = [float(max(w0) / one), float(max(rad) / one)]
        if steps and (max(rad) < 0.5 * max(w0)): fin = rad; tight = fl; break
    a['t_rest'] = round(time.time() - t0, 2); a['last'] = last
    if not fin: a['why'] = 'wide %s' % last; return a
    iv = lambda v: [int(x) for x in v]; XR = CE.xR(Ks[12], Ks[8], X); env2 = CE.envMof(Ks[12], KM, NU, pc, h, fin[:NU], fin[NU:], XR); mod = lambda z: [[int(p.v), int(p.e), int(p.bd)] for p in z]  # noqa: E731
    a.update(kind='pf', pc=pc, h=h, rR=iv(tight[:NU]), rI=iv(tight[NU:]), st0=iv(w0), steps=[[s[0]] + [iv(v) for v in s[1:]] for s in steps], bR=iv(fin[:NU]), bI=iv(fin[NU:]), nwX=tx, nwY='(SWXC.V2.cY %d SWXC.V2.pl4a [%s])' % (len(o), ', '.join('(%d, %s, %d)' % ((t,) + FF.pack(qq, 4)) for t, qq in o)), env=[mod(z) for z in env2], num=[float(max(fin) / one), float(max(w0) / one)])
    return a


if __name__ == '__main__':
    PL._out.write(json.dumps(dict(ready=1)) + '\n'); PL._out.flush()
    for ln in PL._stdin:
        if not ln.strip(): continue
        t0 = time.process_time()
        try:
            q = json.loads(ln)
            if q.get('op') == 'quit': break
            a = serve(q)
        except Exception as ex:  # noqa: BLE001
            import traceback; a = dict(kind=None, why='error %s %s' % (type(ex).__name__, str(ex)[:300]), tb=traceback.format_exc()[-1500:])
        a['cpu'] = round(time.process_time() - t0, 2); PL._out.write(json.dumps(a) + '\n'); PL._out.flush()
