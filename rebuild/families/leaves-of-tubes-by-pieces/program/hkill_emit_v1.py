import sys, math, json, os, time
sys.dont_write_bytecode = True
import numpy as np
import hmod_emit_v3 as V
V.NRM = 1
import hprog_v6 as HP
from hmod_emit_v3 import E, EC, K, T64, T80, T144, ONE, MON, W9, root_poly, add3, sub3, cheb, base, gm
from hmod_emit_v3 import Ev as Ev_
SC = 24; DG = 3; MD = [m for m in MON if sum(m) <= DG]; ch6 = cheb(6); NODE = np.array([(a, b, c) for a in ch6 for b in ch6 for c in ch6] + [(0., 0., 0.)]); PMA = np.array([[t[0] ** m[0] * t[1] ** m[1] * t[2] ** m[2] for m in MON] for t in NODE]); PMD = PMA[:, [MON.index(m) for m in MD]]; PIN = np.linalg.pinv(PMD[:-1]); CEN = len(NODE) - 1
_c8 = cheb(8); NODE8 = np.array([(a, b, c) for a in _c8 for b in _c8 for c in _c8]); PM8 = np.array([[t[0] ** m[0] * t[1] ** m[1] * t[2] ** m[2] for m in MON] for t in NODE8]); PI8 = np.linalg.pinv(PM8)
ROOTP = [[((c, 0), l) for c, l in t] for _, t in HP.prog(HP.ROOT, HP.NM)]; BASEP = [[((c, 0), l) for c, l in t] for _, t in HP.prog(HP.BASE, HP.NM)]; SIDES = {s: HP.side(s) for s in 'XW'}; PRG = {s: [[((c, 0), l) for c, l in t] for _, t in SIDES[s][1]] for s in 'XW'}; NC = HP.NC; M1, M2, M3 = 10, 11, 12; PIV = [0, 2, 3, 4, 5, 7]
PV = dict(X=[0, 2, 3, 4, 5, 7], W=[2, 5, 3, 4, 0, 7]); PICK = [10] + list(range(37, 45)) + [51]
QU = {s: {n: [(num[0][0], HP.idx(num[0][1]), HP.idx(den)) for num, den in HP.QUO[s][n][:3]] for n in ('Y3', 'Y1', 'R')} for s in 'XW'}
isq = math.isqrt


class Tw:

    def __init__(o, c):
        o.c = c; s = o.s = Ev_(c); o.A, o.T, o.P = s.A, s.T, s.P; o.a = np.array(s.a); o.b = np.array(s.b); o.dg = c['degUsed']
    def mono(o, e): return float(np.prod(o.a ** np.array(e, float)))
    def ent(o, R, I, e, pr, pi, rd): return (R, I, tuple(e), (K.unpackOneP9_L2Box(o.dg, rd, pr), K.unpackOneP9_L2Box(o.dg, rd, pi)))
    def tabs(o, mx): return K.powTabs(o.A, o.T.c, mx)
    def op(o, env, t, KK, F, tb):

        kk = KK[0] ** 2 + KK[1] ** 2; out = K.CZERO; A = o.A
        if kk == 0: return None
        for co, l in reversed(t):
            u = (1, 0); e = ONE
            for j in reversed(l): u = gm(env[j][:2], u); e = add3(env[j][2], e)
            q = gm(gm(co, u), (KK[0], -KK[1])); dn = kk << (64 * len(l)); q1, q2 = (q[0] << 128) // dn, (q[1] << 128) // dn
            if max(abs(q1), abs(q2)) >= 1 << 200 or any(a < b for a, b in zip(e, F)): return None
            z = (o.T.cE(q1), o.T.cE(q2))
            for j in l: z = A.mul(z, env[j][3])
            out = K.cadd(A.L, A.mulR(K.xmon(A, tb, sub3(e, F)), z), out)
        if not (out[0][5] and out[1][5]): return None
        if len(t) > 1:
            out = A.mul(K.ONEC, out)
            if not (out[0][5] and out[1][5]): return None
        return (KK[0], KK[1], F, out)
    def shifts(o, exs, ops):

        Fs = []; mx = [0, 0, 0]
        for t in ops:
            te = [tuple(sum(exs[j][k] for j in l) for k in range(3)) for _, l in t]; F = tuple(min(e[k] for e in te) for k in range(3)) if te else ONE; Fs.append(F); exs = exs + [F] if False else exs
            for e in te: mx = [max(a, b - c) for a, b, c in zip(mx, e, F)]
        return Fs, tuple(mx)
    def run(o, env, val, ops):

        exs = [e[2] for e in env]; Fs = []; mx = [0, 0, 0]
        for t in ops:
            te = [tuple(sum(exs[j][k] for j in l) for k in range(3)) for _, l in t]; F = tuple(min(e[k] for e in te) for k in range(3)); Fs.append(F); exs.append(F)
            for e in te: mx = [max(a, b - c) for a, b, c in zip(mx, e, F)]
        env, val, st = list(env), list(val), []; tb = o.tabs(tuple(mx))
        for t, F in zip(ops, Fs):
            v = 0; big = 0
            for co, l in t:
                p = complex(*co)
                for j in l: p = p * val[j]
                v += p; big = max(big, abs(p))
            if abs(v) < 1e-6 * big: v = big
            w = complex(v) / o.mono(F); KK = (int(round(w.real * 2.0 ** 64)), int(round(w.imag * 2.0 ** 64))); e = o.op(env, t, KK, F, tb)
            if e is None: return None
            env.append(e); val.append(v); st.append((KK, F))
        return env, val, st, tuple(mx)
    def bnd(o, e, low=True):

        n2 = e[0] ** 2 + e[1] ** 2; l = isq(n2); h = l if l * l == n2 else l + 1; a, b = o.T.mag(e[3][0]), o.T.mag(e[3][1]); U = (isq(a * a + b * b) + 1) * h; L = 0
        if low:
            q = K.csub(o.A.L, e[3], K.ONEC)
            if q[0][5] and q[1][5]: L = max(0, T80 - o.T.mag(q[0])) * l
        return h, l, U, L, tuple(e[2])
    def dm(o, bt, c, l, d, w=1):

        e = ONE; n = c * w; q = 1
        for i in l: n *= bt[i][2]; e = add3(e, bt[i][4])
        for i in d: q *= bt[i][3]; e = sub3(e, bt[i][4])
        g = o.P.sg(e)
        return None if g is None or q == 0 else (n * g << 144 * len(d)) // (q << 144 * len(l)) + 1


def monom(xs, e): return np.prod(xs ** np.array(e, float), axis=1)


def fval(v, t): return sum(complex(*c) * (np.prod([v[j] for j in l], axis=0) if l else 1) for c, l in t)


def packp(g, EE, xs):

    cf = PIN @ (g / monom(xs, EE))[:-1]
    if not np.isfinite(cf).all() or abs(cf[0]) < 1e-250: return None
    R, I = EC.shortc(complex(cf[0]), 40); uc = complex(R, I) / 2.0 ** 64
    if uc == 0: return None
    dd = {t: complex(x / uc) for t, x in zip(MD, cf)}
    if max(abs(x) for x in dd.values()) > 60: return None
    for t in MON: dd.setdefault(t, 0j)
    return R, I, tuple(EE), EC.chunk(dd, MON, 0, W9, 64), EC.chunk(dd, MON, 1, W9, 64)


ONEP = EC.chunk({t: (1 + 0j if sum(t) == 0 else 0j) for t in MON}, MON, 0, W9, 64)


def upoly(chunk):
    q = []
    for t in MON: w = W9(sum(t)); f = chunk & ((1 << w) - 1); chunk >>= w; q.append((-1 if f & 1 else 1) * (f >> 1) / 2.0 ** 64)
    return np.array(q)


class Kill(Tw):
    def base13(o):

        return list(o.s.env), list(o.s.val)
    def floats13(o, xs, PM):

        c = o.c; v = [complex(c['ucR'][j], c['ucI'][j]) / 2.0 ** 64 * (PM @ upoly(c['uPolys'][2 * j]) + 1j * (PM @ upoly(c['uPolys'][2 * j + 1]))) * monom(xs, c['E'][3 * j:3 * j + 3]) for j in range(10)]
        return v + [c['rhoC'][k] / 2.0 ** 64 * monom(xs, c['G'][3 * k:3 * k + 3]) + 0j for k in range(3)]
    def rootp(o):

        def small(v): b = v[9] + v[5] - v[6]; q = np.sqrt(b * b - 4 * v[9] * v[5]); q = np.where((b * q.conj()).real < 0, -q, q); return -2 * v[5] / (b + q)
        cf = PI8 @ small(o.floats13(np.maximum(o.a + o.b * NODE8, 1e-300), PM8)); R, I = EC.shortc(complex(cf[0]), 40); uc = complex(R, I) / 2.0 ** 64; dd = {t: complex(x / uc) for t, x in zip(MON, cf)}
        return R, I, EC.chunk(dd, MON, 0, W9, 64), EC.chunk(dd, MON, 1, W9, 64), small(o.v)
    def __init__(o, c):
        Tw.__init__(o, c); o.why = ''; o.ok = False; o.xs = np.maximum(o.a + o.b * NODE, 1e-300); o.v = o.floats13(o.xs, PMA); env, val = o.base13(); R, I, pr, pi, r = o.rootp(); o.v = o.v + [r]
        a = o.run(env + [o.ent(R, I, ONE, pr, pi, 0)], val + [complex(R, I) / 2.0 ** 64 * complex(upoly(pr)[0], upoly(pi)[0])], ROOTP)
        if a is None: o.why = 'root steps'; return
        e0, v0, st0, mx0 = a; b14, b15 = o.bnd(e0[14], False), o.bnd(e0[15]); ucl = isq(R * R + I * I); g = o.P.sg(sub3(b14[4], b15[4]))
        if g is None or b15[3] == 0 or ucl == 0: o.why = 'root'; return
        rd = (b14[2] * g << 65) // (ucl * b15[3]) + 1; o.rd = rd / 2.0 ** 64
        if rd >= 1 << 63: o.why = 'root radius'; return
        q = o.run(env + [o.ent(R, I, ONE, pr, pi, rd)], v0[:14], BASEP)
        if q is None: o.why = 'base steps'; return
        o.env, o.val, st, mx = q; o.bt = [o.bnd(e) for e in o.env]
        if any(o.bt[i][3] == 0 for i in (0, 10, 11, 12)): o.why = 'base bounds'; return
        o.B = dict(R=R, I=I, pr=pr, pi=pi, rd=rd, ucl=ucl, mx0=mx0, st0=st0, b14=b14, b15=b15, mx=mx, st=st, bt=o.bt)
        for t in BASEP: o.v.append(fval(o.v, t))
        o.lz = [c['xA'][k] <= c['xB'][k] for k in range(3)]; o.Q = {}; o.ok = True

    def quo(o, k, l, d):

        LD = 1; ED = ONE
        for i in d: LD *= o.bt[i][3]; ED = add3(ED, o.bt[i][4])
        if LD == 0: return None
        el = ONE
        for i in l: el = add3(el, o.bt[i][4])
        g = k * np.prod([o.v[i] for i in l], axis=0) / np.prod([o.v[i] for i in d], axis=0); p = packp(g, sub3(el, ED), o.xs)
        if p is None: return None
        R, I, EE, pr, pi = p; n = len(o.env); vq = complex(R, I) / 2.0 ** 64 * o.mono(EE) * complex(upoly(pr)[0], upoly(pi)[0]); q = o.run(o.env + [o.ent(R, I, EE, pr, pi, 0)], o.val + [vq], [[((k, 0), l), ((-1, 0), [n] + d)]])
        if q is None: return None
        e, _, st, mx = q; b = o.bnd(e[-1], False); ucl = isq(R * R + I * I); g = o.P.sg(sub3(sub3(b[4], ED), EE))
        if g is None or ucl == 0: return None
        rd = -(-(b[2] * g << 144 * len(d) + 64) // (LD * ucl << 144))
        if rd > 1 << 63: return None
        f = o.ent(R, I, EE, pr, pi, rd); fb = o.bnd(f, False); g = o.P.sg(fb[4])
        if g is None: return None
        t2 = -(-fb[2] * g // T144); t = isq(t2); t = t if t * t >= t2 else t + 1; return dict(g=p, rd=rd, ucl=ucl, mx=mx, st=st[0], b=b, fb=fb, t=t)
    def rb(o, s, name, i):

        if (s, name, i) in o.Q: return o.Q[s, name, i]
        k, l, d = QU[s][name][i]; a = o.dm(o.bt, 1 << 64, l, d); best = None
        if a is not None: t = isq(a >> 64) + 1; best = (t, None)
        q = o.quo(k, l, d) if best is None or best[0] > 0 else None
        if q is not None and (best is None or q['t'] < best[0]): best = (q['t'], q)
        o.Q[s, name, i] = best; return best
    def t1(o, s, b):
        r = [o.rb(s, 'Y%d' % b, i) for i in range(3)]
        if None in r: return 9., None
        n = sum(x[0] for x in r); return n / 2.0 ** 32, dict(kind='t%d' % b, r=r) if n < 1 << 32 else None

    def matA(o, s):
        if (s, 'A') in o.Q: return o.Q[s, 'A']
        v = o.v + [np.ones(len(NODE)) + 0j] * 14
        for t in PRG[s]: v.append(fval(v, t))
        A = np.zeros((len(NODE), 6, 8), complex)
        for l, j, k in SIDES[s][2]: A[:, l, j] = v[k]
        o.Q[s, 'A'] = A; return A
    def flat(o, A, N, extra):

        w = np.ones(8)
        for _ in range(80): q = N @ w; w = .5 * w + .5 * q / q.max(); w /= w.max()
        lx = np.log(o.xs); l0 = lx - lx.mean(axis=0); den = (l0 ** 2).sum(axis=0); S = np.einsum('nk,nlj->klj', l0, np.log(A + 1e-300)) / np.maximum(den, 1e-30)[:, None, None]; W = A[CEN] * w[None, :]; W = (W / W.max(axis=1)[:, None]) ** 2; W[A[CEN] == 0] = 0; f = np.zeros((3, 8))
        for k in range(3):
            M = np.zeros((14, 14)); b = np.zeros(14)
            for l in range(6):
                for j in range(8):
                    if W[l, j] > 0: M[l, l] += W[l, j]; M[l, 6 + j] += W[l, j]; M[6 + j, l] += W[l, j]; M[6 + j, 6 + j] += W[l, j]; b[l] -= W[l, j] * S[k, l, j]; b[6 + j] -= W[l, j] * S[k, l, j]
            for a, c, sl in extra: M[6 + a, 6 + a] += 1; M[6 + c, 6 + c] += 1; M[6 + a, 6 + c] -= 1; M[6 + c, 6 + a] -= 1; b[6 + a] += sl[k]; b[6 + c] -= sl[k]
            q = np.linalg.solve(M + 1e-6 * np.eye(14), b)[6:]; f[k] = q - q[-1]
        f = [tuple(int(round(f[k, j])) for k in range(3)) for j in range(8)]; wc = np.array([w[j] / monom(o.xs[CEN:CEN + 1], f[j])[0] for j in range(8)]); return f, wc / wc.max()
    def hmod(o, s, mode=0):
        r = [o.rb(s, 'R', i) for i in range(3)]
        if None in r: return dict(kill=False, why='ratio')
        t0, t2, t3 = [x[0] for x in r]; a = [o.dm(o.bt, 1 << 96, [M1], [M3]), o.dm(o.bt, t0 ** 3, [], [M3])]; S = o.dm(o.bt, 1 << 64, [M3], [M2])
        if None in a or S is None: return dict(kill=False, why='forcing')
        A_ = (sum(a) >> 64) + 1; S = (S >> 64) + 1; GN = max(t2 ** 3, -(-((A_ + t3 ** 3) * S + (t2 ** 3 << 64)) // (S + T64)))
        if GN >= .97 * 2 ** 96: return dict(kill=False, why='G %.2f' % (GN / 2.0 ** 96))
        rN = -(-((t0 ** 3 + GN) << 64) // ((1 << 96) - GN)); rr = rN / 2.0 ** 64; res = dict(kill=False, r=rr, G=GN / 2.0 ** 96); A = o.matA(s); Aa = np.abs(A); m1 = o.v[M1].real; N = np.zeros((8, 8))
        for l, u in enumerate(PV[s]): N[u] = Aa[CEN, l] / Aa[CEN, l, u]; N[u, u] = 0
        N[1, 0] = N[6, 7] = rr / m1[CEN]; e1 = o.bt[M1][4]; sl = tuple(-x for x in e1); f, wc = o.flat(Aa, N, [(1, 0, sl), (6, 7, sl)]); mu = np.array([monom(o.xs, f[j]) * wc[j] for j in range(8)]); As = A * mu.T[:, None, :]
        ac = np.einsum('nlj,lj->nl', As.conj(), As[CEN]) / np.einsum('nlj,nlj->nl', As.conj(), As).real / np.sqrt((np.abs(As[CEN]) ** 2).sum(axis=1))[None, :]

        exs = [e[2] for e in o.env] + [ONE] * 6 + [tuple(x) for x in f]; T = SIDES[s][2]
        for t in PRG[s]: te = [tuple(sum(exs[i][k] for i in l) for k in range(3)) for _, l in t]; exs.append(tuple(min(e[k] for e in te) for k in range(3)))
        gs = []
        for l in range(6):
            es = [exs[k] for ll, j, k in T if ll == l]; fx = np.linalg.lstsq(np.c_[np.ones(len(NODE)), np.log(o.xs)], np.log(np.abs(ac[:, l]) + 1e-300), rcond=None)[0]; p = packp(ac[:, l], tuple(-min(e[k] for e in es) if o.lz[k] or mode == 1 else int(round(fx[1 + k])) for k in range(3)), o.xs)
            if p is None: return dict(res, why='row factor')
            gs.append(p)
        for j in range(8): gs.append((max(1, int(wc[j] * 2.0 ** 64)), 0, tuple(f[j]), ONEP, 0))
        q = o.run(o.env + [o.ent(*p, 0) for p in gs], o.val + [complex(p[0], p[1]) / 2.0 ** 64 * o.mono(p[2]) * complex(upoly(p[3])[0], upoly(p[4])[0] if p[4] else 0) for p in gs], PRG[s])
        if q is None: return dict(res, why='side steps')
        env, val, st, mx = q; Bc = np.zeros((6, 8), complex)
        for l, j, k in T: Bc[l, j] = val[k]
        try: Di = np.linalg.inv(Bc[:, PIV])
        except np.linalg.LinAlgError: return dict(res, why='singular')
        Dm = [[(int(round(z.real * 2 ** SC)), int(round(z.imag * 2 ** SC))) for z in row] for row in Di]; ops = []
        for i in range(6):
            for j in range(8): ops.append(([((1 << SC, 0), [])] if PIV[i] == j else []) + [((-Dm[i][l][0], -Dm[i][l][1]), [k]) for l, jj, k in T if jj == j])
        Fs, mxE = o.shifts([e[2] for e in env], ops); tb = o.tabs(mxE); KE = (1 << 64 + SC, 0); En = [o.op(env, t, KE, F, tb) for t, F in zip(ops, Fs)]
        if None in En: return dict(res, why='E steps')
        bF = [o.bnd(e, False) for e in En] + [o.bnd(env[i]) for i in PICK]
        if any(b[3] == 0 for b in bF[48:]): return dict(res, why='column bounds')
        N = np.zeros((8, 8))
        for i in range(6):
            for j in range(8):
                v = o.dm(bF, 1, [8 * i + j], [], 1 << 64)
                if v is None: return dict(res, why='powers')
                N[PIV[i], j] = v / 2.0 ** (128 + SC)
        m = [o.dm(bF, rN, [49], [48, 50], 1 << 64), o.dm(bF, rN, [56], [48, 55], 1 << 64)]
        if None in m: return dict(res, why='powers')
        N[1, 0], N[6, 7] = m[0] / 2.0 ** 192, m[1] / 2.0 ** 192; rho = float(max(abs(np.linalg.eigvals(N)))); res['num'] = rho
        if rho >= .995: return dict(res, why='number %.2f' % rho)
        w = np.linalg.solve(np.eye(8) - N * min(1.0005, .5 + .5 / rho), np.ones(8))
        if not (w > 0).all(): return dict(res, why='weights')
        ws = [int(x / w.max() * 2.0 ** 60) + 1 for x in w]

        for i in range(6):
            if sum(o.dm(bF, 1, [8 * i + j], [], ws[j]) for j in range(8)) >= ws[PIV[i]] << 64 + SC: return dict(res, why='exact row')
        if o.dm(bF, rN, [49], [48, 50], ws[0]) >= ws[1] << 128 or o.dm(bF, rN, [56], [48, 55], ws[7]) >= ws[6] << 128: return dict(res, why='exact modulus row')
        return dict(res, kill=True, why='', dat=dict(kind='hm', r=r, A=A_, S=S, GN=GN, rN=rN, gs=gs, mx=mx, st=st, dm=Dm, mxE=mxE, stE=[(KE, F) for F in Fs], bF=bF, ws=ws))


def solve(c, order=('T3', 'T1', 'mod'), cls=Kill):
    t0 = time.time(); k = cls(c); o = dict(kill=False, why='', X='', W='')
    if not k.ok: o['why'] = k.why; return o
    o['rd'] = k.rd; o['k'] = k
    for s in os.environ.get('SIDES', 'WX'):
        wh = []
        for m in order:
            if m in ('T3', 'T1'):
                n, d = k.t1(s, int(m[1])); o[m + s] = n
                if d: o[s] = m; o['d' + s] = d; break
                continue
            for mode in (0, 1):
                q = k.hmod(s, mode); o['mod' + s] = min(q.get('num', 99.), o.get('mod' + s, 99.)); o['r' + s] = q.get('r')
                if q['kill']: o[s] = 'mod'; o['d' + s] = q['dat']; break
                wh.append(q['why'])
            if o[s]: break
        if not o[s]: o['why'] += ' %s: %s' % (s, '; '.join(wh))
        if not o[s] and not os.environ.get('BOTH'): break
    o['kill'] = all(o[s] for s in os.environ.get('SIDES', 'WX')); o['sec'] = time.time() - t0; return o


I3 = lambda e: '(%d, %d, %d)' % tuple(e); St = lambda s: '⟨(%d, %d), %s⟩' % (s[0][0], s[0][1], I3(s[1])); Sts = lambda l: '[%s]' % ', '.join(map(St, l)); Bt = lambda b: '⟨%d, %d, %s⟩' % (b[2], b[3], I3(b[4])); B3 = lambda b: '(%d, %d, %s)' % (b[0], b[1], Bt(b)); Bs = lambda l: '[%s]' % ', '.join(map(B3, l)); GvT = lambda g: '⟨%d, %d, %s, %d, %d⟩' % (g[0], g[1], I3(g[2]), g[3], g[4])


def rbT(r): t, q = r; return '.pr' if q is None else '(.qu ⟨%s, %d, %d, %s, %s, %d, %s⟩ %d %s)' % (GvT(q['g']), q['rd'], q['ucl'], I3(q['mx']), St(q['st']), q['b'][0], Bt(q['b']), q['fb'][0], Bt(q['fb']))


def sdT(d):
    if d['kind'] in ('t3', 't1'): return '.%s %s %s' % (d['kind'], ' '.join(rbT(x) for x in d['r']), ' '.join(str(x[0]) for x in d['r']))
    r = d['r']; f = [('r0', rbT(r[0])), ('r2', rbT(r[1])), ('r3', rbT(r[2])), ('t0', r[0][0]), ('t2', r[1][0]), ('t3', r[2][0]), ('A', d['A']), ('S', d['S']), ('GN', d['GN']), ('rN', d['rN']), ('gs', '[%s]' % ',\n      '.join(map(GvT, d['gs']))), ('mx', I3(d['mx'])), ('st', Sts(d['st'])), ('sc', SC), ('dm', '[%s]' % ', '.join('[%s]' % ', '.join('(%d, %d)' % z for z in row) for row in d['dm'])), ('mxE', I3(d['mxE'])), ('stE', Sts(d['stE'])), ('bF', Bs(d['bF'])), ('ws', '[%s]' % ', '.join(map(str, d['ws'])))]
    return '.hm {\n' + ',\n'.join('    %s := %s' % q for q in f) + ' }'


def lean_dat(o, cert, name='hdat'):

    k = o['k']; L = lambda l: '[' + E.ints(l) + ']'; D = k.T.D; B = k.B
    t = 'noncomputable def %sD : FFarGap1.ZFBoxPhi.PhiD where\n  G := %s.G\n  E := %s.E\n  rhoC := %s.rhoC\n' % (name, cert, cert, cert) + ''.join('  %s := %s\n' % (q, L(D[q])) for q in ('rh', 'rl', 'hi', 'lo')) + '  d := 3\n  piv := []\n  c := []\n\n'
    t += 'def %suh : List ℕ := %s\ndef %sul : List ℕ := %s\n\n' % (name, L(k.T.uh), name, L(k.T.ul)); f = [('D', name + 'D'), ('R', B['R']), ('I', B['I']), ('pr', B['pr']), ('pi', B['pi']), ('rd', B['rd']), ('ucl', B['ucl']), ('mx0', I3(B['mx0'])), ('st0', Sts(B['st0'])), ('b14', B3(B['b14'])), ('b15', B3(B['b15'])), ('mx', I3(B['mx'])), ('st', Sts(B['st'])), ('bt', Bs(B['bt']))]
    return t + 'noncomputable def %sB : NKDSharp3.HKill5.Bs where\n' % name + ''.join('  %s := %s\n' % q for q in f) + '\ndef %sX : NKDSharp3.HKill5.Sd := %s\n\ndef %sW : NKDSharp3.HKill5.Sd := %s\n\nnoncomputable def %s : NKDSharp3.HKill5.Dat := ⟨%sB, %sX, %sW⟩\n' % (name, sdT(o['dX']), name, sdT(o['dW']), name, name, name, name)


def work(l):
    r = json.loads(l); t = time.time(); _, d = base(r)
    try: o = solve(d)
    except Exception as e:
        import traceback; o = dict(kill=False, why='EXC ' + repr(e)[:80] + traceback.format_exc()[-160:].replace('\n', ' '), X='', W='')
    return r['line'], r['node'], r['box'], {k: v for k, v in o.items() if k not in ('k', 'dX', 'dW')}, time.time() - t


if __name__ == '__main__':
    A = sys.argv; from multiprocessing import get_context; import collections; L = [l for l in open(A[2]).read().splitlines()]; lo, hi = (int(A[5]), int(A[6])) if len(A) > 6 else (0, 9999); L = [l for l in L if lo <= json.loads(l[:200].split(', "chart"')[0] + '}')['line'] <= hi]; n = collections.Counter(); g = lambda v: '-' if v is None else '%.3g' % v
    with get_context('fork').Pool(int(A[4])) as p, open(A[3], 'w') as f:
        for ln, nd, bx, o, sec in p.imap_unordered(work, L):
            k = 'KILL' if o['kill'] else 'NO'; n[k] += 1; n[(o['X'] or '-') + '/' + (o['W'] or '-')] += 1; print(ln, nd, k, '%.1f' % sec, *bx['w'], *bx['s'], *bx['nu'], o['X'], o['W'], o['why'], *('%s %s' % (q + s, g(o.get(q + s))) for s in 'XW' for q in ('T3', 'T1', 'mod', 'r')), 'rd', g(o.get('rd')), sep='\t', file=f, flush=True)
    print(A[2].split('/')[-1], dict(n))
