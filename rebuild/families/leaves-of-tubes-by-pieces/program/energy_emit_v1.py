import sys, math, json, os, time
sys.dont_write_bytecode = True
import t1_tube_emit_v4 as E
import energy_prog_v1 as EP
K, T64, T80 = E.K, 1 << 64, 1 << 80
Q3 = 15975348984942515101
add3 = lambda a, b: tuple(x + y for x, y in zip(a, b)); sub3 = E.sub3; ml = lambda n, a: tuple(n * x for x in a)
gm = lambda a, b: (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
OM = [1, complex(-.5, 3 ** .5 / 2), complex(-.5, -3 ** .5 / 2)]


class Run:

    def __init__(s, c, prog, k0):
        s.T = E.Tube2(c); s.d = c; s.A = s.T.A; s.P = s.T.P; L = s.A.L; r3 = lambda l, j: tuple(l[3 * j:3 * j + 3]); a = [x / 2.0 ** 64 for x in c['xA']]; f = lambda z: ((z[0] & K.digit1(L)) - (z[1] & K.digit1(L))) / 2.0 ** 64
        mono = lambda e: a[0] ** e[0] * a[1] ** e[1] * a[2] ** e[2]; s.env = []; s.val = []; s.prog = prog; s.k0 = k0
        for j in range(10):
            m = (K.unpackOneP9_L2Box(c['degUsed'], c['rd'][j], c['uPolys'][2 * j]), K.unpackOneP9_L2Box(c['degUsed'], c['rd'][j], c['uPolys'][2 * j + 1])); e = r3(c['E'], j); s.env.append((c['ucR'][j], c['ucI'][j], e, m)); s.val.append(complex(c['ucR'][j], c['ucI'][j]) / 2.0 ** 64 * mono(e) * complex(f(m[0]), f(m[1])))
        for k in range(3): e = r3(c['G'], k); s.env.append((c['rhoC'][k], 0, e, K.ONEC)); s.val.append(c['rhoC'][k] / 2.0 ** 64 * mono(e))
        s.env.append((T64, 0, (0, 0, 0), K.ONEC if k0 == 0 else (s.T.cE(-(1 << 63)), s.T.cE(Q3 if k0 == 1 else -Q3)))); s.val.append(OM[k0])
        ex = [t[2] for t in s.env]; s.F, sh = [], []
        for _, op, l in prog:
            if op == 'cj': F = ex[l]
            else: te = [tuple(sum(ex[j][k] for j in js) for k in range(3)) for _, js in l]; F = tuple(min(e[k] for e in te) for k in range(3)); sh += [sub3(e, F) for e in te]
            s.F.append(F); ex.append(F)
        s.mx = tuple(max(e[k] for e in sh) for k in range(3)); s.tabs = K.powTabs(s.A, s.T.c, s.mx); s.st = []; s.ok = True; s.bad = None
        for (nm, op, l), F in zip(prog, s.F):
            if op == 'cj':
                e = s.env[l]; q = K.csub(L, K.CZERO, e[3]); s.st.append(((0, 0), (0, 0, 0)))
                if not (q[0][5] and q[1][5]): s.ok = False; s.bad = nm; return
                s.env.append((e[0], -e[1], e[2], (e[3][0], q[1]))); s.val.append(s.val[l].conjugate()); continue
            v = 0
            for co, js in l:
                p = co
                for j in js: p = p * s.val[j]
                v += p
            w = complex(v) / mono(F); KK = (int(round(w.real * 2.0 ** 64)), int(round(w.imag * 2.0 ** 64))); m = s.step(l, KK, F)
            if m is None: s.ok = False; s.bad = nm; return
            s.st.append((KK, F)); s.env.append((KK[0], KK[1], F, m)); s.val.append(v)
    def step(s, l, KK, F):
        kk = KK[0] ** 2 + KK[1] ** 2; A = s.A; out = K.CZERO
        if kk == 0: return None
        for co, js in reversed(l):
            u = (1, 0); ex = (0, 0, 0)
            for j in reversed(js): u = gm(s.env[j][:2], u); ex = add3(s.env[j][2], ex)
            q = gm(gm((co, 0), u), (KK[0], -KK[1])); dn = kk << (64 * len(js)); q1, q2 = (q[0] << 128) // dn, (q[1] << 128) // dn
            if max(abs(q1), abs(q2)) >= 1 << 200: return None
            z = (s.T.cE(q1), s.T.cE(q2))
            for j in js: z = A.mul(z, s.env[j][3])
            out = K.cadd(A.L, A.mulR(K.xmon(A, s.tabs, sub3(ex, F)), z), out)
        return out if out[0][5] and out[1][5] else None
    def parts(s, i):

        q = K.csub(s.A.L, s.env[i][3], K.ONEC); return (s.T.mag(q[0]), s.T.mag(s.env[i][3][1])) if q[0][5] and q[1][5] else None
    def low(s, i):
        p = s.parts(i); n2 = s.env[i][0] ** 2 + s.env[i][1] ** 2; return 0 if p is None else max(0, T80 - p[0]) * math.isqrt(n2)


def solve(c, r, Q):

    j = 9; e = E.Tube2(c); f = lambda z: ((z[0] & K.digit1(e.A.L)) - (z[1] & K.digit1(e.A.L))) / 2.0 ** 64; m = (K.unpackOneP9_L2Box(c['degUsed'], c['rd'][j], c['uPolys'][2 * j]), K.unpackOneP9_L2Box(c['degUsed'], c['rd'][j], c['uPolys'][2 * j + 1]))
    z = complex(c['ucR'][j], c['ucI'][j]) * complex(f(m[0]), f(m[1])); k0 = max(range(3), key=lambda k: (OM[k] * z).real); s = Run(c, EP.prog(r, Q), k0); o = dict(kill=None, k0=k0, run=s, why='')
    if not s.ok: o['why'] = 'step %s' % s.bad; return o
    (vR, vI, vF, _), pv, (eR, eI, _, _), pe = s.env[23], s.parts(23), s.env[24], s.parts(24)
    if pv is None or pe is None: o['why'] = 'model'; return o
    reLo = lambda R_, I_, p: R_ * T80 - (abs(R_) * p[0] + abs(I_) * p[1]); imLo = lambda R_, I_, p: abs(I_) * T80 - (abs(I_) * p[0] + abs(R_) * p[1]); imUp = lambda R_, I_, p: abs(I_) * (T80 + p[0]) + abs(R_) * p[1]
    LQ, LM = s.low(18), s.low(14); rv, iv = reLo(vR, vI, pv), imLo(vR, vI, pv); o.update(LQ=LQ, LM=LM, reV=rv / max(1, abs(vR) << 80), imV=iv / max(1, abs(vI) << 80), arg=(vR / 2.0 ** 64, vI / 2.0 ** 64), dV=(pv[0] / T80, pv[1] / T80))
    if reLo(eR, eI, pe) < 2 * imUp(eR, eI, pe): o['why'] = 'other rotations'; return o
    if LQ == 0: o['why'] = 'Q'; return o
    if rv >= 0: o['kill'] = 'HOLD'; return o
    s1, s2 = s.P.sg(sub3(ml(4, vF), add3(ml(8, s.F[0]), ml(8, s.F[4])))), s.P.sg(sub3(vF, add3(ml(2, s.F[4]), ml(2, s.F[0])))); rn = -rv
    if iv <= 0 or s1 is None or s2 is None: o['why'] = 'Im' if iv <= 0 else 'powers'; return o
    a, b = 27 * 5 ** 10 * rn ** 10 * s1 << 1664, (LM ** 8 * iv ** 6 * LQ ** 8) << 38; o['r71'] = 2.0 ** ((a.bit_length() - b.bit_length()) / 10)
    if a <= b and (5 * rn * s2 << 368) <= LQ ** 2 * LM ** 2: o['kill'] = '71'
    else: o['why'] = '71 fails'
    return o


TAG = {(0, (2, 3)): '023', (1, (3,)): '13', (0, (2,)): '02', (0, ()): 'Plain'}


def lean_dat(o, r, Q, cert, name='edat'):

    s = o['run']; L = lambda l: '[' + E.ints(l) + ']'; I3 = lambda e: '(%s)' % E.ints(e); D = s.T.D; nl = [math.isqrt(e[0] ** 2 + e[1] ** 2) if i in (14, 18) else 0 for i, e in enumerate(s.env)]
    t = 'noncomputable def %sD : FFarGap1.ZFBoxPhi.PhiD where\n  G := %s.G\n  E := %s.E\n  rhoC := %s.rhoC\n' % (name, cert, cert, cert) + ''.join('  %s := %s\n' % (k, L(D[k])) for k in ('rh', 'rl', 'hi', 'lo')) + '  d := 0\n  piv := []\n  c := []\n\n'
    return t + 'noncomputable def %s : NKDSharp3.E%s.Dat where\n  D := %sD\n  uh := %s\n  ul := %s\n  mx := %s\n  st := [%s]\n  nl := %s\n  k := %d\n' % (name, TAG[r, tuple(Q)], name, L(s.T.uh), L(s.T.ul), I3(s.mx), ', '.join('⟨%s, %s⟩' % (I3(k), I3(f)) for k, f in s.st), L(nl), s.k0)


def base(r):
    if 'S_' not in globals():
        a = sys.argv; os.environ.setdefault('DIFF', '1'); sys.argv = ['x']; import t1screen_v2; sys.argv = a; globals()['S_'] = t1screen_v2
    return S_.base(r)


def work(l):
    r = json.loads(l); t = time.time(); _, d = base(r); o = solve(d, r['chart']['r'], tuple(r['chart']['Q'])); return r['line'], r['node'], r['box'], o['kill'], o['k0'], o['why'], [o.get(k) for k in ('arg', 'dV', 'reV', 'imV', 'r71')], time.time() - t


if __name__ == '__main__':
    A = sys.argv; from multiprocessing import Pool
    if A[1] == 'plain':
        d = E.parse(A[2]); o = solve(d, 0, ()); print(A[2], o['kill'] or 'NO', o['why'], 'rotation', o['k0'], *('%s %s' % (k, o[k]) for k in ('reV', 'imV', 'dV') if k in o)); 
        if o['kill'] and len(A) > 5:
            m = A[5]; open(A[4], 'w').write('import %s\nimport NKDSharp3.EChartPlainV1\n\nset_option autoImplicit false\n\nnamespace %s\n\nopen NKDSharp.V1 FFarGap1.ZFBoxNK\n\n' % (A[3].rsplit('.', 1)[0], m) + lean_dat(o, 0, (), A[3]) + '\ntheorem en_ok : NKDSharp3.EPlain.chkE %s edat = true := by decide +kernel\n\nend %s\n\n#print axioms %s.en_ok\n' % (A[3], m, m))
        sys.exit(0)
    L = open(A[2]).read().splitlines(); n = {}; g = lambda v: '-' if v is None else '(%s)' % ' '.join('%.3g' % x for x in v) if isinstance(v, tuple) else '%.3g' % v
    with Pool(int(A[4])) as p, open(A[3], 'w') as o:
        for ln, nd, bx, k, k0, why, z, sec in p.imap_unordered(work, L): n[k or 'NO'] = n.get(k or 'NO', 0) + 1; print(ln, nd, k or 'NO', k0, '%.1f' % sec, *bx['w'], *bx['s'], *bx['nu'], why, *map(g, z), sep='\t', file=o, flush=True)
    print(A[2], n)
