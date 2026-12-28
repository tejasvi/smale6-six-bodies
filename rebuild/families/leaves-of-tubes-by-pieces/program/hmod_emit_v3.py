import sys, math, json, os, time
sys.dont_write_bytecode = True
import numpy as np
import t1_tube_emit_v4 as E, ebcert_v1 as EC
import hmod_prog_v3 as HP
from energy_emit_v1 import add3, sub3, gm
K, T64, T80, T144 = E.K, 1 << 64, 1 << 80, 1 << 144
W9 = lambda d: 96 if d <= 1 else 80
ONE = (0, 0, 0)
NRM = int(os.environ.get('NRM', '0'))
MON = K.MONOS[6]


class Ev:

    def __init__(s, c, T=None):
        s.T = T or E.Tube2(c); s.d = c; s.A = s.T.A; s.P = s.T.P; L = s.A.L; r3 = lambda l, j: tuple(l[3 * j:3 * j + 3]); s.a = [x / 2.0 ** 64 for x in c['xA']]; s.b = [x / 2.0 ** 64 for x in c['xB']]; s.f0 = lambda z: ((z[0] & K.digit1(L)) - (z[1] & K.digit1(L))) / 2.0 ** 64
        s.env = []; s.val = []
        for j in range(10): s.add(c['ucR'][j], c['ucI'][j], r3(c['E'], j), c['uPolys'][2 * j], c['uPolys'][2 * j + 1], c['rd'][j])
        for k in range(3): e = r3(c['G'], k); s.env.append((c['rhoC'][k], 0, e, K.ONEC)); s.val.append(c['rhoC'][k] / 2.0 ** 64 * s.mono(e))
        s.st = []; s.sh = []; s.ok = True; s.bad = None
    def mono(s, e): return s.a[0] ** e[0] * s.a[1] ** e[1] * s.a[2] ** e[2]
    def add(s, R, I, e, pr, pi, rd):
        dg = s.d['degUsed']; m = (K.unpackOneP9_L2Box(dg, rd, pr), K.unpackOneP9_L2Box(dg, rd, pi)); s.env.append((R, I, e, m)); s.val.append(complex(R, I) / 2.0 ** 64 * s.mono(e) * complex(s.f0(m[0]), s.f0(m[1])))
    def run(s, prog):

        ex = [t[2] for t in s.env]; Fs = []; sh = []
        for _, l in prog:
            if isinstance(l, int): Fs.append(ex[l]); ex.append(ex[l]); continue
            te = [tuple(sum(ex[j][k] for j in js) for k in range(3)) for _, js in l]; F = tuple(min(e[k] for e in te) for k in range(3)); sh += [sub3(e, F) for e in te]; Fs.append(F); ex.append(F)
        s.mx = tuple(max(e[k] for e in sh) for k in range(3)); s.tabs = K.powTabs(s.A, s.T.c, s.mx)
        for (nm, l), F in zip(prog, Fs):
            if isinstance(l, int):
                e = s.env[l]; q = K.csub(s.A.L, K.CZERO, e[3]); s.st.append(((0, 0), ONE))
                if not (q[0][5] and q[1][5]): s.ok = False; s.bad = nm; return False
                s.env.append((e[0], -e[1], e[2], (e[3][0], q[1]))); s.val.append(s.val[l].conjugate()); continue
            v = 0; big = 0
            for co, js in l:
                p = co
                for j in js: p = p * s.val[j]
                v += p; big = max(big, abs(p))
            if abs(v) < 1e-6 * big: v = big
            w = complex(v) / s.mono(F); KK = (int(round(w.real * 2.0 ** 64)), int(round(w.imag * 2.0 ** 64))); m = s.step(l, KK, F)
            if m is None: s.ok = False; s.bad = nm; return False
            s.st.append((KK, F)); s.env.append((KK[0], KK[1], F, m)); s.val.append(v)
        return True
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
        if NRM and len(l) > 1 and out[0][5] and out[1][5]: out = A.mul(K.ONEC, out)
        return out if out[0][5] and out[1][5] else None
    def angle(s, i):

        e = s.env[i]; q = K.csub(s.A.L, e[3], K.ONEC)
        if not (q[0][5] and q[1][5]): return 1 << 32
        dR, dI = s.T.mag(q[0]), s.T.mag(e[3][1]); lo = T80 - dR; n = -e[0] * lo + abs(e[1]) * dI; k = math.isqrt(e[0] ** 2 + e[1] ** 2)
        return 1 << 32 if lo <= 0 or k == 0 else 0 if n <= 0 else (n << 32) // (k * lo) + 1
    def bounds(s):

        o = []
        for e in s.env:
            n2 = e[0] ** 2 + e[1] ** 2; l = math.isqrt(n2); h = l if l * l == n2 else l + 1; q = K.csub(s.A.L, e[3], K.ONEC); lo = max(0, T80 - s.T.mag(q[0])) if q[0][5] and q[1][5] else 0
            o.append((h, l, (s.T.mag(e[3][0]) + s.T.mag(e[3][1])) * h, lo * l, tuple(e[2])))
        return o


def cheb(n): return [math.cos(math.pi * (2 * k + 1) / (2 * n)) for k in range(n)]


def root_poly(s):

    c = s.d; N = cheb(8); G = np.array([(a, b, d) for a in N for b in N for d in N]); PM = np.array([[t[0] ** m[0] * t[1] ** m[1] * t[2] ** m[2] for m in MON] for t in G]); xs = np.array(s.a) + np.array(s.b) * G; xs = np.maximum(xs, 1e-300)
    def poly(chunk):
        o = []
        for t in MON: w = W9(sum(t)); f = chunk & ((1 << w) - 1); chunk >>= w; o.append((-1 if f & 1 else 1) * (f >> 1) / 2.0 ** 64)
        return np.array(o)
    Y = {}
    for j in (5, 6, 9): e = c['E'][3 * j:3 * j + 3]; Y[j] = complex(c['ucR'][j], c['ucI'][j]) / 2.0 ** 64 * (PM @ poly(c['uPolys'][2 * j]) + 1j * (PM @ poly(c['uPolys'][2 * j + 1]))) * np.prod(xs ** np.array(e, float), axis=1)
    b = Y[9] + Y[5] - Y[6]; q = np.sqrt(b * b - 4 * Y[9] * Y[5]); q = np.where((b * q.conj()).real < 0, -q, q); r = -2 * Y[5] / (b + q); cf = np.linalg.lstsq(PM, r, rcond=None)[0]; r0 = cf[0]; R, I = EC.shortc(complex(r0), 40); cf = cf / (complex(R, I) / 2.0 ** 64)
    fit = float(np.abs(PM @ cf * complex(R, I) / 2.0 ** 64 / r - 1).max()); d = {t: complex(v) for t, v in zip(MON, cf)}; return R, I, EC.chunk(d, MON, 0, W9, 64), EC.chunk(d, MON, 1, W9, 64), fit


up = lambda a, b: a // b + 1


def term(P, B, c, l, d, wj, fj, fu):

    ex = add3((0, 0, 0), fj); n = abs(c) * wj; q = 1
    for i in l: n *= B[i][2]; ex = add3(ex, B[i][4])
    for i in d: q *= B[i][3]; ex = sub3(ex, B[i][4])
    if q == 0: return None
    g = P.sg(sub3(ex, fu))
    if g is None: return None
    return up(n * g << 144 * len(d), q << 144 * len(l))


def expo(B, l, d, fj):
    ex = fj
    for i in l: ex = add3(ex, B[i][4])
    for i in d: ex = sub3(ex, B[i][4])
    return ex


def solve(c, detail=False):
    t0 = time.time(); o = dict(kill=False, why=''); s = Ev(c); R, I, pr, pi, fit = root_poly(s); o['fit'] = fit

    a = Ev(c, s.T); a.add(R, I, ONE, pr, pi, 0)
    if not a.run([(n, t) for n, t in HP.ROOT]): o['why'] = 'root ' + a.bad; return o
    B = a.bounds(); ucl = math.isqrt(R * R + I * I); v = term(a.P, B, 1 << 65, [14], [15], 1, ONE, ONE)
    if v is None: o['why'] = 'root'; return o
    rd = v // ucl + 2; o['rd'] = rd / 2.0 ** 64; o['rootdat'] = (a.st, a.mx, B)

    s.add(R, I, ONE, pr, pi, rd)
    if not s.run([(n, t) for n, _, t in HP.PROG]): o['why'] = 'step ' + s.bad; return o
    B = s.bounds(); P = s.P; o['spread'] = {n: (B[i][2] / max(1, B[i][3])) for n, i in HP.IX.items()}; o['B'] = B; o['run'] = s; o['root'] = (R, I, pr, pi, rd)

    sq = lambda v: math.isqrt(v) + 2 if v is not None else None

    i = HP.IX['SC']; kN = s.angle(i); o['kappa'] = kN / 2.0 ** 32; h1 = HP.IX['H1']; c1 = HP.IX['c']; e3 = HP.IX['e3']; opt = []
    if kN < 1 << 32:
        n = int((1 - o['kappa'] ** 2) ** -.25 * 2 ** 32 * (1 + 1e-9)) + 2
        if n ** 4 * ((1 << 64) - kN ** 2) >= 1 << 192: opt.append((n, 1, kN))
    tt = [term(P, B, 1, [4, c1, c1, e3] + m, [h1], 1, ONE, ONE) for m in ([], [10], [11], [12])]
    if None not in tt:
        tN = (sum(tt) >> 32) + 2; o['tau'] = tN / 2.0 ** 32
        if tN < 1 << 32: n = math.isqrt((1 << 96) // ((1 << 32) - tN)) + 2; assert n * n * ((1 << 32) - tN) >= 1 << 96; opt.append((n, 2, tN))
    if not opt: o['why'] = 'angle'; return o
    t0N, way, wN = min(opt); o['way'] = (way, wN)
    tv = [t0N] + [sq(term(P, B, 1, l, d, 1, ONE, ONE)) for _, l, d in HP.TH]; pv = [sq(term(P, B, 1, l, d, 1, ONE, ONE)) for _, l, d in HP.PS]
    if None in tv: o['why'] = 'ratio'; return o
    if None in pv: pv = [1 << 40] * 3
    o['t'] = [v / 2.0 ** 32 for v in tv]; o['p'] = [v / 2.0 ** 32 for v in pv]; o['tN'], o['pN'] = tv, pv
    S1 = [term(P, B, co, l, [12], 1, ONE, ONE) for co, l in ((pv[0], []), (pv[1], [10]), (pv[2], [11]))]
    o['T1'] = 9. if None in S1 else sum(S1) / 2.0 ** 96; o['useT1'] = o['T1'] < 1
    S2 = [term(P, B, co, l, d, 1, ONE, ONE) for co, l, d in ((1 << 96, [10], [12]), (tv[0] ** 3, [], [12]), (tv[1] ** 3, [11], [12]), (tv[2] ** 3, [], []))]
    if None in S2: o['why'] = 'G powers'; return o
    GN = (sum(S2) >> 64) + 2; o['G'] = GN / 2.0 ** 96; o['GN'] = GN
    if GN >= 1 << 95: o['why'] = 'G'; return o
    rN = up((tv[0] ** 3 + GN) << 64, (1 << 96) - GN) + 1; o['r'] = rN / 2.0 ** 64; o['rN'] = rN

    rows = [(n, p, u, [(abs(co), l, d, j) for co, l, d, j in ts]) for n, p, u, ts in HP.ROWS] + [('y', T64, 1, [(rN, [], [10], 0)]), ('b0', T64, 6, [(rN, [], [10], 7)])]; f = [None] * 8; f[2] = ONE

    Ac = [abs(v) for v in s.val]; lz = [c['xA'][k] <= c['xB'][k] for k in range(3)]; sz = lambda co, l, d: co * math.prod(Ac[i] for i in l) / math.prod(Ac[i] for i in d)
    Nc = np.zeros((8, 8))
    for n, p, u, ts in rows:
        for co, l, d, j in ts: Nc[u, j] += sz(co, l, d) / p
    ix0 = [0, 1, 3, 4, 5, 6, 7]; vc = np.linalg.solve(np.eye(7) - Nc[np.ix_(ix0, ix0)], Nc[ix0, 2]); nc = [1.0] * 8
    for i_, v_ in zip(ix0, vc): nc[i_] = abs(float(v_))
    b = choose(P, B, rows, sz, nc, lz, 2); o.update(b)
    if not b['kill'] or o['useT1']: o['sec'] = time.time() - t0; return o

    o['kill'] = False; av = [sq(term(P, B, 1, l, d, 1, ONE, ONE)) for _, l, d in HP.THA]
    if None in av: o['why'] = 'A ratio'; return o
    S3 = [term(P, B, co, l, d, 1, ONE, ONE) for co, l, d in ((1 << 96, [10], [12]), (av[0] ** 3, [], [12]), (av[1] ** 3, [11], [12]), (av[2] ** 3, [], []))]
    if None in S3: o['why'] = 'A powers'; return o
    GA = (sum(S3) >> 64) + 2; o['GA'] = GA / 2.0 ** 96; o['tA'] = [v / 2.0 ** 32 for v in av]
    if GA >= 1 << 95: o['why'] = 'A G %.2f' % o['GA']; return o
    rA = up((av[0] ** 3 + GA) << 64, (1 << 96) - GA) + 1; o['rA'] = rA / 2.0 ** 64
    rowsA = [(n, p, u, [(abs(co), l, d, j) for co, l, d, j in ts]) for n, p, u, ts in HP.ROWSA] + [('y', T64, 1, [(rA, [], [10], 0)]), ('b0', T64, 6, [(rA, [], [10], 7)])]
    Nc = np.zeros((8, 8))
    for n, p, u, ts in rowsA:
        for co, l, d, j in ts: Nc[u, j] += sz(co, l, d) / p
    o['closeC'] = float(max(abs(np.linalg.eigvals(Nc)))); ixA = [1, 2, 3, 4, 5, 6, 7]; vc = np.linalg.lstsq(np.eye(7) - Nc[np.ix_(ixA, ixA)], Nc[ixA, 0], rcond=None)[0]; nc = [1.0] * 8
    for i_, v_ in zip(ixA, vc): nc[i_] = max(abs(float(v_)), 1e-300)
    b = choose(P, B, rowsA, sz, nc, lz, 0); o['A'] = dict(b, GN=GA, rN=rA, tN=av); o['kill'] = b['kill']; o['why'] = '' if b['kill'] else 'A ' + b['why']; o['closeA'] = b.get('close'); o['sec'] = time.time() - t0; return o


def choose(P, B, rows, sz, nc, lz, ref):
    best = None
    for mode in (0, 1, 2):
        f = [None] * 8; f[ref] = ONE; q = weights(P, B, rows, f, sz, nc, lz, mode, ref)
        if best is None or (q['kill'], -q.get('close', 1e9)) > (best['kill'], -best.get('close', 1e9)): best = q
        if best['kill'] and best['close'] < .3: break
    return best


def weights(P, B, rows, f, sz, nc, lz, mode, ref=2):

    o = dict(kill=False, why='', mode=mode)
    for _ in range(12 if mode != 2 else 3):
        g = list(f)
        for n, p, u, ts in rows:
            if u == ref: continue
            e = [(sz(co, l, d) * nc[j], expo(B, l, d, g[j])) for co, l, d, j in ts if g[j] is not None and j != u]
            if e: b_ = max(e)[1]; g[u] = tuple(min(q[1][k] for q in e) if lz[k] or mode == 2 else b_[k] if mode == 0 else 0 for k in range(3))
        if g == f: break
        f = g
    o['f'] = f
    if None in f: o['why'] = 'exponents'; return o
    N = np.zeros((8, 8)); why = []
    for n, p, u, ts in rows:
        for co, l, d, j in ts:
            v = term(P, B, co, l, d, 1 << 64, f[j], f[u])
            if v is None: why.append((n, l, d, j)); continue
            N[u, j] += v / 2.0 ** 128 / p
    if why: o['why'] = 'powers ' + str(why[:3]); return o
    o['N'] = N; ix = [k for k in range(8) if k != ref]; Q = N[np.ix_(ix, ix)]; sp = max(abs(np.linalg.eigvals(Q))); o['sp'] = float(sp)
    if sp >= .995: o['why'] = 'others %.2f' % sp; return o
    mu = 0; w = None
    for m in (.5, .25, .1, .05, .02, .01, .003, .001):
        A = np.eye(7) - (1 + m) * Q; vv = np.linalg.solve(A, (1 + m) * N[ix, ref])
        if (vv > 0).all() and max(abs(np.linalg.eigvals((1 + m) * Q))) < 1 and N[ref, ix] @ vv + N[ref, ref] < .97: mu, w = m, vv; break
    A = np.eye(7) - Q; vv = np.linalg.solve(A, N[ix, ref]); o['close'] = float(N[ref, ix] @ vv + N[ref, ref])
    if w is None: o['why'] = 'closing %.3f' % o['close']; return o
    W = [0] * 8; W[ref] = 1 << 100
    for i, v in zip(ix, w): W[i] = max(1, int(v * 2.0 ** 100))
    for n, p, u, ts in rows:
        t = sum(term(P, B, co, l, d, W[j], f[j], f[u]) for co, l, d, j in ts)
        if t >= p * W[u] << 64: o['why'] = 'exact row ' + n; return o
    o.update(kill=True, W=W, mu=mu); return o


def lean_dat(o, cert, name='hdat'):

    s = o['run']; L = lambda l: '[' + E.ints(l) + ']'; I3 = lambda e: '(%s)' % E.ints(e); D = s.T.D; bt = lambda b: '(%d, %d, ⟨%d, %d, %s⟩)' % (b[0], b[1], b[2], b[3], I3(b[4])); sts = lambda st: '[%s]' % ', '.join('⟨%s, %s⟩' % (I3(k), I3(f)) for k, f in st)
    R, I, pr, pi, rd = o['root']; st0, mx0, B0 = o['rootdat']; w, kN = o['way']; B = o['B']
    t = 'noncomputable def %sD : FFarGap1.ZFBoxPhi.PhiD where\n  G := %s.G\n  E := %s.E\n  rhoC := %s.rhoC\n' % (name, cert, cert, cert) + ''.join('  %s := %s\n' % (k, L(D[k])) for k in ('rh', 'rl', 'hi', 'lo')) + '  d := 3\n  piv := []\n  c := []\n\n'
    f = [('D', name + 'D'), ('uh', L(s.T.uh)), ('ul', L(s.T.ul)), ('R', '%d' % R), ('I', '%d' % I), ('pr', '%d' % pr), ('pi', '%d' % pi), ('rd', '%d' % rd), ('ucl', '%d' % math.isqrt(R * R + I * I)), ('mx0', I3(mx0)), ('st0', sts(st0)), ('b14', bt(B0[14])), ('b15', bt(B0[15])),
         ('mx', I3(s.mx)), ('st', sts(s.st)), ('bt', '[%s]' % ', '.join(map(bt, B))), ('way', 'true' if w == 1 else 'false'), ('nS', '%d' % B[HP.IX['SC']][1]), ('kN', '%d' % kN), ('t0', '%d' % o['tN'][0]), ('t2', '%d' % o['tN'][1]), ('t3', '%d' % o['tN'][2]), ('p0', '%d' % o['pN'][0]), ('p1', '%d' % o['pN'][1]), ('p2', '%d' % o['pN'][2]),
         ('GN', '%d' % o['GN']), ('rN', '%d' % o['rN']), ('ws', '[%s]' % ', '.join('(%d, %s)' % (a, I3(b)) for a, b in zip(o['W'], o['f'])))]
    return t + 'noncomputable def %s : NKDSharp3.H023.Dat where\n' % name + ''.join('  %s := %s\n' % q for q in f)


def base(r):
    if 'S_' not in globals():
        a = sys.argv; os.environ.setdefault('DIFF', '1'); sys.argv = ['x']; import t1screen_v2; sys.argv = a; globals()['S_'] = t1screen_v2
    return S_.base(r)


def work(l):
    r = json.loads(l); t = time.time(); _, d = base(r); o = solve(d); o = {k: v for k, v in o.items() if k not in ('run', 'B', 'rootdat', 'root', 'N', 'A')}; return r['line'], r['node'], r['box'], o, time.time() - t


if __name__ == '__main__':
    A = sys.argv; from multiprocessing import Pool; L = [l for l in open(A[2]).read().splitlines()]; lo, hi = (int(A[5]), int(A[6])) if len(A) > 6 else (0, 9999); L = [l for l in L if lo <= json.loads(l[:200].split(', "chart"')[0] + '}')['line'] <= hi]; n = {}; g = lambda v: '-' if v is None else '%.3g' % v
    with Pool(int(A[4])) as p, open(A[3], 'w') as f:
        for ln, nd, bx, o, sec in p.imap_unordered(work, L):
            k = 'KILL' if o['kill'] else 'NO'; n[k] = n.get(k, 0) + 1; print(ln, nd, k, '%.1f' % sec, *bx['w'], *bx['s'], *bx['nu'], o['why'], *('%s %s' % (q, g(o.get(q))) for q in ('close', 'T1', 'closeA', 'closeC', 'rA', 'GA', 'r', 'G', 'rd', 'kappa', 'tau', 'sp', 'mu')), 't', *(['%.3g' % v for v in o.get('t', [])]), 'spread', *('%s %.2g' % (a, b) for a, b in sorted(o.get('spread', {}).items(), key=lambda t: -t[1])[:6]), sep='\t', file=f, flush=True)
    print(A[2], n)
