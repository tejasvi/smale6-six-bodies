import sys, json, time, math, os
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import nkmirror_v1 as K
import ebmirror_v1 as E
import ebrows_v1 as RW


def rnd(x, S): return int(round(x * (1 << S)))


def short(x, p):

    if x == 0: return 0
    s = p - math.frexp(abs(x))[1]; s = min(s, 64)
    return int(round(math.ldexp(x, s))) << (64 - s)


def shortc(z, p):
    m = max(abs(z.real), abs(z.imag)); s = min(p - math.frexp(m)[1], 64)
    return int(round(math.ldexp(z.real, s))) << (64 - s), int(round(math.ldexp(z.imag, s))) << (64 - s)


def chunk(coef, monos, part, widths, S):
    cur = off = 0
    for t in monos:
        bw = widths(sum(t)); v = coef.get(t, 0.0); v = v.real if part == 0 else v.imag if v else 0.0
        V = rnd(v, S); mag = abs(V)
        if mag >= 1 << (bw - 1): raise ValueError('field overflow %s %g' % (t, v))
        cur |= ((mag << 1) | (V < 0)) << off; off += bw
    return cur


def gval(g): return complex(g[0] / 2 ** g[2], g[1] / 2 ** g[2])


def factors(c, w):

    one = (1, 0, 0); big = lambda ts: max(abs(gval(E.scT(c, one, K.Z0, t)[0])) for t in ts)
    if w[0] == 'S':
        e = math.frexp(big(w[1]))[1]; return (1 << (64 - e), 0, 0, 0, 0)
    e1, e2 = math.frexp(big(w[2]))[1], math.frexp(big(w[3]))[1]; u = abs(complex(K.gZ(c.ucR, w[1]), K.gZ(c.ucI, w[1])) / 2.0 ** 64)
    m = max(u ** 3 * 4.0 ** e1, 4.0 ** e2); e = math.frexp(m)[1]
    return (1 << (64 - e), max(-e1, 0), max(e1, 0), max(-e2, 0), max(e2, 0))


def frows(srows):

    T = lambda ts: [(gval(t[0]), t[1], t[2]) for t in ts]
    return [('S', T(r[1])) if r[0] == 'S' else ('P', gval(r[1]), r[2], r[3], T(r[4]), gval(r[5]), r[6], T(r[7])) for r in srows]


def fsum(ts, x, z):
    v = 0; d = np.zeros(10, complex)
    for g, s, e in ts:
        a = g * x[0] ** s[0] * x[1] ** s[1] * x[2] ** s[2]; p = a
        for j in e: p = p * z[j]
        v += p
        for i, j in enumerate(e):
            q = a
            for k, l in enumerate(e):
                if k != i: q = q * z[l]
            d[j] += q
    return v, d


def feval(fr, x, z):
    F = np.zeros(10, complex); J = np.zeros((10, 10), complex); xm = lambda s: x[0] ** s[0] * x[1] ** s[1] * x[2] ** s[2]
    for a, r in enumerate(fr):
        if r[0] == 'S': F[a], J[a] = fsum(r[1], x, z); continue
        _, cR, q, R, ts, cz, zq, zs = r; O, dO = fsum(ts, x, z); Z, dZ = fsum(zs, x, z); A = cR * xm(q); B = cz * xm(zq)
        F[a] = A * z[R] ** 3 * O * O - B * Z * Z; J[a] = 2 * A * z[R] ** 3 * O * dO - 2 * B * Z * dZ; J[a, R] += 3 * A * z[R] ** 2 * O * O
    return F, J


def build(rec, pu=24, pr=40, widen=1e-9):
    r, Q, sg = rec['chart']['r'], tuple(rec['chart']['Q']), rec['chart']['sg']; rows = RW.rows(r, Q, sg)
    yc = [complex(*z) for z in rec['y_c']]; uc = [shortc(z, pu) for z in yc]
    c = K.Cert(dict(G=[int(v) for q in rec['G'] for v in q], E=[int(v) for q in rec['E'] for v in q], rhoC=[short(v, pr) for v in rec['rho_c']], ucR=[z[0] for z in uc], ucI=[z[1] for z in uc],
                    xA=[rnd(v, 64) for v in rec['x_alpha']], xB=[rnd(v * (1 + widen), 64) for v in rec['x_beta']], lam=[1, 1, 1, 1], degUsed=6))
    ls = [factors(c, w) for w in rows]; srows = [E.scaleRow(c, f, w) for f, w in zip(ls, rows)]; mx = E.mxOf(srows)
    if not E.wf(srows, mx): raise ValueError('a constant does not fit')
    mono = [tuple(t) for t in rec['mono']]; ucf = [complex(*z) / 2.0 ** 64 for z in uc]
    eta = [{t: complex(*v) * (yc[j] / ucf[j]) for t, v in zip(mono, rec['eta_coeff_by_unknown'][j])} for j in range(10)]
    W9 = lambda d: 96 if d <= 1 else 80
    c.uPolys = [chunk(eta[j], K.MONOS[6], p, W9, 64) for j in range(10) for p in (0, 1)]

    fr = frows(srows); al = [v / 2.0 ** 64 for v in c.xA]; be = [v / 2.0 ** 64 for v in c.xB]; N = [(a, b, d) for a in (-.9, 0, .9) for b in (-.9, 0, .9) for d in (-.9, 0, .9)]
    PM = np.array([[t[0] ** m[0] * t[1] ** m[1] * t[2] ** m[2] for m in mono] for t in N]); EC = np.array([[eta[j][t] for t in mono] for j in range(10)])
    I = []; F0 = 0
    for t, pm in zip(N, PM):
        x = [a + b * s for a, b, s in zip(al, be, t)]; F, J = feval(fr, x, EC @ pm); I.append(np.linalg.inv(J).ravel()); F0 = max(F0, np.abs(F).max())
    A1 = np.array([[1, *t] for t in N], float); YC = np.linalg.lstsq(A1, np.array(I), rcond=None)[0]
    ax = {(0, 0, 0): 0, (1, 0, 0): 1, (0, 1, 0): 2, (0, 0, 1): 3}
    c.ys = [chunk({t: YC[k][10 * i + j] for t, k in ax.items()}, K.MONOS[1], p, lambda d: 64, 32) for i in range(10) for j in range(10) for p in (0, 1)]
    return dict(c=c, rows=rows, ls=ls, srows=srows, mx=mx, chart=(r, Q, sg), F0=F0, condY=float(np.abs(YC[0]).max()))


def tune(b, r0, log=print, maxit=9):
    c = b['c']; rd = [max(1, rnd(r, 64)) for r in r0]; res = None
    for it in range(maxit):
        t = time.time(); c.rd = rd; c.ell = [max(0, r - 1) for r in rd]; dg = []; ok, res = E.check(c, b['srows'], b['mx'], dg, res)
        if not dg: log('iter %d: flags failed (%.1f s)' % (it, time.time() - t)); return False
        y0 = np.array([g['y0'] / 2.0 ** 64 for g in dg]); Mx = np.array([[m / 2.0 ** K.S_Q for m in g['mrow']] for g in dg]); r = np.array([v / 2.0 ** 64 for v in rd])
        need = y0 + Mx @ r; q = float(np.max(need / r)); sp = float(max(abs(np.linalg.eigvals(Mx)))); log('iter %d (%.1f s): need / rd %.3f, spectral radius of |M| %.3f, y0 %.2e, rd %.2e' % (it, time.time() - t, q, sp, y0.max(), r.max()))
        b['sp'] = sp
        if q <= .9:
            nd = [g['y0'] + (g['qRd'] + (1 << K.S_Q) - 1) // (1 << K.S_Q) for g in dg]; c.ell = [min(a - 1, n + max(1, (a - n) // 4)) for a, n in zip(rd, nd)]; dg = []; ok, _ = E.check(c, b['srows'], b['mx'], dg, res)
            return ok
        if sp >= .97: return False
        rn = np.linalg.solve(max(.85, (1 + sp) / 2) * np.eye(10) - Mx, y0)
        if np.any(rn <= 0): return False
        rd = [max(1, rnd(float(v), 64)) for v in np.maximum(rn * 1.05, 0 * r)]
    return False


LL = lambda xs: '[' + ', '.join(str(x) for x in xs) + ']'
LG = lambda g: '⟨%d, %d, %d⟩' % g
LT = lambda t: '⟨%s, (%d, %d, %d), %s⟩' % (LG(t[0]), *t[1], LL(t[2]))


def lean_srow(r):
    if r[0] == 'S': return '.S [%s]' % ', '.join(map(LT, r[1]))
    return '.P %s (%d, %d, %d) %d [%s] %s (%d, %d, %d) [%s]' % (LG(r[1]), *r[2], r[3], ', '.join(map(LT, r[4])), LG(r[5]), *r[6], ', '.join(map(LT, r[7])))


def lean_text(b, mod, note, rowsmod='EBC1S.ChartRowsV1'):
    c = b['c']; nm = RW.name(*b['chart']); o = ['import EBC1S.CheckV2', 'import %s' % rowsmod, '', 'set_option autoImplicit false', '', '/-! # %s (generated): %s -/' % (mod, note), '', 'namespace %s' % mod, '', 'open EBC1S.V2', '']
    o.append('noncomputable def cert : SCert where\n  base := {')
    for k in ('G', 'E', 'rhoC', 'ucR', 'ucI', 'xA', 'xB', 'lam', 'rd', 'ell'): o.append('    %s := %s' % (k, LL(getattr(c, k))))
    o += ['    degUsed := %d' % c.degUsed, '    uPolys := %s' % LL(c.uPolys), '    ys := %s }' % LL(c.ys), '  ls := [%s]' % ', '.join('⟨%d, %d, %d, %d, %d⟩' % f for f in b['ls']), '  mx := (%d, %d, %d)' % b['mx']]
    o.append('  srows := [' + ',\n    '.join(map(lean_srow, b['srows'])) + ']')
    o += ['', 'set_option profiler true in', 'theorem cert_ok : checkS EBC1S.V2.%s cert = true := by decide +kernel' % nm, '', 'end %s' % mod, '', '#print axioms %s.cert_ok' % mod, '']
    return '\n'.join(o)


if __name__ == '__main__':
    rec = [json.loads(l) for l in open(sys.argv[1])][int(sys.argv[2])]; t0 = time.time()
    b = build(rec); print('chart %s mx %s float residual %.2e largest |Y| %.2e build %.1f s' % (b['chart'], b['mx'], b['F0'], b['condY'], time.time() - t0), flush=True)
    ok = tune(b, rec['check']['radii'], lambda s: print(s, flush=True)); print('RESULT', ok, 'total %.1f s' % (time.time() - t0), flush=True)
    if ok:
        tx = lean_text(b, sys.argv[4], 'whole mass box %s, chart %s, line %s' % (json.dumps(rec['box']), b['chart'], rec.get('line'))); open(sys.argv[3] + '.lean', 'w').write(tx); print('wrote', sys.argv[3] + '.lean', len(tx))
