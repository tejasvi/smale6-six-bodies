#!/usr/bin/env python3

import sys, os, json, math, importlib.util
from fractions import Fraction as Fr
import mpmath as mp

HERE = __import__('os').path.dirname(__import__('os').path.abspath(__file__))

def load(name, file):
    spec = importlib.util.spec_from_file_location(name, HERE + '/' + file)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod

c1 = load('c1', 'b4_cert_v2.py')
cp1 = load('cp1', 'b4_certp_v3.py')
seg = load('seg', 'b4_seg_v2.py')
gk = c1.gk
SC = c1.SC
mp.mp.dps = 60
cst, var, add, sub, mul = c1.cst, c1.var, c1.add, c1.sub, c1.mul
yv, mv = c1.yv, c1.mv

def linC(A, B, Yv):
    return [add(add(mul(mv(0), Yv(1)), mul(mv(1), Yv(2))), mul(mv(2), Yv(3))),
            add(add(Yv(0), mul(mv(1), Yv(2))), mul(mul(A, mv(2)), Yv(3))),
            add(add(Yv(0), mul(mv(0), Yv(1))), mul(mul(B, mv(2)), Yv(3))),
            add(add(Yv(0), mul(mul(A, mv(0)), Yv(1))), mul(mul(B, mv(1)), Yv(2)))]

def uv_fn(j0):
    def uv(j):
        if j == j0:
            return cst(SC, 0)
        return var(9 + (j if j < j0 else j - 1))
    return uv

def pairF(A, B, j0):
    uv = uv_fn(j0)
    Ls, Lu = linC(A, B, yv), linC(A, B, uv)
    E = [add(sub(mul(yv(i), yv(i)), Ls[i]), mul(var(8), mul(uv(i), uv(i)))) for i in range(4)]
    G = [sub(mul(cst(2 * SC, 0), mul(yv(i), uv(i))), Lu[i]) for i in range(4)]
    return E + G

def fbound(a, h):
    return abs(a[0]) + gk.arad(a, h)

def ubound(D, j):
    n = D['n']
    return fbound((D['cR'][j], list(D['V'][j][:D['k']]), D['rR'][j]), D['h']) + \
        fbound((D['cI'][j], list(D['V'][n + j][:D['k']]), D['rI'][j]), D['h'])

def isqrt_ceil(x):
    r = math.isqrt(x)
    return r if r * r == x else r + 1

def regular_record(F, y, Am, m, pc, h, a, b, cname, slopes):

    mh = [mp.mpf(1)] + m
    J = mp.matrix(4, 4)
    for i in range(4):
        for j in range(4):
            J[i, j] = (2 * y[i] if i == j else 0) - Am[i, j]
    env0 = [mp.mpc(mp.mpf(pc[t]) / SC, 0) for t in range(4)] + [y[j] for j in range(4)]
    hstep = mp.mpf(10) ** (-25)
    Fp = mp.matrix(4, 4)
    for t in range(4):
        e1 = list(env0); e2 = list(env0)
        e1[t] += hstep; e2[t] -= hstep
        for i in range(4):
            Fp[i, t] = (cp1.ce_eval(F[i], e1) - cp1.ce_eval(F[i], e2)) / (2 * hstep)
    dy = -(mp.inverse(J) * Fp)
    V = [[int(mp.nint(SC * mp.re(dy[j, t]))) for t in range(4)] for j in range(4)] + \
        [[int(mp.nint(SC * mp.im(dy[j, t]))) for t in range(4)] for j in range(4)]
    Mi = mp.inverse(c1.realify(J))
    Y = [[int(mp.nint(SC * Mi[a_, c_])) for c_ in range(8)] for a_ in range(8)]
    D = {'k': 4, 'n': 4, 'F': F, 'pc': list(pc), 'h': list(h),
         'cR': [int(mp.nint(SC * mp.re(y[j]))) for j in range(4)], 'cI': [int(mp.nint(SC * mp.im(y[j]))) for j in range(4)],
         'V': V, 'rR': [1] * 4, 'rI': [1] * 4, 'Y': Y}
    okt, worst, r = gk.tune(D, slopes=slopes)
    D['rR'], D['rI'] = r[:4], r[4:]
    okk, wk, _ = gk.kcheckA(D, slopes=slopes)
    Z = gk.zinv(D)
    okz, wz = gk.zinvOK(D, Z)
    ay = [abs(complex(y[j])) for j in range(4)]
    jn = max(range(4), key=lambda j: ay[j])
    oknz = c1.nzA(D, jn)
    g = y[0] ** 3 + m[0] * y[1] ** 3 + m[1] * y[2] ** 3 + m[2] * y[3] ** 3
    e3 = [x ** 3 for x in ay]
    emin = min(e3) / max(e3)
    imin = min(range(4), key=lambda j: ay[j])
    imax = max(range(4), key=lambda j: ay[j])
    kill = None
    tries = [('g',), ('r', imin, imax)]
    for tk in tries:
        if tk[0] == 'r':
            if cp1.posA_safe(D, c1.regCE(tk[1], tk[2]))[0]:
                kill = ('r', tk[1], tk[2])
                break
        elif abs(g) > 0:
            cc = mp.conj(g) / abs(g)
            cr, ci = int(mp.nint(SC * mp.re(cc))), int(mp.nint(SC * mp.im(cc)))
            if cp1.posA_safe(D, mul(cst(cr, ci), c1.gCE))[0]:
                kill = ('g', cr, ci)
                break
    D.update({'Z': Z, 'jn': jn, 'kill': kill})
    ok = okk and okz and oknz and kill is not None
    return ok, D, {'emin': emin, 'kcheckA': okk, 'zinvOK': okz, 'nzA': oknz, 'kill': kill}

def cluster_record(A_ce, B_ce, yp, ym, Am, m, pc, h):
    s = [(yp[j] + ym[j]) / 2 for j in range(4)]
    d = [(yp[j] - ym[j]) / 2 for j in range(4)]
    j0 = max(range(4), key=lambda j: abs(complex(d[j])))
    rr0 = d[j0]
    uh = [d[j] / rr0 for j in range(4)]
    sigma = rr0 ** 2
    F = pairF(A_ce, B_ce, j0)
    others = [j for j in range(4) if j != j0]
    z = list(s) + [sigma] + [uh[j] for j in others]
    env0 = [mp.mpc(mp.mpf(pc[t]) / SC, 0) for t in range(4)] + [mp.mpc(0)] * 8
    hstep = mp.mpf(10) ** (-25)

    def G(zz, env=None):
        e = list(env0 if env is None else env)
        for j in range(8):
            e[4 + j] = zz[j]
        return [cp1.ce_eval(F[i], e) for i in range(8)]

    def jac(zz):
        J = mp.matrix(8, 8)
        for j in range(8):
            zp = list(zz); zm = list(zz)
            zp[j] += hstep; zm[j] -= hstep
            Gp, Gm = G(zp), G(zm)
            for i in range(8):
                J[i, j] = (Gp[i] - Gm[i]) / (2 * hstep)
        return J

    for it in range(60):
        J = jac(z)
        st = mp.lu_solve(J, -mp.matrix(G(z)))
        z = [z[j] + st[j] for j in range(8)]
        if mp.norm(st) < mp.mpf(10) ** (-45):
            break
    J = jac(z)
    Fp = mp.matrix(8, 4)
    for t in range(4):
        e1 = list(env0); e2 = list(env0)
        e1[t] += hstep; e2[t] -= hstep
        G1, G2 = G(z, e1), G(z, e2)
        for i in range(8):
            Fp[i, t] = (G1[i] - G2[i]) / (2 * hstep)
    dz = -(mp.inverse(J) * Fp)
    V = [[int(mp.nint(SC * mp.re(dz[j, t]))) for t in range(4)] for j in range(8)] + \
        [[int(mp.nint(SC * mp.im(dz[j, t]))) for t in range(4)] for j in range(8)]
    Mi = mp.inverse(c1.realify(J))
    Y = [[int(mp.nint(SC * Mi[a_, c_])) for c_ in range(16)] for a_ in range(16)]
    D = {'k': 4, 'n': 8, 'F': F, 'pc': list(pc), 'h': list(h),
         'cR': [int(mp.nint(SC * mp.re(z[j]))) for j in range(8)], 'cI': [int(mp.nint(SC * mp.im(z[j]))) for j in range(8)],
         'V': V, 'rR': [1] * 8, 'rI': [1] * 8, 'Y': Y}
    slopes = [[gk.slope3(F[i], 4 + j, 12) for j in range(8)] for i in range(8)]
    okt, worst, r = gk.tune(D, slopes=slopes)
    D['rR'], D['rI'] = r[:8], r[8:]
    okk, wk, _ = gk.kcheckA(D, slopes=slopes)
    Z = gk.zinv(D)
    okz, wz = gk.zinvOK(D, Z)
    Smax = ubound(D, 4)
    Ub = [SC if j == j0 else ubound(D, 5 + (j if j < j0 else j - 1)) for j in range(4)]
    E = isqrt_ceil(-(-(Smax * max(u * u for u in Ub)) // SC)) + 1
    okb = all(Smax * Ub[j] ** 2 <= E * E * SC for j in range(4))
    Dc = {'k': 4, 'n': 4, 'F': c1.sysF(A_ce, B_ce), 'pc': list(pc), 'h': list(h),
          'cR': D['cR'][:4], 'cI': D['cI'][:4],
          'V': [D['V'][a] for a in range(4)] + [D['V'][a + 4] for a in range(4, 8)],
          'rR': [D['rR'][j] + E for j in range(4)], 'rI': [D['rI'][j] + E for j in range(4)]}
    ay = [abs(complex(z[j])) for j in range(4)]
    jn = max(range(4), key=lambda j: ay[j])
    oknz = c1.nzA(Dc, jn)
    imin = min(range(4), key=lambda j: ay[j])
    imax = max(range(4), key=lambda j: ay[j])
    kill = None
    if cp1.posA_safe(Dc, c1.regCE(imin, imax))[0]:
        kill = ('r', imin, imax)
    else:
        g = z[0] ** 3 + m[0] * z[1] ** 3 + m[1] * z[2] ** 3 + m[2] * z[3] ** 3
        if abs(g) > 0:
            cc = mp.conj(g) / abs(g)
            cr, ci = int(mp.nint(SC * mp.re(cc))), int(mp.nint(SC * mp.im(cc)))
            if cp1.posA_safe(Dc, mul(cst(cr, ci), c1.gCE))[0]:
                kill = ('g', cr, ci)
    info = {'j0': j0, 'sigma': [float(mp.re(z[4])), float(mp.im(z[4]))], 'kcheckA': okk, 'kworst': wk, 'zinvOK': okz,
            'E': E, 'E_float': E / SC, 'bound': okb, 'nzA': oknz, 'kill': kill, 'rmax': max(r)}
    D.update({'Z': Z, 'E': E, 'jn': jn, 'kill': kill, 'j0': j0})
    ok = okk and okz and okb and oknz and kill is not None
    return ok, D, Dc, info

def lean_li(xs):
    return '[' + ', '.join('(%d)' % x for x in xs) + ']'

def lean_lli(rows):
    return '[' + ', '.join(lean_li(r) for r in rows) + ']'

def kill_lean(kill):
    return '.g (%d) (%d)' % (kill[1], kill[2]) if kill[0] == 'g' else '.r %d %d' % (kill[1], kill[2])

def lean_cluster_module(mod, pc, h, Dregs, Dcl):
    L = ['import P1CN.B4.CertCl', '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', '',
         '/-! # %s (b4_cl_v1): class 11 census with a CLUSTER record (collision window), pc = %s, h = %s. -/' % (mod, pc[:3], h[:3]),
         '', 'namespace %s' % mod, '', 'open P1CN.B4 P1CN.B4.Cert HA1.GK', '',
         'def pc : List Int := %s' % lean_li(pc), 'def h : List Int := %s' % lean_li(h), '']
    for k, D in enumerate(Dregs):
        L.append('def r%d : Rec :=\n  { cR := %s, cI := %s,\n    V := %s,\n    rR := %s, rI := %s,\n    Y := %s,\n    Z := %s,\n    jn := %d, kill := %s }' %
                 (k, lean_li(D['cR']), lean_li(D['cI']), lean_lli([row[:4] for row in D['V']]), lean_li(D['rR']), lean_li(D['rI']),
                  lean_lli(D['Y']), lean_lli(D['Z']), D['jn'], kill_lean(D['kill'])))
        L.append('')
    L.append('def recs : List Rec := [%s]' % ', '.join('r%d' % k for k in range(len(Dregs))))
    L.append('')
    L.append('def clrec : ClRec :=\n  { j0 := %d, cR := %s, cI := %s,\n    V := %s,\n    rR := %s, rI := %s,\n    Y := %s,\n    Z := %s,\n    E := %d, jn := %d, kill := %s }' %
             (Dcl['j0'], lean_li(Dcl['cR']), lean_li(Dcl['cI']), lean_lli([row[:4] for row in Dcl['V']]), lean_li(Dcl['rR']),
              lean_li(Dcl['rI']), lean_lli(Dcl['Y']), lean_lli(Dcl['Z']), Dcl['E'], Dcl['jn'], kill_lean(Dcl['kill'])))
    L.append('')
    for k in range(len(Dregs)):
        L.append('theorem ok%d : recOK cOne cOne pc h r%d = true := by decide +kernel' % (k, k))
        L.append('theorem dc%d : (recD cOne cOne pc h r%d).disjA (recDC cOne cOne pc h clrec) = true := by decide +kernel' % (k, k))
    L.append('')
    L.append('theorem okpairs : pairsOK cOne cOne pc h recs = true := by decide +kernel')
    L.append('theorem okcl : clOK cOne cOne pc h clrec = true := by decide +kernel')
    L.append('')
    oks = ', '.join('ok%d' % k for k in range(len(Dregs)))
    dcs = ', '.join('dc%d' % k for k in range(len(Dregs)))
    L.append('theorem ok : certOKCl cOne cOne pc h recs clrec = true := by')
    L.append('  unfold certOKCl certOK')
    L.append('  rw [okpairs, okcl]')
    L.append('  simp only [recs, List.all_cons, List.all_nil, %s, %s, Bool.and_true, Bool.true_and]' % (oks, dcs))
    L += ['', 'end %s' % mod, '', '#print axioms %s.ok' % mod]
    return '\n'.join(L) + '\n'

def main():
    leg = sys.argv[1]
    A = [Fr(x) for x in sys.argv[2].split(',')]
    B = [Fr(x) for x in sys.argv[3].split(',')]
    cc1, cc2 = Fr(sys.argv[4]), Fr(sys.argv[5])
    K = int(sys.argv[6])
    leandir = 'elsewhere/lean/P1CN/B4/SG/%s' % leg
    os.makedirs(leandir, exist_ok=True)
    p, hh = seg.box_of(A, B, cc1, cc2)
    pc = p + [c1.S3C]
    h = hh + [c1.S3H]
    out = {'leg': leg, 'c1': str(cc1), 'c2': str(cc2), 'p': p, 'h': hh, 'classes': {}}
    allok = True

    for c in ['1w', 'w1', 'ww', 'ww2']:
        info, Ds = c1.build_class(c, pc, h)
        out['classes'][c] = {'ok': info['ok'], 'msg': info['msg'][:3]}
        allok = allok and info['ok']
        with open(os.path.join(leandir, 'W%d_%s.lean' % (K, c)), 'w') as f:
            f.write(c1.lean_class('P1CN.B4.SG.%s.W%d_%s' % (leg, K, c), c, pc, h, Ds))

    m = [mp.mpf(pc[t]) / SC for t in range(3)]
    Am, sols = c1.solve_all(m, 1, 1, 15)
    best = None
    for i1 in range(len(sols)):
        for i2 in range(i1 + 1, len(sols)):
            dd = float(mp.norm(sols[i1] - sols[i2]))
            if best is None or dd < best[0]:
                best = (dd, i1, i2)
    F = c1.sysF(c1.cOne, c1.cOne)
    slopes = [[gk.slope3(F[i], 4 + j, 8) for j in range(4)] for i in range(4)]
    Dregs, regok = [], True
    for i, y in enumerate(sols):
        if i in (best[1], best[2]):
            continue
        ok, D, rinfo = regular_record(F, y, Am, m, pc, h, 1, 1, '11', slopes)
        regok = regok and ok
        Dregs.append(D)
    okc, Dcl, Dc, cinfo = cluster_record(c1.cOne, c1.cOne, sols[best[1]], sols[best[2]], Am, m, pc, h)
    disj = all(c1.disjA(Dregs[i], Dregs[j]) for i in range(len(Dregs)) for j in range(i + 1, len(Dregs)))
    disjc = all(c1.disjA(D, Dc) for D in Dregs)
    ok11 = len(sols) == 15 and regok and okc and disj and disjc
    out['classes']['11'] = {'ok': ok11, 'nsol': len(sols), 'pair_dist': best[0], 'regular_ok': regok, 'cluster': cinfo,
                            'disj': disj, 'disj_cluster': disjc}
    allok = allok and ok11
    with open(os.path.join(leandir, 'W%d_11.lean' % K), 'w') as f:
        f.write(lean_cluster_module('P1CN.B4.SG.%s.W%d_11' % (leg, K), pc, h, Dregs, Dcl))
    with open(os.path.join(leandir, 'cl_%s_W%d.json' % (leg, K)), 'w') as f:
        json.dump(out, f, indent=1, default=str)
    print(json.dumps(out['classes'], default=str)[:1500])
    print('ALL OK' if allok else 'NOT ALL OK')

if __name__ == '__main__':
    main()
