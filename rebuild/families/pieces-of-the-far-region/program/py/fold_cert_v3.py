#!/usr/bin/env python3
"""fold_cert_v3: 3+1 FOLD class-census certificates for FarS0W1H1.Fold.certOKFold (clOKP).
v2 = v1 + PAIR KILL on the pair box (pkCE: |P|^4 - |sigma|^2 |Q|^4 > 0, CE tree identical to FarS0W1H1.Fold.pkCE; no kill on the
cluster box) + b2 = 4 ehi^4 K2 + 1 (B31 separation only).

Box (c, d, e, s): centre pc / half-widths h at scale SC = 2^80, slot 3 = s = sqrt 3 (an earlier package Mix31 format; e in [0, ehi]).
Per class (A, B):
 * the 7 nonzero heavy triples of (1, c, d) (an earlier package heavy_sols) lifted by x3 = +-sqrt(y0 + A c y1 + B d y2) = 14 solutions;
 * the two CLOSEST heavy triples (the fold pair T, T1) give 2 CLUSTER records P1CN.B4.Cert.ClRec: pairs (T,+)(T1,+) and
   (T,-)(T1,-); pair system pairF (s, sigma, u), u_j0 = 1 (Newton from the lifted heavy pair at the box centre), Krawczyk on the
   8 unknowns, cluster box = s-box + E (E from the clOK bound), g-kill and lbCE b2 on the cluster box (FarS0W1H1.Fold.clOKF);
 * the other 5 triples x 2 = 10 family-A records (an earlier package recOKA: sysF + lbCE b2, g-kill);
 * family B31 = 1 record (an earlier package FB31 + ubCE K2; none for ww2).
Checks = certOKFold: records, pairwise disjA (A-A, B-B, Cl-Cl via cluster boxes), disjA (A, cluster box), separation
ehi^4 K2 <= b2.  Lean modules: one per class, `ok : certOKFold ... = true := by decide +kernel` + allGM checks.
usage: fold_cert_v3.py NAME c0 d0 hc hd ehi OUTDIR [classes]     (reals; e in [0, ehi]; run with venv_sym python3 -I)
"""
import sys, os, json, math, importlib.util
import mpmath as mp

HERE = __import__('os').path.normpath(__import__('os').path.dirname(__import__('os').path.abspath(__file__)) + '/kit')


def load(name, file):
    spec = importlib.util.spec_from_file_location(name, HERE + '/' + file)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


m31 = load('m31', 'regM_certmix31_v1_copy.py')
cm = m31.cm
gk = cm.gk
SC = cm.SC
S3C, S3H = cm.S3C, cm.S3H
mp.mp.dps = 60
cst, var, add, sub, mul = cm.cst, cm.var, cm.add, cm.sub, cm.mul
yv, mv = cm.yv, cm.mv
CLASSES, coef = cm.CLASSES, cm.coef


def ce_eval(e, env):
    t = e[0]
    if t == 'cst':
        return mp.mpc(mp.mpf(e[1]) / SC, mp.mpf(e[2]) / SC)
    if t == 'var':
        return env[e[1]]
    if t == 'add':
        return ce_eval(e[1], env) + ce_eval(e[2], env)
    if t == 'sub':
        return ce_eval(e[1], env) - ce_eval(e[2], env)
    if t == 'mul':
        return ce_eval(e[1], env) * ce_eval(e[2], env)
    if t == 'conj':
        return mp.conj(ce_eval(e[1], env))
    raise ValueError(t)


# ---------- P1CN.B4.Cert.linC / uv / pairF (CE trees identical to the Lean definitions)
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


def cube(e):
    return mul(e, mul(e, e))


def sgv():
    return var(8)


def pkPt(j0, j):
    uv = uv_fn(j0)
    return add(cube(yv(j)), mul(cst(3 * SC, 0), mul(sgv(), mul(yv(j), mul(uv(j), uv(j))))))


def pkQt(j0, j):
    uv = uv_fn(j0)
    return add(mul(cst(3 * SC, 0), mul(mul(yv(j), yv(j)), uv(j))), mul(sgv(), cube(uv(j))))


def pkP(j0):
    return add(add(add(pkPt(j0, 0), mul(mv(0), pkPt(j0, 1))), mul(mv(1), pkPt(j0, 2))), mul(mv(2), pkPt(j0, 3)))


def pkQ(j0):
    return add(add(add(pkQt(j0, 0), mul(mv(0), pkQt(j0, 1))), mul(mv(1), pkQt(j0, 2))), mul(mv(2), pkQt(j0, 3)))


def nsqE(e):
    return mul(e, ('conj', e))


def pkCE(j0):
    return sub(mul(nsqE(pkP(j0)), nsqE(pkP(j0))), mul(nsqE(sgv()), mul(nsqE(pkQ(j0)), nsqE(pkQ(j0)))))


def fbound(a, h):
    return abs(a[0]) + gk.arad(a, h)


def ubound(D, j):
    n, k = D['n'], D['k']
    return fbound((D['cR'][j], list(D['V'][j][:k]), D['rR'][j]), D['h']) + \
        fbound((D['cI'][j], list(D['V'][n + j][:k]), D['rI'][j]), D['h'])


def isqrt_ceil(x):
    r = math.isqrt(x)
    return r if r * r == x else r + 1


def gkill(m, y):
    g = y[0] ** 3 + m[0] * y[1] ** 3 + m[1] * y[2] ** 3 + m[2] * y[3] ** 3
    cc = mp.conj(g) / abs(g)
    cr, ci = int(mp.nint(SC * mp.re(cc))), int(mp.nint(SC * mp.im(cc)))
    return mul(cst(cr, ci), cm.gCE), ('g', cr, ci), g


def cluster_record(A_ce, B_ce, yp, ym, pc, h, b2, m):
    """P1CN.B4.Cert.ClRec for the merging pair (yp, ym) (approximate start), FarS0W1H1.Fold.clOKF checks"""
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
        return [ce_eval(F[i], e) for i in range(8)]

    def jac(zz):
        J = mp.matrix(8, 8)
        for j in range(8):
            zp = list(zz); zm = list(zz)
            zp[j] += hstep; zm[j] -= hstep
            Gp, Gm = G(zp), G(zm)
            for i in range(8):
                J[i, j] = (Gp[i] - Gm[i]) / (2 * hstep)
        return J

    conv = False
    for it in range(80):
        J = jac(z)
        st = mp.lu_solve(J, -mp.matrix(G(z)))
        z = [z[j] + st[j] for j in range(8)]
        if mp.norm(st) < mp.mpf(10) ** (-45):
            conv = True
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
    Mi = mp.inverse(cm.realify(J))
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
    # v3: per-coordinate widening E_j >= sqrt(|sigma|) |u_j| (FarS0W1H1.Fold.clOKF2 bound check)
    E = [isqrt_ceil(-(-(Smax * Ub[j] * Ub[j]) // SC)) + 1 for j in range(4)]
    okb = all(Smax * Ub[j] ** 2 <= E[j] * E[j] * SC for j in range(4))
    Dc = {'k': 4, 'n': 4, 'F': cm.sysF(A_ce, B_ce), 'pc': list(pc), 'h': list(h),
          'cR': D['cR'][:4], 'cI': D['cI'][:4],
          'V': [D['V'][a] for a in range(4)] + [D['V'][a + 4] for a in range(4, 8)],
          'rR': [D['rR'][j] + E[j] for j in range(4)], 'rI': [D['rI'][j] + E[j] for j in range(4)]}
    ay = [abs(complex(z[j])) for j in range(4)]
    jn = max(range(4), key=lambda j: ay[j])
    oknz = cm.nzA(Dc, jn)
    gval = z[0] ** 3 + m[0] * z[1] ** 3 + m[1] * z[2] ** 3 + m[2] * z[3] ** 3
    okkill, kmargin = gk.posA(D, pkCE(j0))
    kd = ('g', 0, 0)
    # v3: cluster-vs-B31 separation on the largest coordinate jn: |x_jn|^2 > bc / SC on the cluster box (lbCEj jn bc)
    oklb = gk.posA(Dc, sub(cm.nsq(jn), cst(b2, 0)))[0]
    info = {'j0': j0, 'newton_conv': conv, 'sigma': [float(mp.re(z[4])), float(mp.im(z[4]))], 'tune': okt, 'kcheckA': okk,
            'zinvOK': okz, 'E_float': max(E) / SC, 'E_list': [x / SC for x in E], 'bound': okb, 'nzA': oknz, 'kill': okkill,
            'kill_margin': float(kmargin), 'lb': oklb, 'jn': jn, 'rmax_float': max(r) / SC,
            'g_centre': [float(mp.re(gval)), float(mp.im(gval))], 's': [[float(mp.re(v)), float(mp.im(v))] for v in z[:4]]}
    D.update({'Z': Z, 'E': E, 'jn': jn, 'kill': kd, 'j0': j0})
    ok = okk and okz and okb and oknz and okkill and oklb
    return ok, D, Dc, info


def build_fold(cname, pc, h, ehi):
    A_ce, B_ce, lA, lB, singular = CLASSES[cname]
    s3 = mp.mpf(S3C) / SC
    A, B, dA, dB = coef(cname, s3)
    info = {'class': cname, 'ok': True, 'msg': []}
    c, d, e = [mp.mpf(pc[t]) / SC for t in range(3)]
    m = [c, d, e]
    FA = cm.sysF(A_ce, B_ce)
    slA = [[gk.slope3(FA[i], 4 + j, 8) for j in range(4)] for i in range(4)]

    def Fa(y):
        return mp.matrix([y[0]**2 - (m[0]*y[1] + m[1]*y[2] + m[2]*y[3]), y[1]**2 - (y[0] + m[1]*y[2] + A*m[2]*y[3]),
                          y[2]**2 - (y[0] + m[0]*y[1] + B*m[2]*y[3]), y[3]**2 - (y[0] + A*m[0]*y[1] + B*m[1]*y[2])])

    def Ja(y):
        return mp.matrix([[2*y[0], -m[0], -m[1], -m[2]], [-1, 2*y[1], -m[1], -A*m[2]], [-1, -m[0], 2*y[2], -B*m[2]],
                          [-1, -A*m[0], -B*m[1], 2*y[3]]])

    hs = m31.heavy_sols(c, d)
    if len(hs) != 7:
        info['ok'] = False; info['msg'].append('heavy count %d' % len(hs)); return info, None
    best = None
    for i1 in range(7):
        for i2 in range(i1 + 1, 7):
            dd = float(mp.norm(mp.matrix(hs[i1]) - mp.matrix(hs[i2])))
            if best is None or dd < best[0]:
                best = (dd, i1, i2)
    dsec = sorted(float(mp.norm(mp.matrix(hs[i1]) - mp.matrix(hs[i2]))) for i1 in range(7) for i2 in range(i1 + 1, 7))[1]
    info['fold_pair_dist'] = best[0]; info['second_dist'] = dsec
    T, T1 = hs[best[1]], hs[best[2]]

    def lift(y, sg):
        return [y[0], y[1], y[2], sg * mp.sqrt(y[0] + A * c * y[1] + B * d * y[2])]

    # family A: the other 5 heavy triples x 2 signs
    startsA = [lift(hs[i], sg) for i in range(7) if i not in (best[1], best[2]) for sg in (1, -1)]
    solsA = [cm.newton(Fa, Ja, y) for y in startsA]
    # clusters: lifted pairs (sign of x3 matched through T's lift)
    pairs = []
    for sg in (1, -1):
        yp = lift(T, sg)
        q1 = lift(T1, 1); q2 = lift(T1, -1)
        ym = q1 if mp.norm(mp.matrix(q1) - mp.matrix(yp)) < mp.norm(mp.matrix(q2) - mp.matrix(yp)) else q2
        pairs.append((yp, ym))
    minx0 = min([abs(y[0]) for y in solsA] + [abs(p[0][0]) for p in pairs] + [abs(p[1][0]) for p in pairs])
    # v2: K2 from the B31 solution first, then the SMALLEST b2 with ehi^4 K2 <= b2 (only the B31 separation needs b2)
    FBs = m31.FB31(A_ce, B_ce)

    def Fb(Y):
        return mp.matrix([e*e*Y[0]**2 - (c*Y[1] + d*Y[2] + Y[3]), e*e*Y[1]**2 - (Y[0] + d*Y[2] + A*Y[3]),
                          e*e*Y[2]**2 - (Y[0] + c*Y[1] + B*Y[3]), Y[3]**2 - (Y[0] + A*c*Y[1] + B*d*Y[2])])

    def Jb(Y):
        return mp.matrix([[2*e*e*Y[0], -c, -d, -1], [-1, 2*e*e*Y[1], -d, -A], [-1, -c, 2*e*e*Y[2], -B],
                          [-1, -A*c, -B*d, 2*Y[3]]])
    solsB = [cm.newton(Fb, Jb, Y) for Y in m31.famB31_start(c, d, A, B)]
    solsB = [Y for Y in solsB if mp.norm(Y) > mp.mpf(10) ** (-20)]
    maxY0 = max(abs(Y[0]) for Y in solsB) if solsB else mp.mpf(1)
    K2 = int(mp.nint(SC * 4 * (maxY0 ** 2 + 1)))
    b2 = int(mp.ceil(4 * ehi ** 4 * K2)) + 1
    # v3: all-coordinate B31 bound Kc (ybOKB) and the cluster-vs-B31 bound bc with ehi^2 Kc <= bc
    maxYall = max(abs(Y[j]) for Y in solsB for j in range(4)) if solsB else mp.mpf(1)
    Kc = int(mp.nint(SC * 4 * (maxYall ** 2 + 1)))
    bc = int(mp.ceil(4 * ehi ** 2 * Kc)) + 1
    DsA, recsA = [], []
    for y in solsA:
        Fp = mp.matrix(4, 4)
        Fp[0, 0], Fp[0, 1], Fp[0, 2] = -y[1], -y[2], -y[3]
        Fp[1, 1], Fp[1, 2], Fp[1, 3] = -y[2], -A*y[3], -dA*m[2]*y[3]
        Fp[2, 0], Fp[2, 2], Fp[2, 3] = -y[1], -B*y[3], -dB*m[2]*y[3]
        Fp[3, 0], Fp[3, 1], Fp[3, 3] = -A*y[1], -B*y[2], -(dA*m[0]*y[1] + dB*m[1]*y[2])
        D = {'k': 4, 'n': 4, 'F': FA, 'pc': list(pc), 'h': list(h)}

        def kfA(y):
            kce, kd, _ = gkill(m, y)
            return kce, kd
        try:
            rec = cm.record(D, y, Ja(y), Fp, slA, kfA, [cm.lbCE(b2)])
        except Exception as ex:
            info['ok'] = False; info['msg'].append('A record exception %s' % ex); return info, None
        DsA.append(D); recsA.append(rec)
    # family B31 (solutions / K2 computed above)
    slB = [[gk.slope3(FBs[i], 4 + j, 8) for j in range(4)] for i in range(4)]
    DsB, recsB = [], []
    for Y in solsB:
        Fp = mp.matrix(4, 4)
        Fp[0, 0], Fp[0, 1], Fp[0, 2] = -Y[1], -Y[2], 2*e*Y[0]**2
        Fp[1, 1], Fp[1, 2], Fp[1, 3] = -Y[2], 2*e*Y[1]**2, -dA*Y[3]
        Fp[2, 0], Fp[2, 2], Fp[2, 3] = -Y[1], 2*e*Y[2]**2, -dB*Y[3]
        Fp[3, 0], Fp[3, 1], Fp[3, 3] = -A*Y[1], -B*Y[2], -(dA*c*Y[1] + dB*d*Y[2])
        D = {'k': 4, 'n': 4, 'F': FBs, 'pc': list(pc), 'h': list(h)}

        def kfB(Y):
            g = e*e*(Y[0]**3 + c*Y[1]**3 + d*Y[2]**3) + Y[3]**3; cc = mp.conj(g) / abs(g)
            cr, ci = int(mp.nint(SC * mp.re(cc))), int(mp.nint(SC * mp.im(cc)))
            return mul(cst(cr, ci), m31.gB31CE), ('g', cr, ci)
        try:
            rec = cm.record(D, Y, Jb(Y), Fp, slB, kfB, [cm.ubCE(K2)] + [sub(cst(Kc, 0), cm.nsq(j)) for j in range(4)])
        except Exception as ex:
            info['ok'] = False; info['msg'].append('B record exception %s' % ex); return info, None
        DsB.append(D); recsB.append(rec)
    # clusters
    DsCl, DsC, cinfos = [], [], []
    for (yp, ym) in pairs:
        try:
            okc, Dcl, Dc, ci = cluster_record(A_ce, B_ce, yp, ym, pc, h, bc, m)
        except Exception as ex:
            info['ok'] = False; info['msg'].append('cluster exception %s' % ex); return info, None
        DsCl.append(Dcl); DsC.append(Dc); cinfos.append(ci)
        if not okc:
            info['ok'] = False; info['msg'].append('cluster fails %s' % json.dumps(ci))
    want = 14 if singular else 15
    if len(DsA) + len(DsB) + 2 * len(DsCl) != want:
        info['ok'] = False; info['msg'].append('count %d + %d + 2*%d != %d' % (len(DsA), len(DsB), len(DsCl), want))
    for kind, recs in (('A', recsA), ('B', recsB)):
        for i, rc in enumerate(recs):
            if not (rc['kcheckA'] and rc['zinvOK'] and rc['nzA'] and rc['kill'] and all(rc['extra'])):
                info['ok'] = False
                info['msg'].append('%s%d fails %s' % (kind, i, json.dumps({k: rc[k] for k in ('tune', 'kcheckA', 'zinvOK', 'nzA', 'kill', 'extra', 'rmax', 'y')})))
    for kind, Ds in (('A', DsA), ('B', DsB), ('C', DsC)):
        for i1 in range(len(Ds)):
            for i2 in range(i1 + 1, len(Ds)):
                if not cm.disjA(Ds[i1], Ds[i2]):
                    info['ok'] = False; info['msg'].append('disjA %s %d %d' % (kind, i1, i2))
    for i1, D in enumerate(DsA):
        for i2, Dc in enumerate(DsC):
            if not cm.disjA(D, Dc):
                info['ok'] = False; info['msg'].append('disjA A%d C%d' % (i1, i2))
    sep_ok = ehi ** 4 * K2 <= b2 and ehi ** 2 * Kc <= bc and ehi <= 1
    if not sep_ok:
        info['ok'] = False; info['msg'].append('separation fails')
    info.update({'nA': len(DsA), 'nB': len(DsB), 'nC': len(DsCl), 'b2': b2, 'K2': K2, 'Kc': Kc, 'bc': bc, 'sep_ok': bool(sep_ok),
                 'minx0': float(minx0), 'maxY0': float(maxY0), 'clusters': cinfos,
                 'rmaxA': max([rc['rmax'] for rc in recsA]) / SC if recsA else 0})
    return info, (DsA, DsB, DsCl, b2, K2, Kc, bc)


def lean_clrec(D):
    """FarS0W1H1.Fold.FClRec (per-coordinate E, no kill field)"""
    return ('  { j0 := %d, cR := %s, cI := %s,\n    V := %s,\n    rR := %s, rI := %s,\n    Y := %s,\n    Z := %s,\n'
            '    E := %s, jn := %d }' %
            (D['j0'], cm.lean_li(D['cR']), cm.lean_li(D['cI']), cm.lean_lli([row[:4] for row in D['V']]), cm.lean_li(D['rR']),
             cm.lean_li(D['rI']), cm.lean_lli(D['Y']), cm.lean_lli(D['Z']), cm.lean_li(D['E']), D['jn']))


def lean_module_fold(modname, cname, pc, h, DsA, DsB, DsCl, b2, K2, Kc, bc):
    A_ce, B_ce, lA, lB, singular = CLASSES[cname]
    L = ['import FarS0W1H1.FoldClDefsV2', '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', '',
         '/-! # %s (farS0w1h1 fold_cert_v3): 3+1 FOLD census certificate (V2 type), class %s (%d A + %d B31 + %d cluster records). '
         'Box (c, d, e) pc = %s, h = %s (scale 2^80). -/' % (modname, cname, len(DsA), len(DsB), len(DsCl), pc[:3], h[:3]),
         '', 'namespace %s' % modname, '',
         'open FarS0W1H1.Fold RegMhR1.Mix RegMhR1.Mix31 P1CN.B4 P1CN.B4.Cert HA1.GK', '',
         'noncomputable def pc : List Int := %s' % cm.lean_li(pc), 'noncomputable def h : List Int := %s' % cm.lean_li(h),
         'noncomputable def b2 : Int := %d' % b2, 'noncomputable def K2 : Int := %d' % K2,
         'noncomputable def Kc : Int := %d' % Kc, 'noncomputable def bc : Int := %d' % bc, '',
         'noncomputable def recsA : List Rec := [', ',\n'.join(cm.lean_rec(D) for D in DsA), '  ]', '',
         'noncomputable def recsB : List Rec := [', ',\n'.join(cm.lean_rec(D) for D in DsB), '  ]', '',
         'noncomputable def cls : List FClRec := [', ',\n'.join(lean_clrec(D) for D in DsCl), '  ]', '',
         'theorem ok : certOKFold2 %s %s pc h recsA recsB cls K2 b2 Kc bc = true := by decide +kernel' % (lA, lB),
         'theorem gA : allGM recsA = true := by decide +kernel', 'theorem gB : allGM recsB = true := by decide +kernel', '',
         'end %s' % modname, '', '#print axioms %s.ok' % modname, '#print axioms %s.gA' % modname, '#print axioms %s.gB' % modname]
    return '\n'.join(L) + '\n'


def main():
    name = sys.argv[1]
    c0, d0, hc, hd, ehi = [mp.mpf(x) for x in sys.argv[2:7]]
    outdir = sys.argv[7]
    cls = sys.argv[8].split(',') if len(sys.argv) > 8 else list(CLASSES)
    # (the output folder is free)
    os.makedirs(outdir, exist_ok=True)

    def I(x): return int(mp.nint(x * SC))

    def Iu(x): return int(mp.ceil(x * SC))
    pc = [I(c0), I(d0), I(ehi / 2), S3C]
    h = [Iu(hc), Iu(hd), Iu(ehi / 2), S3H]
    ehi_box = (mp.mpf(pc[2]) + h[2]) / SC
    summary = {'name': name, 'pc': pc, 'h': h, 'c0': str(c0), 'd0': str(d0), 'hc': str(hc), 'hd': str(hd), 'ehi': str(ehi),
               'classes': {}}
    allok = True
    for cn in cls:
        info, data = build_fold(cn, pc, h, ehi_box)
        summary['classes'][cn] = info
        allok = allok and info['ok']
        if data is not None:
            DsA, DsB, DsCl, b2, K2, Kc, bc = data
            mod = 'FarS0W1H1.FoldD.%s_%s' % (name, cn)
            with open(os.path.join(outdir, '%s_%s.lean' % (name, cn)), 'w') as f:
                f.write(lean_module_fold(mod, cn, pc, h, DsA, DsB, DsCl, b2, K2, Kc, bc))
        print('class %s: ok %s nA %s nB %s nC %s fold_pair_dist %.3g second %.3g msgs %d' %
              (cn, info['ok'], info.get('nA'), info.get('nB'), info.get('nC'), info.get('fold_pair_dist', -1),
               info.get('second_dist', -1), len(info['msg'])), flush=True)
        for ci in info.get('clusters', []):
            print('   cluster j0 %d conv %s sigma %s E %.3g kcheckA %s zinv %s bound %s nz %s pairkill %s (margin %.3g) lb %s rmax %.3g g %s' %
                  (ci['j0'], ci['newton_conv'], ci['sigma'], ci['E_float'], ci['kcheckA'], ci['zinvOK'], ci['bound'], ci['nzA'],
                   ci['kill'], ci['kill_margin'], ci['lb'], ci['rmax_float'], ci['g_centre']), flush=True)
        print('   b2 %.3g K2 %.3g minx0 %.3g rmaxA %.3g' % (info.get('b2', 0) / SC, info.get('K2', 0) / SC, info.get('minx0', 0),
              info.get('rmaxA', 0)), flush=True)
        for mm in info['msg'][:8]:
            print('   ', mm[:400], flush=True)
    print('ALL OK' if allok else 'NOT ALL OK', flush=True)
    with open(os.path.join(outdir, name + '_summary.json'), 'w') as f:
        json.dump(summary, f, indent=1, default=str)


if __name__ == '__main__':
    main()
