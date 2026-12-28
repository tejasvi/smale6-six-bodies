"""Certificates in the chart (s, alpha, eta) for masses (c, alpha c, eta alpha c), c = s^3: three families of roots (12 + 2 + 1), their bounds and separations."""
import json
import sys
from fractions import Fraction as Fr
import mpmath as mp
import class_records as cm
gk = cm.gk
SC = cm.SC
S3C = cm.S3C
S3H = cm.S3H
cst, var, add, sub, mul = cm.cst, cm.var, cm.add, cm.sub, cm.mul
yv, pv, cube = cm.yv, cm.pv, cm.cube
CLASSES = cm.CLASSES
coef = cm.coef


def FR(A, B):   # params 0 = s, 1 = alpha, 2 = eps, 3 = s3
    s2 = mul(pv(0), pv(0))
    return [sub(mul(yv(0), yv(0)), add(add(yv(1), mul(pv(1), yv(2))), mul(pv(2), yv(3)))),
            sub(mul(yv(1), yv(1)), add(yv(0), mul(s2, add(mul(pv(1), yv(2)), mul(mul(A, pv(2)), yv(3)))))),
            sub(mul(yv(2), yv(2)), add(yv(0), mul(s2, add(yv(1), mul(mul(B, pv(2)), yv(3)))))),
            sub(mul(yv(3), yv(3)), add(yv(0), mul(s2, add(mul(A, yv(1)), mul(mul(B, pv(1)), yv(2))))))]


gRCE = add(add(add(cube(yv(0)), cube(yv(1))), mul(pv(1), cube(yv(2)))), mul(pv(2), cube(yv(3))))


def FH(A, B):   # params 0 = c, 1 = alpha, 2 = eta, 3 = s3
    a2 = mul(pv(1), pv(1))
    ca2 = mul(mul(pv(0), pv(0)), a2)
    return [sub(mul(ca2, mul(yv(0), yv(0))), add(add(yv(1), yv(2)), mul(pv(2), yv(3)))),
            sub(mul(a2, mul(yv(1), yv(1))), add(add(yv(0), yv(2)), mul(mul(A, pv(2)), yv(3)))),
            sub(mul(yv(2), yv(2)), add(add(yv(0), yv(1)), mul(mul(B, pv(2)), yv(3)))),
            sub(mul(yv(3), yv(3)), add(add(yv(0), mul(A, yv(1))), mul(B, yv(2))))]


gHCE = add(add(add(mul(mul(mul(pv(0), pv(0)), mul(pv(1), pv(1))), cube(yv(0))), mul(mul(pv(1), pv(1)), cube(yv(1)))), cube(yv(2))),
           mul(pv(2), cube(yv(3))))


def FE(A, B):   # params 0 = c, 1 = alpha, 2 = eta, 3 = s3
    t2 = mul(pv(2), pv(2))
    ta2 = mul(t2, mul(pv(1), pv(1)))
    e2 = mul(ta2, mul(pv(0), pv(0)))
    return [sub(mul(e2, mul(yv(0), yv(0))), add(add(yv(1), yv(2)), yv(3))),
            sub(mul(ta2, mul(yv(1), yv(1))), add(add(yv(0), yv(2)), mul(A, yv(3)))),
            sub(mul(t2, mul(yv(2), yv(2))), add(add(yv(0), yv(1)), mul(B, yv(3)))),
            sub(mul(yv(3), yv(3)), add(add(yv(0), mul(A, yv(1))), mul(B, yv(2))))]


_t2 = mul(pv(2), pv(2))
_ta2 = mul(_t2, mul(pv(1), pv(1)))
_e2 = mul(_ta2, mul(pv(0), pv(0)))
gECE = add(add(add(mul(_e2, cube(yv(0))), mul(_ta2, cube(yv(1)))), mul(_t2, cube(yv(2)))), cube(yv(3)))


NTRACK = 24

def kill_for(gfun, gce):
    def kf(y):
        g = gfun(y)
        cc = mp.conj(g) / abs(g)
        cr, ci = int(mp.nint(SC * mp.re(cc))), int(mp.nint(SC * mp.im(cc)))
        return mul(cst(cr, ci), gce), ('g', cr, ci)
    return kf


def cbrt_c(w, k):
    w = mp.mpc(w)
    r = abs(w) ** (mp.mpf(1) / 3)
    th = mp.arg(w) / 3 + 2 * mp.pi * k / 3
    return r * mp.expj(th)


def build1111(cname, pcR, hR, pcH, hH, pcE, hE):
    A_ce, B_ce, lA, lB, singular = CLASSES[cname]
    s3 = mp.mpf(S3C) / SC
    A, B, dA, dB = coef(cname, s3)
    info = {'class': cname, 'ok': True, 'msg': []}
    out = {'R': [], 'H': [], 'E': []}
    # ---------- family R (params s, alpha, eps)
    s, al, ep = [mp.mpf(pcR[i]) / SC for i in range(3)]
    s2 = s * s
    F1 = FR(A_ce, B_ce)
    sl1 = [[gk.slope3(F1[i], 4 + j, 8) for j in range(4)] for i in range(4)]

    def Fr_(X):
        return mp.matrix([X[0]**2 - (X[1] + al*X[2] + ep*X[3]), X[1]**2 - (X[0] + s2*(al*X[2] + A*ep*X[3])),
                          X[2]**2 - (X[0] + s2*(X[1] + B*ep*X[3])), X[3]**2 - (X[0] + s2*(A*X[1] + B*al*X[2]))])

    def Jr(X):
        return mp.matrix([[2*X[0], -1, -al, -ep], [-1, 2*X[1], -s2*al, -s2*A*ep], [-1, -s2, 2*X[2], -s2*B*ep],
                          [-1, -s2*A, -s2*B*al, 2*X[3]]])
    starts = []
    for sg2 in (1, -1):
        for sg3 in (1, -1):
            W = 1 + sg2 * al + sg3 * ep
            for k in range(3):
                u = cbrt_c(W, k)
                starts.append([u * u, u, sg2 * u, sg3 * u])
    try:
        solsR = [cm.newton(Fr_, Jr, X) for X in starts]
    except Exception as ex:
        info['ok'] = False
        info['msg'].append('R newton %s' % ex)
        return info, out, {}
    bR = int(mp.nint(SC * min(abs(X[0]) for X in solsR) ** 2 / 4))
    for X in solsR:
        Fp = mp.matrix(4, 4)   # columns s, alpha, eps, s3
        Fp[0, 1], Fp[0, 2] = -X[2], -X[3]
        Fp[1, 0], Fp[1, 1], Fp[1, 2], Fp[1, 3] = -2*s*(al*X[2] + A*ep*X[3]), -s2*X[2], -s2*A*X[3], -s2*dA*ep*X[3]
        Fp[2, 0], Fp[2, 2], Fp[2, 3] = -2*s*(X[1] + B*ep*X[3]), -s2*B*X[3], -s2*dB*ep*X[3]
        Fp[3, 0], Fp[3, 1], Fp[3, 3] = -2*s*(A*X[1] + B*al*X[2]), -s2*B*X[2], -s2*(dA*X[1] + dB*al*X[2])
        D = {'k': 4, 'n': 4, 'F': F1, 'pc': list(pcR), 'h': list(hR)}
        kf = kill_for(lambda X: X[0]**3 + X[1]**3 + al*X[2]**3 + ep*X[3]**3, gRCE)
        try:
            rec = cm.record(D, X, Jr(X), Fp, sl1, kf, [cm.lbCE(bR)])
        except Exception as ex:
            info['ok'] = False
            info['msg'].append('R record exception %s' % ex)
            return info, out, {}
        out['R'].append((D, rec))
    # ---------- family H (params c, alpha, eta)
    c, al2, et = [mp.mpf(pcH[i]) / SC for i in range(3)]
    F2 = FH(A_ce, B_ce)
    sl2 = [[gk.slope3(F2[i], 4 + j, 8) for j in range(4)] for i in range(4)]
    ca2, a2 = c * c * al2 * al2, al2 * al2

    def Fh(Z):
        return mp.matrix([ca2*Z[0]**2 - (Z[1] + Z[2] + et*Z[3]), a2*Z[1]**2 - (Z[0] + Z[2] + A*et*Z[3]),
                          Z[2]**2 - (Z[0] + Z[1] + B*et*Z[3]), Z[3]**2 - (Z[0] + A*Z[1] + B*Z[2])])

    def Jh(Z):
        return mp.matrix([[2*ca2*Z[0], -1, -1, -et], [-1, 2*a2*Z[1], -1, -A*et], [-1, -1, 2*Z[2], -B*et], [-1, -A, -B, 2*Z[3]]])
    q = mp.sqrt(2 * (1 + A - B))
    def FhP(Z, cc_, aa_, ee_):
        return mp.matrix([cc_*cc_*aa_*aa_*Z[0]**2 - (Z[1] + Z[2] + ee_*Z[3]), aa_*aa_*Z[1]**2 - (Z[0] + Z[2] + A*ee_*Z[3]),
                          Z[2]**2 - (Z[0] + Z[1] + B*ee_*Z[3]), Z[3]**2 - (Z[0] + A*Z[1] + B*Z[2])])
    def JhP(Z, cc_, aa_, ee_):
        return mp.matrix([[2*cc_*cc_*aa_*aa_*Z[0], -1, -1, -ee_], [-1, 2*aa_*aa_*Z[1], -1, -A*ee_], [-1, -1, 2*Z[2], -B*ee_], [-1, -A, -B, 2*Z[3]]])
    solsH = []
    for Z in ([mp.mpf(2), mp.mpf(2), mp.mpf(-2), q], [mp.mpf(2), mp.mpf(2), mp.mpf(-2), -q]):
        Z = mp.matrix(Z)
        for j in range(1, NTRACK + 1):
            f = mp.mpf(j) / NTRACK
            Z = cm.newton(lambda W_: FhP(W_, c, al2 * f, et * f), lambda W_: JhP(W_, c, al2 * f, et * f), Z)
        solsH.append(cm.newton(Fh, Jh, Z))
    KH = int(mp.nint(SC * 4 * (max(abs(Z[0]) for Z in solsH) ** 2 + 1)))
    bH = int(mp.nint(SC * min(abs(Z[0]) for Z in solsH) ** 2 / 4))
    for Z in solsH:
        Fp = mp.matrix(4, 4)   # columns c, alpha, eta, s3
        Fp[0, 0], Fp[0, 1], Fp[0, 2] = 2*c*a2*Z[0]**2, 2*c*c*al2*Z[0]**2, -Z[3]
        Fp[1, 1], Fp[1, 2], Fp[1, 3] = 2*al2*Z[1]**2, -A*Z[3], -dA*et*Z[3]
        Fp[2, 2], Fp[2, 3] = -B*Z[3], -dB*et*Z[3]
        Fp[3, 3] = -(dA*Z[1] + dB*Z[2])
        D = {'k': 4, 'n': 4, 'F': F2, 'pc': list(pcH), 'h': list(hH)}
        kf = kill_for(lambda Z: ca2*Z[0]**3 + a2*Z[1]**3 + Z[2]**3 + et*Z[3]**3, gHCE)
        try:
            rec = cm.record(D, Z, Jh(Z), Fp, sl2, kf, [cm.ubCE(KH), cm.lbCE(bH)])
        except Exception as ex:
            info['ok'] = False
            info['msg'].append('H record exception %s' % ex)
            return info, out, {}
        out['H'].append((D, rec))
    # ---------- family E (params c, alpha, eta)
    c3, al3, et3 = [mp.mpf(pcE[i]) / SC for i in range(3)]
    F3 = FE(A_ce, B_ce)
    sl3 = [[gk.slope3(F3[i], 4 + j, 8) for j in range(4)] for i in range(4)]
    t2, ta2 = et3 * et3, et3 * et3 * al3 * al3
    e2 = ta2 * c3 * c3

    def Fe(Y):
        return mp.matrix([e2*Y[0]**2 - (Y[1] + Y[2] + Y[3]), ta2*Y[1]**2 - (Y[0] + Y[2] + A*Y[3]),
                          t2*Y[2]**2 - (Y[0] + Y[1] + B*Y[3]), Y[3]**2 - (Y[0] + A*Y[1] + B*Y[2])])

    def Je(Y):
        return mp.matrix([[2*e2*Y[0], -1, -1, -1], [-1, 2*ta2*Y[1], -1, -A], [-1, -1, 2*t2*Y[2], -B], [-1, -A, -B, 2*Y[3]]])
    kap = (A + B - 1) ** 2 - 4 * A * B
    solsE = []
    if abs(kap) > mp.mpf(10) ** (-20):
        Y3 = kap / 2
        def FeP(Y, cc_, aa_, ee_):
            tt2, tta2 = ee_ * ee_, ee_ * ee_ * aa_ * aa_
            return mp.matrix([tta2*cc_*cc_*Y[0]**2 - (Y[1] + Y[2] + Y[3]), tta2*Y[1]**2 - (Y[0] + Y[2] + A*Y[3]),
                              tt2*Y[2]**2 - (Y[0] + Y[1] + B*Y[3]), Y[3]**2 - (Y[0] + A*Y[1] + B*Y[2])])
        def JeP(Y, cc_, aa_, ee_):
            tt2, tta2 = ee_ * ee_, ee_ * ee_ * aa_ * aa_
            return mp.matrix([[2*tta2*cc_*cc_*Y[0], -1, -1, -1], [-1, 2*tta2*Y[1], -1, -A], [-1, -1, 2*tt2*Y[2], -B], [-1, -A, -B, 2*Y[3]]])
        Yt = mp.matrix([(1 - A - B) * Y3 / 2, (A - B - 1) * Y3 / 2, -(A - B + 1) * Y3 / 2, Y3])
        for j in range(1, NTRACK + 1):
            f = mp.mpf(j) / NTRACK
            Yt = cm.newton(lambda W_: FeP(W_, c3, al3 * f, et3 * f), lambda W_: JeP(W_, c3, al3 * f, et3 * f), Yt)
        solsE = [cm.newton(Fe, Je, Yt)]
    KE = int(mp.nint(SC * 4 * ((max(abs(Y[0]) for Y in solsE) if solsE else 1) ** 2 + 1)))
    for Y in solsE:
        Fp = mp.matrix(4, 4)   # columns c, alpha, eta, s3
        Fp[0, 0], Fp[0, 1], Fp[0, 2] = 2*ta2*c3*Y[0]**2, 2*t2*al3*c3*c3*Y[0]**2, 2*et3*al3*al3*c3*c3*Y[0]**2
        Fp[1, 1], Fp[1, 2], Fp[1, 3] = 2*t2*al3*Y[1]**2, 2*et3*al3*al3*Y[1]**2, -dA*Y[3]
        Fp[2, 2], Fp[2, 3] = 2*et3*Y[2]**2, -dB*Y[3]
        Fp[3, 3] = -(dA*Y[1] + dB*Y[2])
        D = {'k': 4, 'n': 4, 'F': F3, 'pc': list(pcE), 'h': list(hE)}
        kf = kill_for(lambda Y: e2*Y[0]**3 + ta2*Y[1]**3 + t2*Y[2]**3 + Y[3]**3, gECE)
        try:
            rec = cm.record(D, Y, Je(Y), Fp, sl3, kf, [cm.ubCE(KE)])
        except Exception as ex:
            info['ok'] = False
            info['msg'].append('E record exception %s' % ex)
            return info, out, {}
        out['E'].append((D, rec))
    want = 14 if singular else 15
    n = sum(len(v) for v in out.values())
    if n != want:
        info['ok'] = False
        info['msg'].append('count %d != %d' % (n, want))
    for kind in ('R', 'H', 'E'):
        for i, (D, rc) in enumerate(out[kind]):
            if not (rc['kcheckA'] and rc['zinvOK'] and rc['nzA'] and rc['kill'] and all(rc['extra'])):
                info['ok'] = False
                info['msg'].append('%s%d fails %s' % (kind, i, json.dumps({k: rc[k] for k in ('tune', 'kcheckA', 'zinvOK', 'nzA', 'kill', 'extra', 'rmax')})))
        Ds = [D for D, _ in out[kind]]
        for i1 in range(len(Ds)):
            for i2 in range(i1 + 1, len(Ds)):
                if not cm.disjA(Ds[i1], Ds[i2]):
                    info['ok'] = False
                    info['msg'].append('disjA %s %d %d' % (kind, i1, i2))
    sh = (mp.mpf(pcR[0]) + hR[0]) / SC
    ah = (mp.mpf(pcH[1]) + hH[1]) / SC
    eh = (mp.mpf(pcH[2]) + hH[2]) / SC
    eh3 = (mp.mpf(pcE[2]) + hE[2]) / SC
    seps = {'R/H': sh ** 8 * ah ** 4 * KH <= bR, 'H/E': max(eh, eh3) ** 4 * KE <= bH}
    for k_, v in seps.items():
        if not v:
            info['ok'] = False
            info['msg'].append('separation %s fails' % k_)
    seps['R/E'] = (max(eh, eh3) * ah * sh ** 2) ** 4 * KE <= bR
    if not seps['R/E']:
        info['ok'] = False
        info['msg'].append('separation R/E fails')
    def st(v):
        return [mp.nstr(mp.re(v), 60), mp.nstr(mp.im(v), 60)]
    info['sols'] = {'R': [[st(v) for v in X] for X in solsR], 'H': [[st(v) for v in Z] for Z in solsH],
                    'E': [[st(v) for v in Y] for Y in solsE]}
    bounds = {'bR': bR, 'KH': KH, 'bH': bH, 'KE': KE}
    info.update({'nR': len(out['R']), 'nH': len(out['H']), 'nE': len(out['E'])}, **bounds)
    return info, out, bounds


def I(x):
    v = x * SC
    assert v.denominator == 1, x
    return int(v)


def Iu(x):
    v = x * SC
    return -((-v.numerator) // v.denominator)


def boxes(s0, s1, a0, a1, e0, e1):
    """R box (s, alpha, eps = eta alpha) and the common H / E box (c = s^3, alpha, eta); exact rationals -> centre / half-width Ints"""
    def ch(lo, hi):
        m = (lo + hi) / 2 * SC
        return m.numerator // m.denominator, Iu((hi - lo) / 2) + 1
    ep0, ep1 = e0 * a0, e1 * a1
    c0, c1 = s0 ** 3, s1 ** 3
    pR, hR = zip(ch(s0, s1), ch(a0, a1), ch(ep0, ep1))
    pH, hH = zip(ch(c0, c1), ch(a0, a1), ch(e0, e1))
    return list(pR) + [S3C], list(hR) + [S3H], list(pH) + [S3C], list(hH) + [S3H]


def boxes_exact(s0, s1, a0, a1, e0, e1):
    """exact version of boxes(): centre (lo + hi) / 2 and half-width (hi - lo) / 2 must be integers at scale SC (dyadic data)"""
    def ch(lo, hi):
        return I((lo + hi) / 2), I((hi - lo) / 2)
    pR, hR = zip(ch(s0, s1), ch(a0, a1), ch(e0 * a0, e1 * a1))
    pH, hH = zip(ch(s0 ** 3, s1 ** 3), ch(a0, a1), ch(e0, e1))
    return list(pR) + [S3C], list(hR) + [S3H], list(pH) + [S3C], list(hH) + [S3H]
