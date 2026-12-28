"""Part 1: build13(class, box) finds the 12 zeros of family R and the 3 (class ww2: 2) of family H for one box, their balls, and the bounds that keep the two families apart."""
import mpmath as mp
import json
import old_chart as g1
import light_roots as pb

cm, gk, SC, S3C = g1.cm, g1.gk, g1.SC, g1.S3C
mp.mp.dps = 60

def build13(cname, pcR, hR, pcH, hH):
    A_ce, B_ce, lA, lB, singular = g1.CLASSES[cname]
    s3 = mp.mpf(S3C) / SC
    A, B, dA, dB = g1.coef(cname, s3)
    info = {'class': cname, 'ok': True, 'msg': []}
    out = {'R': [], 'H': [], 'E': []}
    # ---------- family R (params s, alpha, eps): identical to build1111
    s, al, ep = [mp.mpf(pcR[i]) / SC for i in range(3)]
    s2 = s * s
    F1 = g1.FR(A_ce, B_ce)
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
            if abs(W) < mp.mpf(10) ** -12:
                info['ok'] = False
                info['msg'].append('R W~0')
                return info, out, {}
            for k in range(3):
                u = g1.cbrt_c(W, k)
                starts.append([u * u, u, sg2 * u, sg3 * u])
    try:
        solsR = [cm.newton(Fr_, Jr, X) for X in starts]
    except Exception as ex:
        info['ok'] = False
        info['msg'].append('R newton %s' % ex)
        return info, out, {}
    bR = int(mp.nint(SC * min(abs(X[0]) for X in solsR) ** 2 / 4))
    for X in solsR:
        Fp = mp.matrix(4, 4)
        Fp[0, 1], Fp[0, 2] = -X[2], -X[3]
        Fp[1, 0], Fp[1, 1], Fp[1, 2], Fp[1, 3] = -2*s*(al*X[2] + A*ep*X[3]), -s2*X[2], -s2*A*X[3], -s2*dA*ep*X[3]
        Fp[2, 0], Fp[2, 2], Fp[2, 3] = -2*s*(X[1] + B*ep*X[3]), -s2*B*X[3], -s2*dB*ep*X[3]
        Fp[3, 0], Fp[3, 1], Fp[3, 3] = -2*s*(A*X[1] + B*al*X[2]), -s2*B*X[2], -s2*(dA*X[1] + dB*al*X[2])
        D = {'k': 4, 'n': 4, 'F': F1, 'pc': list(pcR), 'h': list(hR)}
        kf = g1.kill_for(lambda X: X[0]**3 + X[1]**3 + al*X[2]**3 + ep*X[3]**3, g1.gRCE)
        try:
            rec = cm.record(D, X, Jr(X), Fp, sl1, kf, [cm.lbCE(bR)])
        except Exception as ex:
            info['ok'] = False
            info['msg'].append('R record exception %s' % ex)
            return info, out, {}
        out['R'].append((D, rec))
    # ---------- family H: 3 light roots (2 for ww2) from the c = 0 cubic
    c, al2, et = [mp.mpf(pcH[i]) / SC for i in range(3)]
    F2 = g1.FH(A_ce, B_ce)
    sl2 = [[gk.slope3(F2[i], 4 + j, 8) for j in range(4)] for i in range(4)]
    ca2, a2 = c * c * al2 * al2, al2 * al2

    def Fh(Z):
        return mp.matrix([ca2*Z[0]**2 - (Z[1] + Z[2] + et*Z[3]), a2*Z[1]**2 - (Z[0] + Z[2] + A*et*Z[3]),
                          Z[2]**2 - (Z[0] + Z[1] + B*et*Z[3]), Z[3]**2 - (Z[0] + A*Z[1] + B*Z[2])])

    def Jh(Z):
        return mp.matrix([[2*ca2*Z[0], -1, -1, -et], [-1, 2*a2*Z[1], -1, -A*et], [-1, -1, 2*Z[2], -B*et], [-1, -A, -B, 2*Z[3]]])

    def FhC(Z, cc):
        return mp.matrix([cc*cc*a2*Z[0]**2 - (Z[1] + Z[2] + et*Z[3]), a2*Z[1]**2 - (Z[0] + Z[2] + A*et*Z[3]),
                          Z[2]**2 - (Z[0] + Z[1] + B*et*Z[3]), Z[3]**2 - (Z[0] + A*Z[1] + B*Z[2])])

    def JhC(Z, cc):
        return mp.matrix([[2*cc*cc*a2*Z[0], -1, -1, -et], [-1, 2*a2*Z[1], -1, -A*et], [-1, -1, 2*Z[2], -B*et], [-1, -A, -B, 2*Z[3]]])
    try:
        stH = pb.light_starts(al2, et, A, B, singular)
        solsH = []
        for Z in stH:
            Z = mp.matrix(Z)
            for t in (1, 2, 4, 8):
                cc = c * t / 8
                Z = cm.newton(lambda W_: FhC(W_, cc), lambda W_: JhC(W_, cc), Z)
            solsH.append(cm.newton(Fh, Jh, Z))
    except Exception as ex:
        info['ok'] = False
        info['msg'].append('H newton %s' % ex)
        return info, out, {}
    wantH = 2 if singular else 3
    if len(solsH) != wantH:
        info['ok'] = False
        info['msg'].append('H count %d' % len(solsH))
        return info, out, {}
    KH = int(mp.nint(SC * 4 * (max(abs(Z[0]) for Z in solsH) ** 2 + 1)))
    bH = int(mp.nint(SC * min(abs(Z[0]) for Z in solsH) ** 2 / 4))
    for Z in solsH:
        Fp = mp.matrix(4, 4)
        Fp[0, 0], Fp[0, 1], Fp[0, 2] = 2*c*a2*Z[0]**2, 2*c*c*al2*Z[0]**2, -Z[3]
        Fp[1, 1], Fp[1, 2], Fp[1, 3] = 2*al2*Z[1]**2, -A*Z[3], -dA*et*Z[3]
        Fp[2, 2], Fp[2, 3] = -B*Z[3], -dB*et*Z[3]
        Fp[3, 3] = -(dA*Z[1] + dB*Z[2])
        D = {'k': 4, 'n': 4, 'F': F2, 'pc': list(pcH), 'h': list(hH)}
        kf = g1.kill_for(lambda Z: ca2*Z[0]**3 + a2*Z[1]**3 + Z[2]**3 + et*Z[3]**3, g1.gHCE)
        try:
            rec = cm.record(D, Z, Jh(Z), Fp, sl2, kf, [cm.ubCE(KH), cm.lbCE(bH)])
        except Exception as ex:
            info['ok'] = False
            info['msg'].append('H record exception %s' % ex)
            return info, out, {}
        out['H'].append((D, rec))
    KE = 0
    want = 14 if singular else 15
    n = sum(len(v) for v in out.values())
    if n != want:
        info['ok'] = False
        info['msg'].append('count %d != %d' % (n, want))
    for kind in ('R', 'H'):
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
    if not (sh ** 8 * ah ** 4 * KH <= bR):
        info['ok'] = False
        info['msg'].append('separation R/H fails')

    def st(v):
        return [mp.nstr(mp.re(v), 60), mp.nstr(mp.im(v), 60)]
    info['sols'] = {'R': [[st(v) for v in X] for X in solsR], 'H': [[st(v) for v in Z] for Z in solsH], 'E': []}
    bounds = {'bR': bR, 'KH': KH, 'bH': bH, 'KE': KE}
    info.update({'nR': len(out['R']), 'nH': len(out['H']), 'nE': 0}, **bounds)
    return info, out, bounds


def seps_exact(box, bnd):
    s0, s1, a0, a1, e0, e1 = box
    x1, x2, x3 = s1 ** 2 * a1, e1 * a1 * s1 ** 2, e1
    ok1 = bnd['KH'] * x1.numerator ** 4 <= x1.denominator ** 4 * bnd['bR']
    ok2 = bnd['KE'] * x2.numerator ** 4 <= x2.denominator ** 4 * bnd['bR']
    ok3 = bnd['KE'] * x3.numerator ** 4 <= x3.denominator ** 4 * bnd['bH']
    return (x1, x2, x3), (ok1, ok2, ok3)
