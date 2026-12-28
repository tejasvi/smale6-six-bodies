import json
import os
import sys
import time
_a = list(sys.argv)
if __name__ == '__main__':
    os.environ.setdefault('PP_MD3', '4'); os.environ.setdefault('PP_NODES', '10'); os.environ['DS_CD'] = _a[6]
G0 = '@ROOT@/'
sys.argv = [sys.argv[0], 'x', 'x', 'x', '0', '0', '0', '0']
sys.path.insert(0, G0 + 'p37/py')
import face_way_prod_v4 as FP
sys.argv = _a
ST, RA, C = FP.ST, FP.RA, FP.C
T, E, F = ST.T, ST.E, ST.F


def leaf2(K, O, Y, Ev, E1, n, parts=None):
    Cm, tv, kN, kD = parts or ST.leaf_parts(K, O, Y, Ev, E1)
    cC = list(tv)
    for _ in range(n):
        cC = [O.add(tv[a], ST.sum6(O, lambda b: O.mul(Cm[a][b], cC[b]))) for a in range(6)]
    S2 = 2 ** K.S
    tau = [O.add(O.sub(tv[a], cC[a]), ST.sum6(O, lambda b: O.mul(Cm[a][b], cC[b]))) for a in range(6)]
    m = [ST.magN(K, tau[a]) for a in range(6)]
    M = [[ST.magN(K, Cm[a][b]) for b in range(6)] for a in range(6)]
    info = dict(cnorm=max(sum(M[a]) for a in range(6)) / S2)
    r = [m[a] // S2 + 1 for a in range(6)]
    for it in range(400):
        nr = [(m[a] * S2 + sum(M[a][b] * r[b] for b in range(6))) // S2 + 1 for a in range(6)]
        if all(m[a] * S2 + sum(M[a][b] * r[b] for b in range(6)) < r[a] * S2 for a in range(6)):
            break
        r = [max(nr[a], r[a]) for a in range(6)]
        if max(r) > S2 * 10 ** 6:
            info['why'] = 'diverge'
            return False, None, info
    else:
        info['why'] = 'iter'
        return False, None, info
    r = [x + x // 64 + 1 for x in r]
    kraw = all(r[a] > 0 and m[a] * S2 + sum(M[a][b] * r[b] for b in range(6)) < r[a] * S2 for a in range(6))
    Wb = [T.caddErr(cC[b], r[b], r[b]) for b in range(6)]

    def slopeSum(g):
        return O.add(ST.oT(ST.gd(g, 0, None)), ST.sum6(O, lambda b: O.mul(ST.oT(ST.gd(g, b + 1, None)), Wb[b])))

    SN, SD = slopeSum(kN[2]), slopeSum(kD[2])
    B = O.add(O.add(O.mul(SN, E.cnj(kD[1])), O.mul(kN[1], E.cnj(SD))),
              O.mul(O.sub(ST.gd(Ev, 2, T.czero), O.cst(1, 0)), O.mul(SN, E.cnj(SD))))
    sg = E.posT(K, B[1]) or E.negT(K, B[1])
    bh = F.hull_data(K, B)
    info.update(kraw=kraw, sign=sg, r=['%.1e' % (x / S2) for x in r], imB=(bh[1] / 2 ** bh[2], bh[4] / S2), rerr=B[1].e / S2)
    return bool(kraw and sg), r, info


if __name__ == '__main__':
    sys.path.insert(0, G0 + 'p09/py')
    sys.argv = [sys.argv[0], 'x', 'x', 'x', '0', '0', '0', '0']
    import ds_fac_sup_v6 as FS
    sys.argv = _a
    LST = [ln.rstrip('\n').split('\t') for ln in open(_a[2])]
    REC = {json.loads(ln)['id']: json.loads(ln) for ln in open(_a[1])}
    S0 = json.load(open(_a[3]))
    KMD, CD, NM = int(_a[5]), int(_a[6]), int(_a[7])
    for row in [int(x) for x in _a[4].split(',')]:
        q = LST[row]
        P = FS.F.Parent(REC[q[3]])
        for p in S0[str(row)]:
            path = tuple((int(a), int(bool(b))) for a, b in p)
            t0 = time.time()
            r, w, ch = FS.try_fac(P, path, CD)
            if r is None:
                print(row, path, 'no record', w, flush=True); continue
            r['orders'] = dict(cdeg=CD, ydeg=4, gR=12, gM=KMD); r['chart'] = 'factored_mix1'
            ct = FP.Cert(r)
            K, O = ct.KM, C.rops(ct.KM)
            ST.ROWS, ST.KILL = FP.FW.PROGS['factored_mix1']
            fok = FP.face_sym(ct, ct.X, ct.Y, ct.Ks[4], ST.ROWS)
            env = ct.envK
            envF = RA.envRestrAff(K, 2, 1, 0, 0, env)
            Y = ST.ysl(K, ct.Ks[4], ct.Y, [])
            t1 = time.time()
            parts = ST.leaf_parts(K, O, Y, env, envF)
            t2 = time.time()
            print('row %d %s face %s asym %.2f widths %s record %.1f s parts %.2f s' % (row, ','.join('%d%s' % (a, '-+'[b]) for a, b in path), fok[0], fok[3], ['%.1e' % c for c in ch], t1 - t0, t2 - t1), flush=True)
            for n in range(NM + 1):
                t3 = time.time()
                ok, rr, info = leaf2(K, O, Y, env, envF, n, parts)
                print('   n %d ok %s imB %s err %s r %s contraction %.2e %s %.2f s' % (n, ok, info.get('imB'), info.get('rerr'), info.get('r'), info['cnorm'], info.get('why', ''), time.time() - t3), flush=True)
