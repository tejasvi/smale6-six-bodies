import json, os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import face_way_test_v3 as FW
ST, D1, P, T, C, E, RA = FW.ST, FW.D1, FW.P, FW.T, FW.C, FW.E, FW.RA
RATIO_SKIP = 100.0


def sym(j, x):
    return (T.pzero, x[1]) if j == 0 else (x[0], T.pzero)


def face_sym(ct, X, Y, KY, ROWS):
    KR, KM, KC = ct.KR, ct.KM, ct.KC
    pc, h, rR, rI = ct.pc, ct.h, ct.rR, ct.rI
    pcF, hF = [pc[0], pc[1], pc[2] + h[2]], [h[0], h[1], 0]
    XFs = [sym(j, RA.cresAff(KC, 2, 1, 0, 0, x)) for j, x in enumerate(X)]
    YF = [[RA.cresAff(KY, 2, 1, 0, 0, y) for y in row] for row in Y]
    aS = E.xR(KR, KC, XFs)
    exact = all((aS[j][0] if j == 0 else aS[j][1]) == T.pzero for j in range(6))
    cX = [RA.cresAff(KR, 2, 1, 0, 0, x) for x in E.xR(KR, KC, X)]
    m = lambda x: T.mag1(KR, x)
    D = [T.csub(KR, cX[j], aS[j]) for j in range(6)]
    rRp = [rR[j] + m(D[j][0]) + 1 for j in range(6)]
    rIp = [rI[j] + m(D[j][1]) + 1 for j in range(6)]
    ratio = max(max(m(D[j][0]) / max(rR[j], 1), m(D[j][1]) / max(rI[j], 1)) for j in range(6))
    if ratio > RATIO_SKIP:
        return False, rRp, rIp, ratio
    ok = E.checkE(KR, KM, KC, KY, 3, 6, ROWS[0], ROWS[1], pcF, hF, rRp, rIp, XFs, YF)
    return bool(ok and exact), rRp, rIp, ratio


class Cert:

    def __init__(self, rec):
        self.chart = rec['chart']
        self.pc, self.h = rec['box']['pc'], rec['box']['h']
        self.rR, self.rI = rec['radii']['rR'], rec['radii']['rI']
        o = rec['orders']
        self.Ks = P.kits(int(rec['kit']['W']))
        self.KR, self.KM, self.KC = self.Ks[o['gR']], self.Ks[o['gM']], self.Ks[o['cdeg']]
        rprog, rout = D1.ROWS[self.chart]
        x0 = [tuple(v) for v in rec['seed']['x0']]
        y0 = [[tuple(v) for v in r] for r in rec['seed']['Y0']]
        self.X, self.Y = C.newton(self.Ks, 3, 6, o['cdeg'], o['ydeg'], self.pc, self.h, x0, y0, rprog, rout)
        self.envK = E.envMof(self.KR, self.KM, 6, self.pc, self.h, self.rR, self.rI, E.xR(self.KR, self.KC, self.X))


def run_one(rec, maxd, min2):
    t0 = time.time()
    ct = Cert(rec)
    K = ct.KM
    O = C.rops(K)
    o = rec['orders']
    Ks = ct.Ks
    KY = Ks[o['ydeg']]
    ROWS = FW.PROGS[ct.chart][0]
    ST.ROWS, ST.KILL = FW.PROGS[ct.chart]
    if ct.pc[2] + ct.h[2] != 2 ** K.S:
        return dict(top=False, tree_ok=False, face_ok=False, secs=round(time.time() - t0, 1))
    X, Y = ct.X, ct.Y
    t0f = time.time()
    fok, rRp, rIp, ratio = face_sym(ct, X, Y, KY, ROWS)
    t1f = time.time()
    ar = float('%.4g' % ratio)
    if not fok:
        return dict(top=True, tree_ok=None, face_ok=False, asym_ratio=ar, tree=None, stats=None, tree_s=0.0, face_s=round(t1f - t0f, 1),
                    secs=round(t1f - t0, 1))
    env = ct.envK
    envF = RA.envRestrAff(K, 2, 1, 0, 0, env)
    stats = dict(t1=0, sl=0, split=0, fail=0)
    tree = ST.search(K, O, KY, Y, env, envF, [], maxd, [min2], stats, open(os.devnull, 'w'))
    t1 = time.time()
    return dict(top=True, tree_ok=tree is not None, face_ok=fok, asym_ratio=ar, tree=tree, rRp=rRp, rIp=rIp, stats=stats,
                tree_s=round(t1 - t1f, 1), face_s=round(t1f - t0f, 1), secs=round(t1 - t0, 1))


if __name__ == '__main__':
    recf, outf = sys.argv[1:3]
    sh = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    nsh = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    maxd = int(sys.argv[5]) if len(sys.argv) > 5 else 12
    min2 = int(sys.argv[6]) if len(sys.argv) > 6 else 3
    done = set()
    if os.path.exists(outf):
        for l in open(outf):
            try:
                done.add(json.loads(l)['id'])
            except Exception:
                pass
    out = open(outf, 'a')
    for n, line in enumerate(open(recf)):
        if n % nsh != sh:
            continue
        rec = json.loads(line)
        cid = rec.get('id')
        if cid in done or rec.get('chart') not in FW.PROGS:
            continue
        try:
            r = run_one(rec, maxd, min2)
        except Exception as ex:
            r = dict(tree_ok=False, face_ok=False, err=str(ex)[:120])
        r['id'] = cid
        r['chart'] = rec.get('chart')
        out.write(json.dumps(r) + '\n')
        out.flush()
    print('SHARD_DONE', sh, nsh, flush=True)
