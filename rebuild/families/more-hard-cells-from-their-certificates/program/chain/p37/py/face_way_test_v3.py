import json, os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import slope_tree_twin_v3 as ST
D1, P, T, C, E = ST.D1, ST.P, ST.T, ST.C, ST.E
RA = ST.RA
ROWS = ST.ROWS
MH = ST.MH
PROGS = {"factored_mix1": (D1.ROWS["factored_mix1"], P.LP.read_prog(MH + "KillFM1.lean")),
         "huge_mix1": (D1.ROWS["huge_mix1"], P.LP.read_prog(MH + "KillHM1.lean"))}


def face_check(ct, X, Y, KY):
    ROWS = PROGS[ct.chart][0]
    KR, KM, KC = ct.KR, ct.KM, ct.KC
    pc, h, rR, rI = ct.pc, ct.h, ct.rR, ct.rI
    pcF, hF = [pc[0], pc[1], pc[2] + h[2]], [h[0], h[1], 0]
    XF = [RA.cresAff(KC, 2, 1, 0, 0, x) for x in X]
    YF = [[RA.cresAff(KY, 2, 1, 0, 0, y) for y in row] for row in Y]
    rR0, rI0 = [max(1, x // 1000) for x in rR], [max(1, x // 1000) for x in rI]
    S2 = 2 ** KR.S
    okF = False
    for it in range(40):
        ok, worst, A, BM, _ = E.checkE(KR, KM, KC, KY, 3, 6, ROWS[0], ROWS[1], pcF, hF, rR0, rI0, XF, YF, detail=True)
        if ok:
            okF = True
            break
        rad = rR0 + rI0
        new = [max(2 * ((A[a] * S2 + sum(BM[a][b] * rad[b] for b in range(12))) // S2 + 1), 1) for a in range(12)]
        rR0, rI0 = new[:6], new[6:]
        if any(new[a] > (rR + rI)[a] for a in range(12)):
            break
    if not okF:
        return False, None, None, 0, 0
    xRF = E.xR(KR, KC, XF)
    cX = [RA.cresAff(KR, 2, 1, 0, 0, x) for x in E.xR(KR, KC, X)]
    m = lambda x: T.mag1(KR, x)
    good, w1, w2 = True, 0.0, 0.0
    for j in range(6):
        D = T.csub(KR, xRF[j], cX[j])
        i1, i2 = rR0[j] + m(D[0]), rI0[j] + m(D[1])
        lhs = (m(xRF[0][0]) + rR0[0] + m(cX[0][0])) if j == 0 else (m(xRF[j][1]) + rI0[j] + m(cX[j][1]))
        rhs = rR[0] if j == 0 else rI[j]
        good = good and i1 <= rR[j] and i2 <= rI[j] and lhs <= rhs
        w1 = max(w1, i1 / rR[j], i2 / rI[j])
        w2 = max(w2, lhs / rhs)
    return good, rR0, rI0, w1, w2


def run_one(rec, maxd, min2):
    t0 = time.time()
    ct = D1.CertFH(rec)
    K = ct.KM
    O = C.rops(K)
    o = rec['orders']
    Ks = P.kits(int(rec['kit']['W']))
    KY = Ks[o['ydeg']]
    top = ct.pc[2] + ct.h[2] == 2 ** K.S
    if not top:
        return dict(top=False)
    x0 = [tuple(v) for v in rec['seed']['x0']]
    y0 = [[tuple(v) for v in r] for r in rec['seed']['Y0']]
    ROWS = PROGS[ct.chart][0]
    ST.ROWS, ST.KILL = PROGS[ct.chart]
    X, Y = C.newton(Ks, 3, 6, o['cdeg'], o['ydeg'], ct.pc, ct.h, x0, y0, ROWS[0], ROWS[1])
    env = ct.envK
    envF = RA.envRestrAff(K, 2, 1, 0, 0, env)
    stats = dict(t1=0, sl=0, split=0, fail=0)
    log = open(os.devnull, 'w')
    tree = ST.search(K, O, KY, Y, env, envF, [], maxd, [min2], stats, log)
    t1 = time.time()
    fok, rR0, rI0, w1, w2 = face_check(ct, X, Y, KY)
    t2 = time.time()
    return dict(top=True, tree_ok=tree is not None, stats=stats, tree_s=round(t1 - t0, 1), face_ok=fok, face_s=round(t2 - t1, 1),
                w1=round(w1, 3), w2=round(w2, 3), tree=tree, rR0=rR0, rI0=rI0)


if __name__ == '__main__':
    recf, outf = sys.argv[1:3]
    maxsec = float(sys.argv[3]) if len(sys.argv) > 3 else 540
    maxd = int(sys.argv[4]) if len(sys.argv) > 4 else 12
    min2 = int(sys.argv[5]) if len(sys.argv) > 5 else 3
    done = set()
    if os.path.exists(outf):
        done = {l.split('\t')[0] for l in open(outf) if l.strip()}
    T0 = time.time()
    out = open(outf, 'a')
    jout = open(outf + '.json', 'a')
    for line in open(recf):
        rec = json.loads(line)
        cid = rec.get('id')
        if cid in done or rec.get("chart") not in PROGS:
            continue
        if time.time() - T0 > maxsec:
            break
        try:
            r = run_one(rec, maxd, min2)
        except Exception as ex:
            r = dict(top='err', err=str(ex)[:80])
        st = r.get('stats', {})
        out.write('\t'.join(str(x) for x in [cid, rec.get('chart'), r.get('top'), r.get('tree_ok'), st.get('t1'), st.get('sl'), st.get('split'),
                                               r.get('tree_s'), r.get('face_ok'), r.get('face_s'), r.get('w1'), r.get('w2'), r.get('err', '')]) + '\n')
        out.flush()
        if r.get('tree_ok') and r.get('face_ok'):
            jout.write(json.dumps(dict(id=cid, tree=r['tree'], rR0=r['rR0'], rI0=r['rI0'])) + '\n')
            jout.flush()
    print('elapsed %.1f s' % (time.time() - T0))
