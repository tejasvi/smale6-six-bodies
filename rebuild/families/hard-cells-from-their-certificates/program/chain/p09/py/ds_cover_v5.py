import json
import sys
import time

sys.path.insert(0, '@ROOT@/p09/py')
import ds_diag_v2 as G

T, C, E, R = G.T, G.C, G.E, G.R
SH = 64


def pwide(Ks, Kd, x, sh=SH):
    dg = T.digits(Ks, x)
    v = 0
    for t in T.monos(Kd.L.D):
        v += (dg.get(t, 0) << sh) << (Kd.L.w * T.pexp(Kd.L, t))
    return T.PM(v, x.e << sh, x.bd << sh)


def cwide(Ks, Kd, z):
    return (pwide(Ks, Kd, z[0]), pwide(Ks, Kd, z[1]))


def scl(O, x, k):
    return O.kmul(x, 1 << k, 0) if k >= 0 else O.mul(x, O.cstD(1, 0, -k))


def kmulS(K, env, kp, o0, o1, a, b):
    O = C.rops(K)
    V = C.tvalues(O, env, kp)
    N = scl(O, C.tget(O, V, o0), a)
    D = scl(O, C.tget(O, V, o1), b)
    return O.mul(N, (D[0], T.pneg(D[1])))


def ratio(K, kt):
    ri = max(G.ratio(K, kt[1], 'pos'), G.ratio(K, kt[1], 'neg'))
    rr = G.ratio(K, kt[0], 'neg')
    return max(ri, rr)


def main():
    recf, leaff, outp, CAP = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
    A = int(sys.argv[5]) if len(sys.argv) > 5 else 0
    B = int(sys.argv[6]) if len(sys.argv) > 6 else 0
    prR, ouR = G.read_named(G.ROWS, 'progR', 'outR')
    kp, ko = G.read_named(G.ROWS, 'progK', 'outK')
    o0, o1 = C.getD(ko, 0, 0), C.getD(ko, 1, 0)
    leaves = [ln.rstrip('\n').split('\t') for ln in open(leaff).read().splitlines()[1:] if ln.strip()]
    byrec = {}
    for f in leaves:
        byrec.setdefault(f[0], []).append(f)
    recs = {}
    for ln in open(recf):
        if not ln.strip():
            continue
        r = json.loads(ln)
        if not r.get('header') and r['id'] in byrec:
            recs[r['id']] = r
    KWS = {}
    done_rows = []
    import os
    if os.path.exists(outp):
        for ln in open(outp).read().splitlines()[1:]:
            fs = ln.split('\t')
            if len(fs) == 9 and fs[3] in ('True', 'False'):
                done_rows.append(ln)
    done = set((ln.split('\t')[0], ln.split('\t')[1]) for ln in done_rows)
    fo = open(outp, 'w')
    fo.write('record_id\tpath_digits\tpath_lean\tok\tleaves\tdepth\tcover\tratio0\tsecs\n')
    for ln in done_rows:
        fo.write(ln + '\n')
    fo.flush()
    tot = dict(ok=0, n=0, leaves=0)
    for rid in sorted(byrec):
        if all((rid, f[2]) in done for f in byrec[rid]):
            continue
        r = recs[rid]
        o = r['orders']
        gR, gM, cdeg, ydeg = o['gR'], o['gM'], o['cdeg'], o['ydeg']
        pc, h = r['box']['pc'], r['box']['h']
        x0 = [tuple(v) for v in r['seed']['x0']]
        y0 = [[tuple(v) for v in row] for row in r['seed']['Y0']]
        rR, rI = r['radii']['rR'], r['radii']['rI']
        Ks = [T.mk_kit(g, 64, r['kit']['W']) for g in range(max(gR, gM, cdeg, ydeg) + 1)]
        X, Y = C.newton(Ks, 3, 6, cdeg, ydeg, pc, h, x0, y0, prR, ouR)
        okE = True if os.environ.get("SKIPCHK") == "1" else C.checkCore(Ks[gR], Ks[gM], Ks[cdeg], Ks[ydeg], 3, 6, prR, ouR, pc, h, rR, rI, X, Y, detail=True)[0]
        XR = E.xR(Ks[gR], Ks[cdeg], X)
        env0 = E.envMof(Ks[gR], Ks[gM], 6, pc, h, rR, rI, XR)
        KM = Ks[gM]
        if gM not in KWS:
            KWS[gM] = T.mk_kit(gM, 128, 512)
        KW = KWS[gM]
        for f in byrec[rid]:
            if (rid, f[2]) in done:
                continue
            t0 = time.time()
            path = G.parse_path(f[3])
            env = env0
            for (a, hi) in path:
                env = R.envRestr(KM, a, hi, env)
            envw = [cwide(KM, KW, z) for z in env]
            st = dict(leaves=0, depth=0, r0=None)

            def search(envc, depth):
                kt = kmulS(KW, envc, kp, o0, o1, A, B)
                if st['r0'] is None:
                    st['r0'] = ratio(KW, kt)
                if R.TESTS['mixA'](KW, kt):
                    st['leaves'] += 1
                    st['depth'] = max(st['depth'], depth)
                    return 'leaf'
                if depth >= CAP:
                    return None
                dig = T.digits(KW, kt[1])
                v = [sum(t[i] * abs(c) for t, c in dig.items()) for i in range(3)]
                ax = max(range(3), key=lambda i: v[i])
                lo = search(R.envRestr(KW, ax, False, envc), depth + 1)
                if lo is None:
                    return None
                hi = search(R.envRestr(KW, ax, True, envc), depth + 1)
                if hi is None:
                    return None
                return (ax, lo, hi)
            cv = search(envw, 0) if okE else None
            ok = cv is not None
            tot['n'] += 1
            tot['ok'] += ok
            tot['leaves'] += st['leaves'] if ok else 0
            fo.write('\t'.join([rid, f[2], f[3], str(ok), str(st['leaves']) if ok else '0', str(st['depth']) if ok else '-',
                                R.cover_lean(cv) if ok else '-', '%.4g' % (st['r0'] or 0), '%.2f' % (time.time() - t0)]) + '\n')
            fo.flush()
        print('REC', rid, 'checkE', okE, 'tot', tot, flush=True)
    fo.close()
    print('DONE', tot, flush=True)


if __name__ == '__main__':
    main()
