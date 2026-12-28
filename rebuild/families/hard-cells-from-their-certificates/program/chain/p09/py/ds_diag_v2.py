import json
import math
import re
import sys
import time

sys.path.insert(0, '@ROOT@/p09/py/vendor')
sys.set_int_max_str_digits(0)
import mixtm4_twin_v1 as T
import mixcore_twin_v4 as C
import mixcheckE_twin_v1 as E
import leanprog_v1 as LP
import restr_twin_v1 as R

ROWS = '@ROOT@/p09/py/vendor/RowsPKM1.lean'
PAIR = re.compile(r'\(\s*([0-2])\s*,\s*(true|false|True|False|1|0)\s*\)')


def read_named(path, pname, oname):
    txt = open(path).read()
    m = re.search(r'^def %s : List Ins := \[(.*?)\]\s*$' % re.escape(pname), txt, re.M | re.S)
    o = re.search(r'^def %s : List Nat := \[(.*?)\]\s*$' % re.escape(oname), txt, re.M | re.S)
    body = m.group(1)
    prog = []
    for item in re.finditer(r'\.(var|cstD|cst|add|sub|mul|neg|kmul|pow)((?:\s+(?:\(-?\d+\)|-?\d+))+)', body):
        prog.append(tuple([LP.CODE[item.group(1)]] + [int(v) for v in re.findall(r'-?\d+', item.group(2))]))
    assert len(prog) == body.count('.')
    return prog, [int(v) for v in o.group(1).replace('\n', ' ').split(',')]


def parse_path(s):
    s = s.strip()
    if s in ('[]', ''):
        return []
    pr = [(int(a), b in ('true', 'True', '1')) for a, b in PAIR.findall(s)]
    assert len(pr) == s.count('('), s
    return pr


def lg(K, n):
    n = abs(n)
    if n == 0:
        return float('-inf')
    return n.bit_length() - 1 + math.log2(n / (1 << (n.bit_length() - 1))) - K.S


def stats(K, x):
    c0 = R.c0(K, x)
    return lg(K, c0), lg(K, T.n1(K, x)), lg(K, x.e), (x.v == 0 and x.e > 0)


def ratio(K, x, want):
    c0 = R.c0(K, x)
    rest = T.n1(K, x) - abs(c0) + x.e
    if want == 'pos' and c0 <= 0:
        return 0.0
    if want == 'neg' and c0 >= 0:
        return 0.0
    if rest <= 0:
        return float('inf')
    return abs(c0) / rest


def repack(Ks, Kd, x, shift):
    if x.v == 0 and x.bd == 0:
        return T.PM(0, x.e << shift, 0)
    dg = T.digits(Ks, x)
    v, l1 = 0, 0
    for t in T.monos(Kd.L.D):
        c = dg.get(t, 0) << shift
        v += c << (Kd.L.w * T.pexp(Kd.L, t))
        l1 += abs(c)
    return T.PM(v, x.e << shift, l1)


def scl(O, x, k):
    return O.kmul(x, 1 << k, 0) if k >= 0 else O.mul(x, O.cstD(1, 0, -k))


def kill_grid(K, N, D, grid):
    O = C.rops(K)
    res = {}
    for a in grid:
        for b in grid:
            kt = O.mul(scl(O, N, a), (scl(O, D, b)[0], T.pneg(scl(O, D, b)[1])))
            ri = max(ratio(K, kt[1], 'pos'), ratio(K, kt[1], 'neg'))
            rr = ratio(K, kt[0], 'neg')
            res[(a, b)] = (ri, rr, R.TESTS['mixA'](K, kt))
    return res


def main():
    recf, leaff, outp = sys.argv[1], sys.argv[2], sys.argv[3]
    maxrec = int(sys.argv[4]) if len(sys.argv) > 4 else 10 ** 9
    prR, ouR = read_named(ROWS, 'progR', 'outR')
    kp, ko = read_named(ROWS, 'progK', 'outK')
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
    grid = [-64, -48, -32, -16, 0, 16, 32]
    K384 = T.mk_kit(5, 64, 384)
    K512 = T.mk_kit(5, 128, 512)
    fo = open(outp, 'w')
    fo.write('\t'.join(['record_id', 'path', 'checkE', 'N_re_c0', 'N_re_l1', 'N_re_e', 'N_im_c0', 'N_im_l1', 'N_im_e',
                        'D_re_c0', 'D_re_l1', 'D_re_e', 'D_im_c0', 'D_im_l1', 'D_im_e', 'Nfail', 'Dfail',
                        'best192', 'pass192', 'best384', 'pass384', 'best512', 'pass512', 'secs']) + '\n')
    nrec = 0
    for rid in sorted(byrec):
        if rid not in recs or nrec >= maxrec:
            continue
        nrec += 1
        r = recs[rid]
        t0 = time.time()
        o = r['orders']
        gR, gM, cdeg, ydeg = o['gR'], o['gM'], o['cdeg'], o['ydeg']
        pc, h = r['box']['pc'], r['box']['h']
        x0 = [tuple(v) for v in r['seed']['x0']]
        y0 = [[tuple(v) for v in row] for row in r['seed']['Y0']]
        rR, rI = r['radii']['rR'], r['radii']['rI']
        k, nu = len(pc), len(x0)
        W = r['kit']['W']
        Ks = [T.mk_kit(g, 64, W) for g in range(max(gR, gM, cdeg, ydeg) + 1)]
        X, Y = C.newton(Ks, k, nu, cdeg, ydeg, pc, h, x0, y0, prR, ouR)
        ok = C.checkCore(Ks[gR], Ks[gM], Ks[cdeg], Ks[ydeg], k, nu, prR, ouR, pc, h, rR, rI, X, Y, detail=True)[0]
        XR = E.xR(Ks[gR], Ks[cdeg], X)
        env0 = E.envMof(Ks[gR], Ks[gM], nu, pc, h, rR, rI, XR)
        KM = Ks[gM]
        print('REC', rid, 'gM', gM, 'W', W, 'checkE', ok, 'secs %.1f' % (time.time() - t0), flush=True)
        for f in byrec[rid]:
            t1 = time.time()
            path = parse_path(f[3])
            env = env0
            for (a, hi) in path:
                env = R.envRestr(KM, a, hi, env)
            O = C.rops(KM)
            V = C.tvalues(O, env, kp)
            N, D = C.tget(O, V, o0), C.tget(O, V, o1)
            sN = stats(KM, N[0]) + stats(KM, N[1])
            sD = stats(KM, D[0]) + stats(KM, D[1])
            g192 = kill_grid(KM, N, D, grid)
            out = []
            for Kw, sh in ((K384, 0), (K512, 64)):
                envw = [(repack(KM, Kw, z[0], sh), repack(KM, Kw, z[1], sh)) for z in env]
                Ow = C.rops(Kw)
                Vw = C.tvalues(Ow, envw, kp)
                Nw, Dw = C.tget(Ow, Vw, o0), C.tget(Ow, Vw, o1)
                gw = kill_grid(Kw, Nw, Dw, [-32, 0])
                out.append(gw)

            def best(g):
                kbest = max(g, key=lambda kk: max(g[kk][0], g[kk][1]))
                return '%d,%d:%.3g/%.3g' % (kbest[0], kbest[1], g[kbest][0], g[kbest][1]), str(any(v[2] for v in g.values()))
            b192 = best(g192)
            b384 = best(out[0])
            b512 = best(out[1])
            row = [rid, f[2], str(ok)] + ['%.1f' % v for v in (sN[0], sN[1], sN[2], sN[4], sN[5], sN[6])] + \
                  ['%.1f' % v for v in (sD[0], sD[1], sD[2], sD[4], sD[5], sD[6])] + \
                  [str(sN[3] or sN[7]), str(sD[3] or sD[7]), b192[0], b192[1], b384[0], b384[1], b512[0], b512[1],
                   '%.2f' % (time.time() - t1)]
            fo.write('\t'.join(row) + '\n')
            fo.flush()
    fo.close()
    print('DONE', nrec, flush=True)


if __name__ == '__main__':
    main()
