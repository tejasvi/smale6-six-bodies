#!/usr/bin/env python3
""
import collections
import json
import math
import re
import sys
import time

sys.path.insert(0, '/pair-lift-kit/src/s16/nopos')
sys.path.insert(0, '/pair-lift-kit/src/s38/py')
sys.path.insert(0, '/pair-lift-kit/src/s10/py')
import pilot_hull_v1 as P  # noqa: E402
import restr_twin_v1 as RT  # noqa: E402
import eblab_chkjc3_ref_v1 as J3  # noqa: E402

PIL = '/pair-lift-kit/src/s32/e0rw2/pilot'
MH = '/pair-lift-kit/src/s22/lean/MixHoTM/'
ROWS = {'factored_mix1': P.LP.read_prog(MH + 'RowsFM1.lean'), 'huge_mix1': P.LP.read_prog(MH + 'RowsHM1.lean')}
PLAINF = P.LP.read_prog(MH + 'PlainF.lean')
PLAINH = ([('v', 4), ('i', 0), ('v', 5), ('m', 2, 1), ('v', 6), ('v', 7), ('v', 8), ('m', 6, 1)], [1, 3, 4, 5, 7])
V1 = json.load(open('/pair-lift-kit/src/s10/py/ebtail_mix1_V1.json'))
PROG1, MREG1 = P.EB.compile_prog(V1['steps'])


def parse_path(s):
    if not s:
        return []
    out = []
    for tok in s.split(','):
        out.append((int(tok[0]), tok[1] == '+'))
    return out


def cres_path(K, path, c):
    for a, hi in path:
        c = RT.cres(K, a, hi, c)
    return c


class CertFH:
    def __init__(self, rec):
        self.chart = rec['chart']
        self.pc, self.h = rec['box']['pc'], rec['box']['h']
        x0 = [tuple(v) for v in rec['seed']['x0']]
        y0 = [[tuple(v) for v in r] for r in rec['seed']['Y0']]
        self.rR, self.rI = rec['radii']['rR'], rec['radii']['rI']
        o = rec['orders']
        gR, gM, cdeg, ydeg = o['gR'], o['gM'], o['cdeg'], o['ydeg']
        Ks = P.kits(int(rec['kit']['W']))
        self.KR, self.KM, self.KC = Ks[gR], Ks[gM], Ks[cdeg]
        self.O = P.C.rops(self.KM)
        rprog, rout = ROWS[self.chart]
        X, Y = P.C.newton(Ks, 3, 6, cdeg, ydeg, self.pc, self.h, x0, y0, rprog, rout)
        self.envK = P.E.envMof(self.KR, self.KM, 6, self.pc, self.h, self.rR, self.rI, P.E.xR(self.KR, self.KC, X))

    def box(self, path):
        c = [self.pc[t] / 2 ** 64 for t in range(3)]
        w = [abs(self.h[t]) / 2 ** 64 for t in range(3)]
        for a, hi in path:
            w[a] /= 2
            c[a] += w[a] if hi else -w[a]
        return [(c[t] - w[t], c[t] + w[t]) for t in range(3)]

    def front(self, path, lf, ks=2 ** 80):
        KM, O = self.KM, self.O
        envS = [cres_path(KM, path, c) for c in self.envK]
        if self.chart == 'factored_mix1':
            V = P.C.tvalues(O, envS, PLAINF[0])
            plain = [P.C.getD(envS, 3, P.T.czero)] + [P.C.tget(O, V, PLAINF[1][k]) for k in range(5)]
            fP = True
        else:
            V, fP = P.KI.kvalues(KM, envS, PLAINH[0])
            plain = [P.C.getD(envS, 3, P.T.czero)] + [P.C.tget(O, V, PLAINH[1][k]) for k in range(5)]
        lifted = [P.T.cneg(x) if (lf and j in (3, 4, 5)) else x for j, x in enumerate(plain)]
        return envS[:3] + lifted + [P.F.ccstD(KM, ks, 0, 80) for _ in range(3)], bool(fP)


def lam_hull(KM, tm):
    cr, ci, e, rr, ri = P.F.hull_data(KM, tm)
    S = KM.S
    return (cr / 2 ** e - rr / 2 ** S, cr / 2 ** e + rr / 2 ** S, ci / 2 ** e - ri / 2 ** S, ci / 2 ** e + ri / 2 ** S)


def jc_ungraded(KM, regs, sbox):
    lits = {k: P.lit_of(KM, regs, MREG1[k]) for k in P.LIT_SLOTS}
    tlo = max(1, math.floor(sbox[0] * P.SC))
    thi = math.ceil(sbox[1] * P.SC)
    res = {}
    for nm, iBN, iBD, iZ, iY, iN, iN0, iAh, neg in P.BR:
        L = dict(BN=lits[iBN], BD=lits[iBD], M5=lits[54], Ah=P.negLit(lits[iAh]) if neg else lits[iAh], Z=lits[iZ],
                 Y11=lits[iY], N10=lits[iN], N00=lits[iN0])
        try:
            ok, a0, segs, info = J3.cover3(L, tlo, thi)
        except Exception as ex:  # noqa: BLE001
            ok, info = False, dict(why='err %r' % ex)
        res[nm] = (bool(ok), info.get('nseg'), info.get('nq'), info.get('why'))
    rel = {k: round(P.lrad(lits[s]) / abs(P.lval(lits[s])), 4) if abs(P.lval(lits[s])) else None
           for k, s in (('detM', 136), ('M5', 54), ('Z0', 307), ('BN0', 280), ('BD0', 306))}
    mag = {k: float('%.3g' % abs(P.lval(lits[s]))) for k, s in (('Z0', 307), ('Y0', 308), ('N0', 309), ('N00', 310), ('BN0', 280),
                                                               ('BD0', 306), ('M5', 54), ('detM', 136))}
    return res, rel, mag


def pick(nper):
    rows = [l.rstrip('\n').split('\t') for l in open(PIL + '/PILOT_SAMPLE_v1.tsv')]
    trees = {}
    for lane in (0, 1):
        for l in open(PIL + '/trees_p1/lane_%d.jsonl' % lane):
            d = json.loads(l)
            trees[(d['cert'], d['lift'])] = d
    byc = collections.defaultdict(list)
    seen_tag = set()
    for r in rows:
        cls = r[0]
        if cls not in ('muA-E', 'muA-H', 'muB-E', 'muB-H'):
            continue
        m = re.match(r'mix1_core_(E0S_\d+_\d+_\d+_d\d+)(b\d+)_(\d+)\.json', r[4])
        cid = 'mix1_core_' + m.group(1) + m.group(2) + '_' + m.group(3)
        t = trees.get((cid, r[3]))
        if t is None or not t.get('crossing') or r[1] in seen_tag or len(byc[cls]) >= nper:
            continue
        seen_tag.add(r[1])
        byc[cls].append((cls, r, cid, PIL + '/recs/' + m.group(1) + '_' + m.group(2) + '.certs.jsonl', t))
    out = []
    for cls in ('muA-E', 'muA-H', 'muB-E', 'muB-H'):
        out += byc[cls]
    return out


def main():
    outp, nper = sys.argv[1], int(sys.argv[2])
    maxleaves = int(sys.argv[3]) if len(sys.argv) > 3 else 3
    shard, nshard = (int(sys.argv[4]), int(sys.argv[5])) if len(sys.argv) > 5 else (0, 1)
    picks = pick(nper)
    with open(outp, 'w') as fo:
        for n, (cls, r, cid, recf, t) in enumerate(picks):
            if n % nshard != shard:
                continue
            rec = None
            for l in open(recf):
                d = json.loads(l)
                if d.get('id') == cid:
                    rec = d
                    break
            t0 = time.time()
            ct = CertFH(rec)
            lf = r[3] == 'B'
            leaves = [x['path'] for x in t.get('open_leaves', []) if x.get('why') != 'crossing' or x['path']]
            leaves = [p for p in leaves if p][:maxleaves] or ['']
            for lp in leaves:
                path = parse_path(lp)
                t1 = time.time()
                env, fP = ct.front(path, lf)
                regs1, f1 = P.KI.kvalues(ct.KM, env, P.S1)
                env2 = [P.C.tget(ct.O, regs1, rr) for rr in P.S1OUTS[:24]]
                lh = lam_hull(ct.KM, env2[13])
                ld = lh[1] <= 0 or lh[2] > 0 or lh[3] < 0
                line = dict(cls=cls, cert=cid, tag=r[1], chart=ct.chart, lift=r[3], parent_kill=t.get('parent_kill'),
                            leaf=lp, box=[[round(x, 6) for x in b] for b in ct.box(path)], flagP=fP, flag1=bool(f1),
                            lam=[float('%.4g' % x) for x in lh], lamDead=ld)
                if f1 and not ld:
                    regs2, f2 = P.KI.kvalues(ct.KM, env2, PROG1)
                    line['flag2'] = bool(f2)
                    if f2:
                        res, rel, mag = jc_ungraded(ct.KM, regs2, ct.box(path)[2])
                        line['jc_pass'] = sum(v[0] for v in res.values())
                        line['jc_fail'] = {k: v for k, v in res.items() if not v[0]}
                        line['rel'] = rel
                        line['mag'] = mag
                line['sec'] = round(time.time() - t1, 1)
                fo.write(json.dumps(line) + '\n')
                fo.flush()
                print(cls, cid, r[3], lp, 'LD' if ld else ('jc %s/12' % line.get('jc_pass')), 'f1', f1, 'f2', line.get('flag2'),
                      line['sec'], flush=True)
            print('cert done', cid, round(time.time() - t0, 1), flush=True)


if __name__ == '__main__':
    main()
