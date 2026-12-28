#!/usr/bin/env python3
"""fold_cover_v5: fold_cover_v4 with an ALTERNATING tie-break when no half passes in either direction
(depth even: Lam, odd: p); v4 always split Lam there and stalled at the lower edge (fcovA / fcovC: thousands of open pieces).
Original v4 header follows.
2 p-halves, 4 evaluations, same python cost as a 4-way split); the direction with more passing children is kept (tie: Lam), its
failing children are split again; MAXD counts single splits.  Original v3 header follows.

Pieces: p in [pn, pn + 1] / 2^kp, Lam in [ln, ln + 1] / 2^kl (Lam = p q + q - p, so q = (p + Lam) / (1 + p), increasing in p and Lam);
domain p in [P0NUM, P1NUM] / 2^K, Lam in [LLONUM / 2^K, ceil_K(Lam_fold(phi^2) + WUP)] per p-cell (straight lower edge Lam = LLO,
matching the other tau chart boundary in Lam).  Certificate box of a piece = the an earlier package pq-box format of
FarS0W1H1.Fold.classCensusAll_fold2_pq_box on the q-HULL [qlo, qhi] = [floor_QB((plo + Llo) / (1 + plo)), ceil_QB((phi + Lhi) / (1 + phi))]
(QB = 20 bits), thi = ceil_30(min(1/8, (1/362) / qlo^2)), e hull [0, qhi^2 thi]: the piece lies inside the theorem's (p, q, t) box for
every t with q^2 t <= 1/362 (t <= 1/(362 qlo^2) <= thi).  Exact pc / h; exact integer checks K2 NE^4 <= DE^4 b2, Kc NE^2 <= DE^2 bc,
NE <= DE (qhi^2 thi = NE / DE).  Each piece: fold_cert_v3.build_fold for all 5 classes (stop at the first failing class); failing pieces
split into 4 (p, Lam) quarters up to MAXD levels.  Lam_fold(c) from FOLD_S0_DATA_v1 (copy, linear in c).
Leaves -> OUT (TSV: status depth kp pn kl ln qlo_num qhi_num thi_num failcls cpu_s; qlo / qhi at 2^20, thi at 2^30).
usage: fold_cover_v5.py P0NUM P1NUM K KL LLONUM WUP MAXD NPROC OUT [CLASSES]   (p at 2^-K, Lam at 2^-KL; LLONUM at 2^-KL)
"""
import sys, time, importlib.util
from fractions import Fraction as Fr
import multiprocessing as mpc
import mpmath as mp

HERE = __import__('os').path.normpath(__import__('os').path.dirname(__import__('os').path.abspath(__file__)) + '/..')
import os
from fractions import Fraction as _Fr
# fold_cover_v6 = v5 with an optional light-mass cap: pieces certified for e = q^2 t <= ECAP (env FOLD_ECAP, a fraction
# such as 1/1448; default 1/362 = v5).  Diagnostic for the strip c in [0.098, 0.441] where the full range e <= 1/362 fails.
ECAP = _Fr(os.environ.get('FOLD_ECAP', '1/362'))
# fold_cover_v7: optional light-mass BAND (env FOLD_EBAND = "lo,hi", dyadic fractions): the box e-coordinate is
# [lo, hi] directly (pc[2] = (lo + hi)/2, h[2] = (hi - lo)/2 at scale SC) instead of [0, qhi^2 thi]; FOLD_ECAP is then ignored.
EBAND = tuple(_Fr(x) for x in os.environ['FOLD_EBAND'].split(',')) if os.environ.get('FOLD_EBAND') else None
QB = 20


def load(name, file):
    spec = importlib.util.spec_from_file_location(name, HERE + '/py/' + file)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


fc = load('fc', 'fold_cert_v3.py')
SC = fc.SC
mp.mp.dps = 60
ALLCL = ['11', '1w', 'w1', 'ww', 'ww2']


def fold_table():
    rows = []
    with open(HERE + '/notes/FOLD_S0_DATA_v1_copy.txt') as f:
        for line in f:
            if line.startswith('#') or line.startswith('c\t'):
                continue
            w = line.split('\t')
            if len(w) >= 7:
                rows.append((float(w[0]), float(w[6])))
    rows.sort()
    return rows


TAB = fold_table()


def lam_fold(c):
    for (c0, l0), (c1, l1) in zip(TAB, TAB[1:]):
        if c0 <= c <= c1:
            return l0 + (l1 - l0) * (c - c0) / (c1 - c0)
    raise ValueError('c outside table %s' % c)


def floor_b(x, b):
    return (x.numerator * 2 ** b) // x.denominator


def ceil_b(x, b):
    return -((-x.numerator * 2 ** b) // x.denominator)


def piece_data(kp, pn, kl, ln):
    plo, phi = Fr(pn, 2 ** kp), Fr(pn + 1, 2 ** kp)
    llo, lhi = Fr(ln, 2 ** kl), Fr(ln + 1, 2 ** kl)
    qln = floor_b((plo + llo) / (1 + plo), QB)
    qhn = ceil_b((phi + lhi) / (1 + phi), QB)
    qlo, qhi = Fr(qln, 2 ** QB), Fr(qhn, 2 ** QB)
    tmax = min(Fr(1, 8), ECAP / (qlo * qlo))
    thn = ceil_b(tmax, 30)
    thi = Fr(thn, 2 ** 30)
    c0, hc = (plo ** 2 + phi ** 2) / 2 * SC, (phi ** 2 - plo ** 2) / 2 * SC
    d0, hd = (qlo ** 2 + qhi ** 2) / 2 * SC, (qhi ** 2 - qlo ** 2) / 2 * SC
    if EBAND is None:
        e0 = he = qhi ** 2 * thi / 2 * SC
    else:
        e0, he = (EBAND[0] + EBAND[1]) / 2 * SC, (EBAND[1] - EBAND[0]) / 2 * SC
    for v in (c0, hc, d0, hd, e0, he):
        assert v.denominator == 1, 'non-integer box data (too many bits)'
    pc = [int(c0), int(d0), int(e0), fc.S3C]
    h = [int(hc), int(hd), int(he), fc.S3H]
    NE, DE = (qhn ** 2 * thn, 2 ** (2 * QB + 30)) if EBAND is None else (EBAND[1].numerator * (2 ** 40 // EBAND[1].denominator), 2 ** 40)
    return pc, h, qln, qhn, thn, NE, DE


def certify(args):
    kp, pn, kl, ln, classes = args
    t0 = time.process_time()
    pc, h, qln, qhn, thn, NE, DE = piece_data(kp, pn, kl, ln)
    ehi = (mp.mpf(pc[2]) + h[2]) / SC
    fails = []
    for cn in classes:
        try:
            info, data = fc.build_fold(cn, pc, h, ehi)
            ok = info['ok'] and data is not None
            if ok:
                DsA, DsB, DsCl, b2, K2, Kc, bc = data
                ok = (K2 * NE ** 4 <= DE ** 4 * b2) and (Kc * NE ** 2 <= DE ** 2 * bc) and NE <= DE and b2 >= 0 and bc >= 0
        except Exception:
            ok = False
        if not ok:
            fails.append(cn)
            break
    return (kp, pn, kl, ln, qln, qhn, thn, fails, time.process_time() - t0)


def main():
    P0N, P1N, K, KL = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    LLN = int(sys.argv[5]); WUP = float(sys.argv[6]); MAXD = int(sys.argv[7]); NP = int(sys.argv[8]); OUT = sys.argv[9]
    classes = sys.argv[10].split(',') if len(sys.argv) > 10 else ALLCL
    work = []
    for pn in range(P0N, P1N):
        phi = (pn + 1) / 2 ** K
        lhn = int(os.environ['FOLD_LHINUM']) if os.environ.get('FOLD_LHINUM') else int(mp.ceil((lam_fold(phi * phi) + WUP) * 2 ** KL))   # v7: fixed top (env, units 2^-KL)
        for ln in range(LLN, lhn):
            work.append((K, pn, KL, ln, classes))
    print('INIT p-cells %d pieces %d (K %d KL %d, Lam from %d / 2^KL, WUP %g, MAXD %d, NPROC %d)' % (P1N - P0N, len(work), K, KL, LLN, WUP, MAXD,
          NP), flush=True)
    leaves, cpu, t0 = [], 0.0, time.time()
    with mpc.get_context('fork').Pool(NP) as pool:
        res = pool.map(certify, work, chunksize=1)
        failing = []
        for r in res:
            cpu += r[8]
            if not r[7]:
                leaves.append((0,) + r[:7] + (r[8],))
            else:
                failing.append(r)
        print('level 0 done: leaves %d failing %d cpu %.0f s wall %.0f s' % (len(leaves), len(failing), cpu, time.time() - t0), flush=True)
        depth = 0
        while failing and depth < MAXD:
            cands = []
            for r in failing:
                kp, pn, kl, ln = r[:4]
                cands += [(kp, pn, kl + 1, 2 * ln, classes), (kp, pn, kl + 1, 2 * ln + 1, classes),
                          (kp + 1, 2 * pn, kl, ln, classes), (kp + 1, 2 * pn + 1, kl, ln, classes)]
            res = pool.map(certify, cands, chunksize=1)
            newfail, nl, np_ = [], 0, 0
            for i in range(len(failing)):
                rL, rP = res[4 * i:4 * i + 2], res[4 * i + 2:4 * i + 4]
                for r in rL + rP:
                    cpu += r[8]
                nL = sum(1 for r in rL if not r[7]); nP = sum(1 for r in rP if not r[7])
                useL = (nL > nP) or (nL == nP and (nL > 0 or depth % 2 == 0))
                chosen = rL if useL else rP
                if useL:
                    nl += 1
                else:
                    np_ += 1
                for r in chosen:
                    if not r[7]:
                        leaves.append((depth + 1,) + r[:7] + (r[8],))
                    else:
                        newfail.append(r)
            failing = newfail
            depth += 1
            print('level %d done: leaves %d failing %d (splits Lam %d p %d) cpu %.0f s wall %.0f s' % (depth, len(leaves), len(failing), nl, np_,
                  cpu, time.time() - t0), flush=True)
    with open(OUT, 'w') as f:
        for (d, kp, pn, kl, ln, qln, qhn, thn, dt) in leaves:
            f.write('PASS\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t-\t%.1f\n' % (d, kp, pn, kl, ln, qln, qhn, thn, dt))
        for r in failing:
            kp, pn, kl, ln, qln, qhn, thn, fl, dt = r
            f.write('FAIL\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%s\t%.1f\n' % (depth, kp, pn, kl, ln, qln, qhn, thn, ','.join(fl), dt))
    print('COVER leaves %d fails %d cpu %.0f s (%.3f core-h) wall %.0f s' % (len(leaves), len(failing), cpu, cpu / 3600, time.time() - t0),
          flush=True)


if __name__ == '__main__':
    main()
