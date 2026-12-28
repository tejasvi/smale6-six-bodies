#!/usr/bin/env python3
"""for the makers: cut the box when the answer is None.
Library:  kills(b, UNK, EX) -> (kill, h, t)   kill = 'H' (three forms / octagon for S), 'T' (disc check T1, one disc for both zeros), 'T2' (T1 with a disc per zero), None;  h = margin of H (> 0 passes, .003 room asked), t = value of T1 (< 1 passes).
Command:  fwb1_killtest_v1.py NP OUT.tsv CERT.pkl.gz ..   one row per file: file, unknowns, boxes, H, T, T2, none, largest T value used, numbers of the boxes without a kill (first 12)
b needs: ci, hi_ (whole numbers times 2^-64), J, C['cen_st'] (centre polynomials, 20 unknowns), C['radN']."""
import sys, os, pickle, gzip, itertools, numpy as np
sys.set_int_max_str_digits(0); HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [HERE, HERE + '/t1']
import disc_emit_v3 as DE
T6 = [(a, b, c) for a in range(7) for b in range(7) for c in range(7)]; PQ = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
try:
    from fwb1_chartZ_v1 import T6 as T6_
except Exception: T6_ = None
E6 = np.array(T6_) if T6_ is not None else None; NC = 165
fld = lambda s, i: (lambda f: -(f >> 1) if f & 1 else f >> 1)((int(s) >> (96 * i)) & ((1 << 96) - 1)); others = lambda s: [i for i in range(4) if i != s]
nd = np.cos(np.pi * (np.arange(6) + .5) / 6); G = np.unique(np.concatenate([nd, [-1., 0., 1.]])); UU = np.array(list(itertools.product(G, G, G)))
MM = UU[:, 0:1] ** E6[:, 0] * UU[:, 1:2] ** E6[:, 1] * UU[:, 2:3] ** E6[:, 2]
TF = [(1, -1, 0, 1), (128, 64, 112, 129), (128, 64, -112, 129)]; SF = [(923, -1000, 0, 1000), (923, 1000, 0, 1000), (923, 0, 1000, 1000), (923, 0, -1000, 1000), (1306, -1000, -1000, 1415), (1306, -1000, 1000, 1415), (1306, 1000, -1000, 1415), (1306, 1000, 1000, 1415)]
SC = 2. ** 40
def values(b, UNK, EX):
    """masses 4 x n, mean and odd part of the six R (6 x n), D, radius of the unknowns"""
    C = b['C']; J = int(b['J']); po = np.array([[fld(C['cen_st'][l][0][0], a) + 1j * fld(C['cen_st'][l][0][1], a) for a in range(NC)] for l in range(20)]) / 2. ** 64; y = (MM @ po.T).T
    p = (np.array([float(int(v)) for v in b['ci']]) + np.array([float(int(v)) for v in b['hi_']]) * UU) / 2. ** 64; M = np.array([np.prod([p[:, a] ** EX[a][j] for a in range(3)], axis=0) for j in range(4)]); D = y[19]
    x = [(y[j], y[10 + j] if j < J else np.ones(len(D)) if j == J else y[9 + j]) for j in range(10)]; ml = lambda a, c: (a[0] * c[0] + D * a[1] * c[1], a[0] * c[1] + a[1] * c[0]); sc = lambda m, a: (m * a[0], m * a[1]); ad = lambda a, c: (a[0] + c[0], a[1] + c[1])
    if UNK == 'P': R = [x[4 + q] for q in range(6)]
    elif UNK[0] == 'Z':
        s = int(UNK[1]); o = others(s); s2 = ml(x[3], x[3]); r = {}
        for q, (i, j) in enumerate(((0, 1), (0, 2), (1, 2))): r[tuple(sorted((o[i], o[j])))] = ml(s2, x[4 + q])
        for q in range(3): r[tuple(sorted((o[q], s)))] = x[7 + q]
        R = [r[k] for k in PQ]
    else:
        t = (0., 0.)
        for q, (i, j) in enumerate(PQ): t = ad(t, sc(M[i] * M[j], x[3 + q]))
        g = ml(x[9], t); g2 = ml(g, g); R = [ml(g2, x[3 + q]) for q in range(6)]
    return M, np.array([q[0] for q in R]), np.array([q[1] for q in R]), D, max(float(int(v)) for v in C['radN']) / 2. ** 64
def disc(M, Rs):
    """data of the disc check: M 4 x n (common factor free per point), Rs list of 6 x n arrays"""
    m = M / np.max(M, axis=0); lo, hi = m.min(1) * (1 - 1e-6), m.max(1) * (1 + 1e-6); R = np.concatenate(Rs, axis=1); c = (R.real.min(1) + R.real.max(1)) / 2 + 1j * (R.imag.min(1) + R.imag.max(1)) / 2; r = np.abs(R - c[:, None]).max(1) * 1.002 + 1e-6; k = SC / np.abs(c).max()
    return dict(ml=[int(v * SC) for v in lo], mh=[int(v * SC) + 1 for v in hi], cr=[int(round(v)) for v in c.real * k], ci=[int(round(v)) for v in c.imag * k], r=[int(v * k) + 2 for v in r])
def kills(b, UNK, EX, both=False):
    M, e, o, D, rad = values(b, UNK, EX); mm = np.array([M[i] * M[j] for i, j in PQ]); S = mm.sum(0); Te, To = (mm * e).sum(0) / S, (mm * o).sum(0) / S; de = np.sqrt(np.abs(D)); w = de * np.abs(To)
    h = float(np.min([(c + p * Te.real - q * Te.imag) / k for c, p, q, k in (SF if UNK[0] == 'S' else TF)] - w)) - 20 * rad
    if h > .003 and not both: return 'H', h, 9.
    s = np.sqrt(D.astype(complex)); a, c = e + s * o, e - s * o; q = DE.solve(disc(M, [a, c])); t = q['value'] if q else 9.
    if t < 1: return ('H' if h > .003 else 'T'), h, t
    q1, q2 = DE.solve(disc(M, [a])), DE.solve(disc(M, [c])); t = max(q1['value'], q2['value']) if q1 and q2 else 9.
    # the two branches of the root exchange when D passes 0: discs per zero only where D stays away from 0
    if t < 1 and np.min(np.abs(D)) > 1.0001 * np.max(np.abs(D - D[len(D) // 2])) * .71: return ('H' if h > .003 else 'T2'), h, t
    return ('H' if h > .003 else None), h, t
def one(f):
    d = pickle.load(gzip.open(f)); EX = [list(map(int, r)) for r in d['EX']]; UNK = d['unk']; BX = [b for b in d['boxes'] if b['kind'] == 'two' and b['rc'] == 0 and b['C']]; K = [kills(b, UNK, EX) for b in BX]; cnt = {k: sum(q[0] == k for q in K) for k in ('H', 'T', 'T2', None)}
    return (os.path.basename(f), UNK, len(BX), cnt['H'], cnt['T'], cnt['T2'], cnt[None], '%.3f' % max([q[2] for q in K if q[0] in ('T', 'T2')], default=0), ' '.join('%s(%.3f,%.2f)' % (b.get('number'), q[1], q[2]) for b, q in zip(BX, K) if q[0] is None)[:260])
if __name__ == '__main__':
    import multiprocessing as mp
    NP, OUT, FS = int(sys.argv[1]), sys.argv[2], sys.argv[3:]; fo = open(OUT, 'w'); tot = [0] * 5; ok = 0
    with mp.get_context('fork').Pool(NP) as P:
        for r in P.imap_unordered(one, FS): fo.write('\t'.join(map(str, r)) + '\n'); fo.flush(); tot = [a + b for a, b in zip(tot, r[2:7])]; ok += r[6] == 0
    print('files %d, all boxes with a kill in %d; boxes %d: H %d, T %d, T2 %d, none %d' % (len(FS), ok, *tot))
