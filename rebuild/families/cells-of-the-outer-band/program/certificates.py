#!/usr/bin/env python3
"""Certificates of single cells in a chart with three real parameters and ten complex unknowns: polynomial centre, approximate inverse and radii as integers, and the exact test of every row.
Read as a text by write_*.py, which use its functions."""
import sys, os, json, itertools, math, time
from fractions import Fraction as Q
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [os.path.join(HERE, 'kit')]
import numpy as np
import pk2fast_v2 as F, pack_kernel_v1 as PKN, fgrrb1_tree_glue_v1_copy as GL, t1pf_twin_v4e_copy as tw
SPF, CF, PFX, OUT = sys.argv[1:5]; NC = int(sys.argv[5]) if len(sys.argv) > 5 else 10
SP = json.load(open(SPF)); RF = os.path.join(os.path.dirname(os.path.abspath(SPF)), SP['rows']); E = 2 ** 64; T0 = time.time()
cells = json.load(open(CF))['cells']; KS = {}; CN = SP.get('credit', '')
W, d_ = SP['w'], SP['d']; HH = [[1, 1, [1, 0, 0]], [1, 1, [0, 1, 0]], [1, 1, [0, 0, 1]]] + SP['H']; CW = [[sum(a[j] * W[j][k] for j in range(3)) for k in range(3)] for _, _, a in HH]
H_LEAN = '[' + ', '.join('⟨%d, %d, ![%d, %d, %d]⟩' % (P, Qq, *a) for P, Qq, a in SP['H']) + ']'


def lhsrhs(h, c, x):
    P, Qq, _ = h; l, r = P ** d_, Qq ** d_
    for k in range(3):
        if c[k] >= 0: l *= E ** c[k]; r *= x[k] ** c[k]
        else: l *= x[k] ** -c[k]; r *= E ** -c[k]
    return l, r


def point(X):       # exact replica of MonK.ptM
    if min(X) < 1: return False
    return all((lambda t: t[0] <= t[1])(lhsrhs(h, c, X)) for h, c in zip(HH, CW))


def out(lo, hi):    # exact replica of MonK.outM
    return any((lambda t: t[1] < t[0])(lhsrhs(h, c, [hi[k] if c[k] >= 0 else lo[k] for k in range(3)])) for h, c in zip(HH, CW))


SET = {(6, 3, 8, 6): ('K8', 'ts6', 'tsY', 'K8 K6 10 6', 'okB_of_F8', 'sgFG K8'), (8, 3, 10, 6): ('K10', 'ts8', 'tsY', 'K10 K6 10 6', 'okB_of_F10', 'sgFG K10'),
       (8, 5, 12, 8): ('K12', 'ts8', 'tsY5', 'K12 K8 12 8', 'okB_of_F12', 'sgFG K12')}
MS = {D: [tuple(m) for m in F.MT.monos(D)] for D in (6, 8)}; Z = Q(0)
sys.path[:0] = [os.path.join(HERE, 'jut')]
def pairs(st): return '[' + ', '.join('(0x%x, 0x%x)' % (int(a), int(b)) for a, b in st) + ']'
dec = lambda s, n, wd: [(-(f >> 1) if f & 1 else f >> 1) for f in [(int(s) >> (wd * i)) & ((1 << wd) - 1) for i in range(n)]]
C, B = [], []


def cert(c):
    k = tuple(c[4])
    if k not in KS: KS[k] = PKN.PKernel(RF, *k) if k[1] == 3 else F.Kernel(RF, *k)
    p0 = [Q(a) for a in c[0]]; H = [Q(a) for a in c[1]]; assert all((a * E).denominator == 1 for a in p0 + H), c[:2]
    r = KS[k].cell([float(a) for a in p0], [float(a) for a in H], np.array([complex(*a) for a in c[2]]), certout=True); assert r['rc'] == 0, (c[:2], r.get('why'))
    q = r['cert']; PK = q.get('packed')
    if PK: q['wd'] = PK['wd']; q['cen_st'] = [[list(z)] for z in PK['cen']]
    ms = MS[q['DC']]; c0 = [int(a * E) for a in p0]; h0 = [int(a * E) for a in H]
    q['poly'] = [[dec(s, len(ms), q['wd']) for s in q['cen_st'][j][0]] for j in range(10)]; q['c0'], q['h0'], q['key'] = c0, h0, k
    return q


for i, c in enumerate(cells):
    q = cert(c); C.append(q); B.append((tuple(a - b for a, b in zip(q['c0'], q['h0'])), tuple(a + b for a, b in zip(q['c0'], q['h0']))))
print('certificates', len(C), '%.0f s' % (time.time() - T0), flush=True)
memo = {}


def ev(i, X):
    if (i, X) not in memo:
        q = [Q(X[k] - C[i]['c0'][k], C[i]['h0'][k]) for k in range(3)]; pw = [[q[k] ** e for e in range(9)] for k in range(3)]; mo = [pw[0][m[0]] * pw[1][m[1]] * pw[2][m[2]] for m in MS[C[i]['DC']]]
        memo[i, X] = [[sum(a * b for a, b in zip(s, mo) if a) for s in C[i]['poly'][j]] for j in range(10)]
    return memo[i, X]


def subr(a, c, X):
    A, D = ev(a, X), ev(c, X); return max((abs(D[j][z] - A[j][z]) + C[c]['radN'][10 * z + j]) / Q(C[a]['radN'][10 * z + j]) for j in range(10) for z in (0, 1))


FC = [(np.array([float(v) for v in q['c0']]), np.array([float(v) for v in q['h0']]), np.array([[[float(z) for z in s] for s in p] for p in q['poly']]), np.array([[float(q['radN'][10 * z + j]) for z in (0, 1)] for j in range(10)])) for q in C]
MAS = {D: np.array(MS[D], np.intc) for D in MS}; fm = {}


def evf(i, X):
    if (i, X) not in fm:
        q = (np.array([float(v) for v in X]) - FC[i][0]) / FC[i][1]; MA = MAS[C[i]['DC']]; fm[i, X] = F.DG.centre(FC[i][2], MA, q)
    return fm[i, X]


def exact(a, c, X):
    if a == c: return True, 0
    w = min(subr(a, c, X), subr(c, a, X)); return w <= 1, float(w)


def test(a, c, X):       # exact replica of UEF.inclG where it matters, floating point far from the limit
    if a == c: return True, 0
    d = np.abs(evf(a, X) - evf(c, X)); w = min(np.max((d + FC[c][3]) / FC[a][3]), np.max((d + FC[a][3]) / FC[c][3]))
    return (True, float(w)) if w <= .9 else (exact(a, c, X) if w <= 1.02 else (False, float(w)))


# ---- full boxes

def affc(q, j):
    ms = MS[q['DC']]; g4 = [ms.index(u) for u in [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)]]; r, i = q['poly'][j]
    hi = sum(abs(v) for k, v in enumerate(r) if k not in g4) + sum(abs(v) for k, v in enumerate(i) if k not in g4) + q['radN'][j] + q['radN'][10 + j]; f = [(Q(r[k], E), Q(i[k], E)) for k in g4]; return (f[0], f[1], f[2], f[3], Q(hi, E))


def par(q, b): return ((Q(q['c0'][b], E), Z), *[((Q(q['h0'][b], E) if t == b else Z), Z) for t in range(3)], Z)


ONE = ((Q(1), Z), (Z, Z), (Z, Z), (Z, Z), Z); mul = tw.qafmul


def t1rec(): pass
