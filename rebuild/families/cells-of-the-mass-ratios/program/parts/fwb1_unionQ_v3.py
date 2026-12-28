#!/usr/bin/env python3
"""fwb1_unionQ_v3.py ID SRC OUT NP CERT.pkl.gz .. the record is RecK Kd KA, KA = TriHoldQ or T1P): ONE record with both zeros over exactly the cell (FWSG.PairW).
v3: where two boxes touch and no direct comparison and no chain works (wide boxes: the inner radius of one is as large as the tube of the other) TWO SMALL ONE-ZERO BOXES at one common point are made (finished kernel, fwb1_onebox_v1.py) and both pairs are compared with them (FWSG.PairC.pair_of_two): modules Lk<ID>B, Hk<ID>B, Jh<ID>B.
After fwb1_pair_v2.py / _v3.py (same ID, OUT, CERT; PAIRS.tsv).  Joins at one point of every common face (equal J: jq_same; different J: jq_diff, balls), union with point chains (unionQ), coverage (coverQ, the same whole-number check as in Lean), cellQ.
Modules: Gq<ID> (pieces), Jq<ID>B<nn> (joins), UZ/Tq<ID>, UZ/Eq<ID>B<nn>, UZ/Uq<ID> (rq, facts, closed, zeros, kill), UZ/Vq<ID> (cov, cell); OUT/build_unionQ.txt.  MARGIN (environment, default 0) = widening of the cell in 1/2048; MODE=cell (default): cell box of the grid 251/125."""
import sys, os, pickle, gzip, time, itertools, collections, math, multiprocessing as mp
from math import gcd
import numpy as np
sys.set_int_max_str_digits(0); sys.setrecursionlimit(100000); HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import fwb1_chartZ_v1 as Z, fwb1_onebox_v1 as OB1
from fwb1_chartZ_v1 import T6, ident, opt, others
ID, SRC, OUT, NP = sys.argv[1:5]; NP = int(NP); t0 = time.time(); F = SRC + '/FWSG/'; os.makedirs(F + 'UZ', exist_ok=True); BX = []; H = None; U = 1 << 64; PERJ, JC, JM = 48, 60, 480
for f in sys.argv[5:]: d = pickle.load(gzip.open(f)); H = H or d; BX += d['boxes']
EX = [list(map(int, r)) for r in H['EX']]; UNK = H['unk']; CH = ident(EX, UNK); IJK = [int(v) for v in H['tree'][1:4]]; P_ = {l.split('\t')[0]: l.rstrip('\n').split('\t') for l in open(OUT + '/PAIRS.tsv')}; cnt = {}; PC = []
for b in sorted((b for b in BX if b['kind'].lower() == 'two' and b['rc'] == 0 and b['C'] and None not in b['ci'] and None not in b['hi_']), key=lambda b: (b['number'], [tuple(c) for c in b['cuts']])):
    cnt[b['number']] = cnt.get(b['number'], -1) + 1; n = '%sp%dc%d' % (ID, b['number'], cnt[b['number']])
    if n in P_ and P_[n][1] != '-1': PC.append(dict(n=n, blk=('Ht%sB%04d' % (ID, int(P_[n][1][1:])) if P_[n][1][0] == 'T' else 'Hp%sB%04d' % (ID, int(P_[n][1]))), kl=('kl' if P_[n][1][0] == 'T' else 'rq.ka'), J=int(b['J']), c=[int(v) for v in b['ci']], h=[int(v) for v in b['hi_']], cuts=[tuple(c) for c in b['cuts']], C=b['C'], rad=[int(v) for v in b['C']['radN']], rin=[int(v) for v in b['C']['rinN']]))
n = len(PC); LO = [[c - h for c, h in zip(p['c'], p['h'])] for p in PC]; HI = [[c + h for c, h in zip(p['c'], p['h'])] for p in PC]; nm = [p['n'] for p in PC]
Kd, k2 = ('(kZ FWSG.%s.C.σ)' % CH, '(k2Z FWSG.%s.C.σ)' % CH) if UNK[0] == 'Z' else ('FWSG.%s.Kd' % CH, 'k2P' if UNK == 'P' else '(k2S %s)' % UNK[1:])
# values at a point, balls as in FWSG.StateAt
def dg(cur): return [(-(f >> 1) if f & 1 else f >> 1) for f in ((int(cur) >> (96 * i)) & ((1 << 96) - 1) for i in range(165))]
def digits(p):
    if 'D' not in p: p['D'] = [dg(p['C']['cen_st'][a][0][r]) for r in (0, 1) for a in range(len(p['C']['cen_st']))]
    return p['D']
def values(p, P):
    q = [P[k] - p['c'][k] for k in range(3)]; T = [[q[k] ** j * p['h'][k] ** (8 - j) for j in range(9)] for k in range(3)]; W = [T[0][m[0]] * T[1][m[1]] * T[2][m[2]] for m in T6]; H_ = (p['h'][0] * p['h'][1] * p['h'][2]) ** 8
    return [(2 * sum(v * w for v, w in zip(d, W)) + H_) // (2 * H_) for d in digits(p)]
class Bl:
    def __init__(s, a, b, r): s.a, s.b, s.r = a, b, r
    def mul(x, y): return Bl((x.a * y.a - x.b * y.b) // U, (x.a * y.b + x.b * y.a) // U, ((abs(x.a) + abs(x.b)) * y.r + (abs(y.a) + abs(y.b)) * x.r + 2 * x.r * y.r) // U + 2)
    def sub(x, y): return Bl(x.a - y.a, x.b - y.b, x.r + y.r)
    def ce(x): return Bl(x.a, x.b, 0)
    def up(x): return abs(x.a) + abs(x.b) + 2 * x.r
    def lo(x): return max(0, max(abs(x.a), abs(x.b)) - x.r)
one = Bl(U, 0, 0)
def divc(u, v):   # centre of the quotient and the least radius that the test takes
    d = v.a * v.a + v.b * v.b; a, b = (u.a * v.a + u.b * v.b) * U // d, (u.b * v.a - u.a * v.b) * U // d; l = v.lo()
    if l <= 0: return None
    return Bl(a, b, (u.sub(Bl(a, b, 0).mul(v)).up() * U + l - 1) // l)
hpl = lambda J, j: 10 + j if j < J else 9 + j
def join(t):
    i, j = t; A, C = PC[i], PC[j]; L = [max(LO[i][k], LO[j][k]) for k in range(3)]; H_ = [min(HI[i][k], HI[j][k]) for k in range(3)]; best = None
    for s in ((8,), (3, 13), (1, 5, 11, 15)):
        for P in itertools.product(*[[(L[k] * (16 - q) + H_[k] * q) // 16 for q in s] if H_[k] > L[k] else [L[k]] for k in range(3)]):
            V = [values(A, P), values(C, P)]
            for x, y in ((0, 1), (1, 0)):
                a, c = (A, C) if x == 0 else (C, A); va, vc = V[x], V[y]
                if a['J'] == c['J']: m = min((c['rad'][q] - a['rin'][q] - 2 - abs(va[q] - vc[q])) / c['rad'][q] for q in range(40)); Y = Y2 = None
                else:
                    Y = [Bl(va[q], va[20 + q], max(a['rin'][q], a['rin'][20 + q]) + 1) for q in range(20)]; hb = lambda q: one if q == a['J'] else Y[hpl(a['J'], q)]; g = hb(c['J']); Y2 = [None] * 20; o = divc(one, g)
                    if o is None or abs(o.a) + abs(o.b) + o.r > 1 << 199: continue
                    ok = True
                    for q in range(10): Y2[q] = Bl(Y[q].a, Y[q].b, Y[q].r)
                    for q in range(10):
                        if q != c['J']:
                            w = divc(hb(q), g); ok = ok and w is not None; Y2[hpl(c['J'], q)] = w
                    if not ok: continue
                    w = Y[19].mul(g.mul(g)); Y2[19] = w; m = min(min((c['rad'][q] - Y2[q].r - 1 - abs(Y2[q].a - vc[q])) / c['rad'][q], (c['rad'][20 + q] - Y2[q].r - 1 - abs(Y2[q].b - vc[20 + q])) / c['rad'][20 + q]) for q in range(20))
                if best is None or m > best[0]: best = (m, i if x == 0 else j, j if x == 0 else i, P, va, vc, [(q.a, q.b, q.r) for q in Y] if Y else None, [(q.a, q.b, q.r) for q in Y2] if Y2 else None)
        if best and best[0] > .05: break
    return best or (-9., i, j, None, None, None, None, None)
face = []; prs = []; TOUCH = [set() for _ in range(n)]
for i in range(n):
    for j in range(i + 1, n):
        d = [min(HI[i][k], HI[j][k]) - max(LO[i][k], LO[j][k]) for k in range(3)]
        if min(d) < 0: continue
        prs.append((i, j)); TOUCH[i].add(j); TOUCH[j].add(i)
        if sum(v == 0 for v in d) <= 1: face.append((i, j))
with mp.get_context('fork').Pool(NP) as PO: R = PO.map(join, face, chunksize=1)
JN = [r for r in R if r[0] > 0]; bad = [(nm[r[1]], nm[r[2]], round(r[0], 3)) for r in R if not r[0] > 0]; adj = [dict() for _ in range(n)]
for g, r in enumerate(JN): a, b = r[1], r[2]; m = 'FWSG.Jq%sB%04d' % (ID, g // PERJ); adj[a][b] = ('JQ.%s__%s' % (nm[a], nm[b]), m, 0); adj[b][a] = ('JQ.%s__%s' % (nm[a], nm[b]), m, 1)
def chain(i, j, P):
    D = {i: None}; q = collections.deque([i])
    while q and j not in D:
        u = q.popleft()
        for v in adj[u]:
            if v not in D and (v == j or all(LO[v][d] <= P[d] <= HI[v][d] for d in range(3))): D[v] = u; q.append(v)
    if j not in D: return None
    c = []; u = D[j]
    while u != i: c.append(u); u = D[u]
    return c[::-1]
def conn(i, j):
    lo = [max(LO[i][k], LO[j][k]) for k in range(3)]; hi = [min(HI[i][k], HI[j][k]) for k in range(3)]; near = [m for m in TOUCH[i] & TOUCH[j]]
    for P in itertools.product(*[sorted({lo[k], hi[k]} | {w for m in near for w in (LO[m][k], HI[m][k]) if lo[k] < w < hi[k]}) for k in range(3)]):
        c = chain(i, j, P)
        if c is not None: return P, c
    return None
def allct():
    ct = [dict() for _ in range(n)]; miss = []
    for i, j in prs:
        if j in adj[i]: continue
        c = conn(i, j)
        if c is None: miss.append((i, j)); continue
        ct[i][j] = c; ct[j][i] = (c[0], c[1][::-1])
    return ct, miss
half = lambda x: Bl(x.a // 2, x.b // 2, x.r // 2 + 1); addb = lambda x, y: Bl(x.a + y.a, x.b + y.b, x.r + y.r)
def two_of(p, V):   # the two zeros at a point from the values of the pair box, floating point
    y = [complex(V[q], V[20 + q]) / 2. ** 64 for q in range(20)]; s_ = y[19] ** .5; h_ = lambda q: 1. if q == p['J'] else y[hpl(p['J'], q)]; return [y[q] + s_ * h_(q) for q in range(10)], [y[q] - s_ * h_(q) for q in range(10)]
def from_two(p, V, X1, X2):   # balls of the doubled unknowns from the balls of two zeros (FWSG.K.c21) and the room in the tube of p
    J = p['J']; g = X1[J].sub(X2[J]); Y = [None] * 20; o = divc(one, g)
    if o is None or abs(o.a) + abs(o.b) + o.r > 1 << 199: return -9., None
    for q in range(10): Y[q] = half(addb(X1[q], X2[q]))
    for q in range(10):
        if q != J:
            Y[hpl(J, q)] = divc(X1[q].sub(X2[q]), g)
            if Y[hpl(J, q)] is None: return -9., None
    Y[19] = half(g).mul(half(g)); return min(min((p['rad'][q] - Y[q].r - 1 - abs(Y[q].a - V[q])) / p['rad'][q], (p['rad'][20 + q] - Y[q].r - 1 - abs(Y[q].b - V[20 + q])) / p['rad'][20 + q]) for q in range(20)), Y
HLP = []; JH = []; KER = [None]
def mkhelp(P, X):
    if KER[0] is None: KER[0] = OB1.Helper(H['rows_tree'], OUT + '/rows')
    o = []
    for x in X:
        b = KER[0].box(P, x)
        if b is None: return None
        q = dict(C=b['C'], c=b['c'], h=b['h'], rin=[int(v) for v in b['C']['rinN']], worst=b['worst']); q['V'] = values(q, P); q['X'] = [Bl(q['V'][k], q['V'][10 + k], max(q['rin'][k], q['rin'][10 + k]) + 1) for k in range(10)]; o.append(q)
    return o
def with_help(i, j):
    """a join of two pair boxes through two small one-zero boxes"""
    for k, (P, h1, h2) in enumerate(HLP):
        if all(max(LO[i][a], LO[j][a]) <= P[a] <= min(HI[i][a], HI[j][a]) for a in range(3)):
            Vi, Vj = values(PC[i], P), values(PC[j], P); a, Yi = from_two(PC[i], Vi, h1['X'], h2['X']); b, Yj = from_two(PC[j], Vj, h1['X'], h2['X'])
            if min(a, b) > .05: return min(a, b), k, P, Vi, Vj, Yi, Yj
    L = [max(LO[i][k], LO[j][k]) for k in range(3)]; H_ = [min(HI[i][k], HI[j][k]) for k in range(3)]; C = []
    for P in itertools.product(*[sorted({(L[k] * (16 - q) + H_[k] * q) // 16 for q in (0, 2, 5, 8, 11, 14, 16)}) for k in range(3)]):
        Vi, Vj = values(PC[i], P), values(PC[j], P); x1, x2 = two_of(PC[i], Vi); B_ = lambda x: [Bl(int(v.real * 2. ** 64), int(v.imag * 2. ** 64), 1 << 24) for v in x]; C.append((min(from_two(PC[i], Vi, B_(x1), B_(x2))[0], from_two(PC[j], Vj, B_(x1), B_(x2))[0]), P, Vi, Vj, x1, x2))
    for m, P, Vi, Vj, x1, x2 in sorted(C, key=lambda z: -z[0])[:6]:
        if m < .05: break
        h = mkhelp(P, (x1, x2))
        if h is None: continue
        a, Yi = from_two(PC[i], Vi, h[0]['X'], h[1]['X']); b, Yj = from_two(PC[j], Vj, h[0]['X'], h[1]['X'])
        if min(a, b) > .02: HLP.append((P, h[0], h[1])); return min(a, b), len(HLP) - 1, P, Vi, Vj, Yi, Yj
    return None
ct, miss = allct(); fset = set(face)
if miss:
    for i, j in sorted(miss, key=lambda p: (p not in fset, p)):
        if j in adj[i] or conn(i, j) is not None: continue
        r = with_help(i, j)
        if r is None: continue
        g = len(JH); JH.append((i, j) + r); m = 'FWSG.Jh%sB%04d' % (ID, g // PERJ); adj[i][j] = ('JQ.%s__%s' % (nm[i], nm[j]), m, 0); adj[j][i] = ('JQ.%s__%s' % (nm[i], nm[j]), m, 1)
    ct, miss = allct()
miss = [(nm[i], nm[j]) for i, j in miss]
C_ = [p['c'] for p in PC]; addr = [0] * n
def build(I, a, w):
    if len(I) == 1: addr[I[0]] = a; return I[0]
    ax = max(range(3), key=lambda k: (max(HI[i][k] for i in I) - min(LO[i][k] for i in I)) / max(HI[i][k] for i in I)); I = sorted(I, key=lambda i: (C_[i][ax], C_[i])); m = len(I) // 2; return (build(I[:m], a, 2 * w), build(I[m:], a + w, 2 * w))
print(ID, H['tree'], 'chart', CH, 'pieces', n, 'of', len(BX), 'boxes; faces', len(face), 'joined', len(JN), 'smallest room %.3f' % min([r[0] for r in JN], default=0), 'with another J', sum(r[6] is not None for r in JN), 'NOT JOINED', len(bad), bad[:4], 'touching pairs', len(prs), 'helpers', len(HLP), 'joins with them', len(JH), 'without chain', len(miss), miss[:4], '%.0f s' % (time.time() - t0), flush=True)
if miss: open(OUT + '/SUMMARY_unionQ.txt', 'w').write('%s NO UNION: %d touching pairs without chain, %d faces not joined\n' % (ID, len(miss), len(bad))); sys.exit(3)
nl = lambda v: 'nat_lit %d' % v; b6 = lambda lo, hi: '⟨%s⟩' % ', '.join(nl(v) for k in range(3) for v in (lo[k], hi[k])); li = lambda v: '[%s]' % ', '.join(map(str, v)); bl = lambda Y: '[%s]' % ', '.join('⟨%d, %d, %d⟩' % q for q in Y)
hd = ['', 'set_option autoImplicit false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', '']; op = 'open FWSG FWSG.Z FWSG.K FWSG.X PK2 PK2.RG'
L = ['import FWSG.PairW'] + ['import FWSG.' + b for b in sorted({p['blk'] for p in PC})] + hd + ['/-! # FWSG.Gq%s (famsWrapB1, generated by py/fwb1_unionQ_v3.py): the boxes with two zeros of %s as pieces -/' % (ID, H['tree']), '', 'namespace FWSG.PQ', '', op, '', 'noncomputable section', '']
L += ['def %s : PcQ %s FWSG.%s.C KA := ofTwo (k := %s) (J := %d) (by norm_num) C.%s.T C.%s.c C.%s.h C.%s.okc rfl C.%s.cell C.%s.%s' % (p['n'], Kd, CH, k2, p['J'], *[p['n']] * 6, p['kl']) for p in PC] + ['', 'end', '', 'end FWSG.PQ', '']
open(F + 'Gq%s.lean' % ID, 'w').write('\n'.join(L)); mods = [('FWSG.Gq' + ID, 12)]
for g in range(0, len(JN), PERJ):
    m = 'Jq%sB%04d' % (ID, g // PERJ); L = ['import FWSG.Gq' + ID] + hd + ['/-! # FWSG.%s (famsWrapB1, generated by py/fwb1_unionQ_v3.py): joins at one point of boxes with two zeros of %s -/' % (m, H['tree']), '', 'namespace FWSG.JQ', '', op, '']
    for w, i, j, P, va, vc, Y, Y2 in JN[g:g + PERJ]:
        a, b = nm[i], nm[j]; ar = 'C.%s.cell C.%s.cell C.%s.okc C.%s.okc C.%s.loc rfl rfl rfl rfl Sw.len8 Sw.len8 ts8 ts8' % (a, b, a, b, a); L += ['theorem %s__%s : ∀ z : (Fin 3 → ℝ) × (ℕ → ℂ), z.1 ∈ Bx PQ.%s.c PQ.%s.h → z.1 ∈ Bx PQ.%s.c PQ.%s.h → (z ∈ PQ.%s.Z ↔ z ∈ PQ.%s.Z) := by' % (a, b, a, a, b, b, a, b)]
        if Y is None: L += ['  have h := jq_same (P := (%d, %d, %d)) (V1 := %s) (V2 := %s) (E1 := 1) (E2 := 1) %s (by decide +kernel) (by decide +kernel) (by decide +kernel)' % (*P, li(va), li(vc), ar)]
        else: L += ['  have h := jq_diff (P := (%d, %d, %d)) (V1 := %s) (V2 := %s) (E1 := 1) (E2 := 1) (Y := %s) (Y\' := %s) (by norm_num) %s (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)' % (*P, li(va), li(vc), bl(Y), bl(Y2), ar)]
        L += ['  exact pq_of PQ.%s PQ.%s h.1 h.2' % (a, b), '']
    open(F + m + '.lean', 'w').write('\n'.join(L + ['end FWSG.JQ', ''])); mods.append(('FWSG.' + m, 13))
PH = 8
for g in range(0, len(HLP), PH):
    tl, th = [], []
    for k in range(g, min(g + PH, len(HLP))):
        for e, q in zip('ab', HLP[k][1:]): l_, h_ = OB1.lines('%sk%d%s' % (ID, k, e), q['C'], q['c'], q['h'], CH, UNK); tl.append(l_); th.append(h_)
    b = g // PH; open(F + 'Lk%sB%04d.lean' % (ID, b), 'w').write('import PKL.CertF\nimport FWSG.Ch\nimport FWSG.%s\nimport FWSG.%sJ\n\n' % (CH, CH) + opt % 0 + '/-! # FWSG.Lk%sB%04d (famsWrapB1, generated by py/fwb1_unionQ_v3.py): light certificates of small one-zero boxes at join points of %s -/\n\nopen MixTM5 MixTMKitsW192 PKL PKL.Fast\n\n' % (ID, b, H['tree']) + '\n'.join(tl))
    open(F + 'Hk%sB%04d.lean' % (ID, b), 'w').write('import FWSG.FactsB\nimport FWSG.%sK\nimport FWSG.Lk%sB%04d\n\n' % (CH, ID, b) + opt % 4000000 + '/-! # FWSG.Hk%sB%04d (famsWrapB1, generated by py/fwb1_unionQ_v3.py): small one-zero boxes at join points of %s -/\n\nopen PK2 PK2.RG GBC127A1.TP NKTube NKTube.DC10\n\n' % (ID, b, H['tree']) + '\n'.join(th)); mods += [('FWSG.Lk%sB%04d' % (ID, b), 4), ('FWSG.Hk%sB%04d' % (ID, b), 11)]
for g in range(0, len(JH), PERJ):
    m = 'Jh%sB%04d' % (ID, g // PERJ); part = JH[g:g + PERJ]; L = ['import FWSG.PairC', 'import FWSG.Gq' + ID] + ['import FWSG.Hk%sB%04d' % (ID, b) for b in sorted({r[3] // PH for r in part})] + hd + ['/-! # FWSG.%s (famsWrapB1, generated by py/fwb1_unionQ_v3.py): joins of boxes with two zeros of %s through small one-zero boxes -/' % (m, H['tree']), '', 'namespace FWSG.JQ', '', op, '']
    for i, j, room, k, P, Vi, Vj, Yi, Yj in part:
        h1, h2 = HLP[k][1:]; na, nb_ = '%sk%da' % (ID, k), '%sk%db' % (ID, k); t3 = lambda Y: bl([(q.a, q.b, q.r) for q in Y]); L += ['theorem %s__%s : ∀ z : (Fin 3 → ℝ) × (ℕ → ℂ), z.1 ∈ Bx PQ.%s.c PQ.%s.h → z.1 ∈ Bx PQ.%s.c PQ.%s.h → (z ∈ PQ.%s.Z ↔ z ∈ PQ.%s.Z) := by' % (nm[i], nm[j], nm[i], nm[i], nm[j], nm[j], nm[i], nm[j])]
        for t, x, V, Y in (('h1', i, Vi, Yi), ('h2', j, Vj, Yj)):
            L += ['  have %s := pair_of_two (k := %s) (J := %d) (P := (%d, %d, %d)) (V := %s) (V1 := %s) (V2 := %s) (E := 1) (E1 := 1) (E2 := 1) (X1 := %s) (X2 := %s) (Y := %s) (by norm_num) C.%s.cell C.%s.cell C.%s.cell C.%s.okc C.%s.okc C.%s.okc C.%s.loc C.%s.loc rfl rfl rfl rfl rfl rfl Sw.len8 Sw.len8 Sw.len8 ts8 ts8 ts8 %s'
                  % (t, k2, PC[x]['J'], *P, li(V), li(h1['V']), li(h2['V']), t3(h1['X']), t3(h2['X']), t3(Y), nm[x], na, nb_, nm[x], na, nb_, na, nb_, ' '.join(['(by decide +kernel)'] * 7))]
        L += ['  exact pq_of PQ.%s PQ.%s ⟨h1.1.1, h2.1.1⟩ (fun x => (h1.2 x).symm.trans (h2.2 x))' % (nm[i], nm[j]), '']
    open(F + m + '.lean', 'w').write('\n'.join(L + ['end FWSG.JQ', ''])); mods.append(('FWSG.' + m, 13))
tree = build(list(range(n)), 0, 1); leaves = lambda t: [t] if isinstance(t, int) else leaves(t[0]) + leaves(t[1]); order = leaves(tree)
def hull(t): I = leaves(t); return [min(LO[i][k] for i in I) for k in range(3)], [max(HI[i][k] for i in I) for k in range(3)]
rt = lambda t: '.leaf PQ.%s' % nm[t] if isinstance(t, int) else '.node (%s) (%s)' % (rt(t[0]), rt(t[1])); nb = {i: sorted(adj[i], key=lambda j: addr[j]) for i in order}
def dt(t):
    if isinstance(t, int): return '.leaf (%s) ⟨%s, [%s], [%s]⟩' % (nl(addr[t]), b6(LO[t], HI[t]), ', '.join(nl(addr[j]) for j in nb[t]), ', '.join('(%s, (%s, %s, %s), [%s])' % (nl(addr[j]), *map(nl, c[0]), ', '.join(nl(addr[k]) for k in c[1])) for j, c in sorted(ct[t].items(), key=lambda z: addr[z[0]]) if addr[j] > addr[t]))
    return '.node %s (%s) (%s)' % (b6(*hull(t)), dt(t[0]), dt(t[1]))
def chunks(t, f, node, pre, acc):
    if len(leaves(t)) <= 48: acc.append(f(t)); return '%s%d' % (pre, len(acc) - 1)
    a = chunks(t[0], f, node, pre, acc); b = chunks(t[1], f, node, pre, acc); return node(t) % (a, b)
RR, TT = [], []; tR = chunks(tree, rt, lambda t: '.node (%s) (%s)', 'R', RR); tT = chunks(tree, dt, lambda t: '.node ' + b6(*hull(t)) + ' (%s) (%s)', 't', TT); ns = 'FWSG.UZ.q' + ID
L = ['import FWSG.Gq' + ID] + hd + ['/-! # FWSG.UZ.Tq%s (famsWrapB1, generated by py/fwb1_unionQ_v3.py): the %d pieces of %s as a tree -/' % (ID, n, H['tree']), '', 'namespace ' + ns, '', op, '', 'noncomputable section', ''] + ['def R%d : FWSG.ZU.Tr (PcQ %s FWSG.%s.C KA) := %s' % (i, Kd, CH, s) for i, s in enumerate(RR)] + ['/-- the pieces -/', 'def R : FWSG.ZU.Tr (PcQ %s FWSG.%s.C KA) := %s' % (Kd, CH, tR), ''] + ['def t%d : DT := %s' % (i, s) for i, s in enumerate(TT)]
L += ['/-- the boxes of the pieces -/', 'def t : DT := ' + tT, '', 'theorem fit : fitsQ R t = true := by decide +kernel', '/-- every two pieces that touch are joined or connected at a common point -/', 'theorem ok : t.ok = true := by decide +kernel', '', 'end', '', 'end ' + ns, '']; open(F + 'UZ/Tq%s.lean' % ID, 'w').write('\n'.join(L)); mods.append(('FWSG.UZ.Tq' + ID, 14)); E = [(i, j) for i in order for j in nb[i]]; ms = []; k = 0
for a in range(0, len(E), JM):
    e = E[a:a + JM]; m = 'Eq%sB%02d' % (ID, len(ms)); L = ['import FWSG.UZ.Tq' + ID] + ['import ' + x for x in sorted({adj[i][j][1] for i, j in e})] + hd + ['/-! # FWSG.UZ.%s (famsWrapB1, generated by py/fwb1_unionQ_v3.py): joins as facts about the tree of pieces -/' % m, '', 'namespace ' + ns, '', op, '']
    for b in range(0, len(e), JC):
        q = e[b:b + JC]; L += ['def J%d : List (ℕ × ℕ) := [%s]' % (k, ', '.join('(%s, %s)' % (nl(addr[i]), nl(addr[j])) for i, j in q)), 'theorem hJ%d : ∀ p ∈ J%d, PQ R p :=' % (k, k), '  ' + ' <| '.join('fc (P := PQ R) (a := (%s, %s)) %s' % (nl(addr[i]), nl(addr[j]), adj[i][j][0] if not adj[i][j][2] else '(fun z h1 h2 => (%s z h2 h1).symm)' % adj[i][j][0]) for i, j in q) + ' <| fn', '']; k += 1
    open(F + 'UZ/%s.lean' % m, 'w').write('\n'.join(L + ['end ' + ns, ''])); ms.append(m); mods.append(('FWSG.UZ.' + m, 15))
L = ['import FWSG.UZ.Tq' + ID] + ['import FWSG.UZ.' + m for m in ms] + hd + ['/-! # FWSG.UZ.Uq%s (famsWrapB1, generated by py/fwb1_unionQ_v3.py): **BOTH ZEROS OF %s (%s) OVER ALL %d BOXES AS ONE RECORD** -/' % (ID, H['tree'], H.get('zero', '-'), n), '', 'namespace ' + ns, '', op + ' Set GBC127A1.TP NKTube NKTube.DC10 C143CORNR.NK.ZeroPart', '', 'noncomputable section', '', 'def Js : List (List (ℕ × ℕ)) := [%s]' % ', '.join('J%d' % i for i in range(k)),
     'theorem js_eq : eqL Js.flatten t.js = true := by decide +kernel', 'theorem hJs : ∀ l ∈ Js, ∀ p ∈ l, PQ R p :=', '  ' + ' <| '.join(['fl hJ%d' % i for i in range(k)] + ['fln']), 'theorem hJ : ∀ p ∈ t.js, PQ R p := by', '  rw [← eqL_of js_eq]', '  exact ff hJs', '', '/-- the kind of the unknowns -/', 'def Kd : KD := ' + Kd, '/-- the masses -/', 'def M : Set (Fin 3 → ℝ) := MQ R t', '/-- the chart zeros, two over a mass -/', 'def Zs : Set ((Fin 3 → ℝ) × (ℕ → ℂ)) := ZQ R t',
     '/-- **both zeros over every mass of `M`, with the kill** -/', 'theorem rq : RecK Kd KA M Zs := unionQ FWSG.%s.C_ok rfl R t fit ok hJ' % CH, '/-- the states round the zeros -/', 'def T : Set ((Fin 3 → ℝ) × (Fin 10 → ℂ)) := zt M (Kd.St Zs)', 'theorem facts : TubeFacts T M := rq.facts.1', 'theorem closed : IsClosed M := rq.facts.2.1', 'theorem zeros : ∀ ρ u, (Z10 ρ u ∧ (ρ, u) ∈ T) ↔ (ρ, u) ∈ Kd.St Zs := rq.facts.2.2.1', 'theorem kill : ∀ y ∈ T, Z10 y.1 y.2 → KA y := rq.facts.2.2.2', '', 'end', '', 'end ' + ns, ''] + ['#print axioms %s.%s' % (ns, x) for x in ('rq', 'facts', 'kill')] + ['']
open(F + 'UZ/Uq%s.lean' % ID, 'w').write('\n'.join(L)); mods.append(('FWSG.UZ.Uq' + ID, 16))
# coverage: tree of cuts from the root box, the cell exactly
I_ = lambda x: int(math.ldexp(x, 64)); RL, RH = [I_(v) for v in H['root_lo']], [I_(v) for v in H['root_hi']]; mg = int(os.environ.get('MARGIN', '0')); X = [(1, 0, 0), (-1, 1, 0), (0, -1, 1)]; neg = lambda q: tuple(-v for v in q); red = lambda h: (h[0] // gcd(h[0], h[1]), h[1] // gcd(h[0], h[1]), h[2]); SRT = [(1, 1, x) for x in X]; A = []; low, up = {}, {}
for a in range(3):
    if IJK[a]: low[a] = 3 + len(A); A.append(red((251 ** IJK[a] * 2048, 125 ** IJK[a] * (2048 + mg), X[a])))
    else: low[a] = a
    up[a] = 3 + len(A); A.append(red((125 ** (IJK[a] + 1) * 2048, 251 ** (IJK[a] + 1) * (2048 + mg), neg(X[a]))))
FF = SRT + A; Em = [[EX[k][j] - EX[k][0] for k in range(3)] for j in (1, 2, 3)]; det = lambda M: M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1]) - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0]) + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]); d_ = det(Em)
aj = [[(Em[(j + 1) % 3][(i + 1) % 3] * Em[(j + 2) % 3][(i + 2) % 3] - Em[(j + 1) % 3][(i + 2) % 3] * Em[(j + 2) % 3][(i + 1) % 3]) for j in range(3)] for i in range(3)]; g = abs(d_)
for r in aj:
    for v in r: g = gcd(g, v)
DL = abs(d_) // g; Nm = [[v * (1 if d_ > 0 else -1) // g for v in r] for r in aj]
def bound(q): c = (q[0] + q[1] + q[2], q[1] + q[2], q[2]); return [low[a] if c[a] > 0 else up[a] for a in range(3) for _ in range(abs(c[a]))]
def follows(b, ix):
    p = q = 1; e = [0, 0, 0]
    for i in ix: h = FF[i]; p *= h[0]; q *= h[1]; e = [x + y for x, y in zip(e, h[2])]
    return tuple(e) == tuple(b[2]) and b[0] * q <= p * b[1]
bds = []
for a in range(3): bds += [(RL[a] ** DL, U ** DL, tuple(Nm[a])), (U ** DL, RH[a] ** DL, neg(Nm[a]))]
cb = [bound(b[2]) for b in bds]; assert all(follows(b, c) for b, c in zip(bds, cb)), 'root box'
AD = {i: addr[i] for i in range(n)}; O = []
def cover(I, dep, lo, hi):
    if not I: O.append((lo, hi)); return ('lf', 1048576 + len(O) - 1)
    if len(I) == 1 and len(PC[I[0]]['cuts']) == dep:
        i = I[0]; assert all(LO[i][k] <= lo[k] and hi[k] <= HI[i][k] for k in range(3)), nm[i]; return ('lf', AD[i])
    k, m = PC[I[0]]['cuts'][dep][:2]; v = I_(m); assert all(PC[i]['cuts'][dep][:2] == (k, m) for i in I); h2, l2 = list(hi), list(lo); h2[k] = v; l2[k] = v; s = [[i for i in I if PC[i]['cuts'][dep][2] == e] for e in (0, 1)]; return ('nd', k, v, cover(s[0], dep + 1, lo, h2), cover(s[1], dep + 1, l2, hi))
tr = cover(list(range(n)), 0, RL, RH); z = lambda v: 'Int.ofNat (nat_lit %d)' % v; v3 = lambda v: '(%s, %s, %s)' % tuple(z(x) for x in v); size = lambda t: 1 if t[0] == 'lf' else size(t[3]) + size(t[4]); defs = []
txt = lambda t: '.lf (nat_lit %d)' % t[1] if t[0] == 'lf' else '.nd (nat_lit %d) (%s) (%s) (%s)' % (t[1], z(t[2]), txt(t[3]), txt(t[4]))
def top(t):
    if size(t) <= 48: defs.append(txt(t)); return 'tr%d' % (len(defs) - 1)
    a = top(t[3]); b = top(t[4]); return '.nd (nat_lit %d) (%s) (%s) (%s)' % (t[1], z(t[2]), a, b)
tp = top(tr); hs = lambda h: '⟨nat_lit %d, nat_lit %d, (%d, %d, %d)⟩' % (h[0], h[1], *h[2]); ll = lambda c: '[%s]' % ', '.join('[%s]' % ', '.join(map(str, x)) for x in c)
L = ['import FWSG.UZ.Uq' + ID] + hd + ['/-! # FWSG.UZ.Vq%s (famsWrapB1, generated by py/fwb1_unionQ_v3.py): the cell c%d%d%d lies in the masses of both zeros of %s and %d open boxes -/' % (ID, *IJK, H['tree'], len(O)), '', 'namespace ' + ns, '', op + ' Set', '', 'noncomputable section', '', '/-- the cell c%d%d%d of the grid 251/125%s -/' % (*IJK, ', widened by %d / 2048' % mg if mg else ', exactly'), 'def A : List Hs := [%s]' % ', '.join(hs(h) for h in A), 'def O : List (FWSG.Tree.V3 × FWSG.Tree.V3) := [%s]' % ', '.join('(%s, %s)' % (v3(l), v3(h)) for l, h in O), '']
L += ['def tr%d : FWSG.Tree.Tr := %s' % (i, s) for i, s in enumerate(defs)] + ['/-- the cuts -/', 'def tr : FWSG.Tree.Tr := ' + tp, '', '/-- **the cell lies in the masses of the record and the open boxes** -/', 'theorem cov : Rg A ⊆ M ∪ ⋃ b ∈ O, OB FWSG.%s.C b :=' % CH, '  coverQ (C := FWSG.%s.C) (D := []) (lo := %s) (hi := %s) (cb := %s) (cd := []) (tr := tr)' % (CH, v3(RL), v3(RH), ll(cb)), '    fit (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)', '']
if not O: L += ['/-- **both zeros over exactly the cell** -/', 'theorem cell : RecK Kd KA (Rg A) (Zs ∩ Prod.fst ⁻¹\' Rg A) := cellQ rq cov', '']
L += ['end', '', 'end ' + ns, '', '#print axioms %s.cov' % ns] + ([] if O else ['#print axioms %s.cell' % ns]) + ['']; open(F + 'UZ/Vq%s.lean' % ID, 'w').write('\n'.join(L)); mods.append(('FWSG.UZ.Vq' + ID, 17))
open(OUT + '/build_unionQ.txt', 'w').write(''.join('%s\t%d\n' % m for m in mods)); s = '%s %s zero %s: %d pieces, %d joins (%d with another J), smallest room %.3f, faces not joined directly %d, helpers %d, joins with them %d, open boxes %d, modules %d, %.0f s' % (ID, H['tree'], H.get('zero', '-'), n, len(JN), sum(r[6] is not None for r in JN), min([r[0] for r in JN], default=0), len(bad), len(HLP), len(JH), len(O), len(mods), time.time() - t0); open(OUT + '/SUMMARY_unionQ.txt', 'w').write(s + '\n'); print(s)
