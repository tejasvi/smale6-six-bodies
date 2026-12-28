#!/usr/bin/env python3
"""the cell of a tree of the maker lies in the masses of the record U<ID> and the open boxes (theorem FWSG.X.cover); module FWSG.UZ.V<ID> (stage 17):
A = half-spaces of the cell with a margin of 2^-11 (the maker's cell has 2^-10), D = products of them that show that the parts cut off by the maker's trimming lie outside, O = open boxes (and boxes with the kill T), tr = tree of cuts.
HALF (environment) = further half-spaces num/den,e1,e2,e3:.. (m^e at least num/den) of a tree over a cell and half-spaces.  Without open boxes also `cell`: the record over exactly this region.  Needs OUT/ADDR_<ID>.tsv of fwb1_union_v3.py.  The whole check of Lean (cov, outM, follows) is repeated here in whole numbers.
v2: when OUT/kill.txt says KA the record is RecXK Kd KA (coverK, cell_recK)."""
import sys, os, pickle, math, itertools
from math import gcd
sys.set_int_max_str_digits(0); sys.setrecursionlimit(100000)
LP, ID, OUT, SRC, LF = sys.argv[1:6]; Q = pickle.load(open(LP, 'rb')); EX = [list(map(int, r)) for r in Q['EX']]; CH = open(OUT + '/chart.txt').read().strip(); U = 1 << 64; IJK = [int(v) for v in Q['tree'][1:4]]
ADR = {l.split('\t')[0]: int(l.split('\t')[1]) for l in open(OUT + '/ADDR_%s.tsv' % ID)}; L_ = Q['leaves']; ncl = Q['ncl']; I = lambda x: int(math.ldexp(x, 64)); LO, HI = [I(v) for v in Q['LO']], [I(v) for v in Q['HI']]
# half-spaces (p, q, n): p <= q m^n; the region ends 1/MN_ beyond every wall that is not a wall of equal masses (environment MARG, 2048 = 2^-11 as always; covers with a rim of 2^-17: 1048576 = 2^-20;
MN_ = int(os.environ.get("MARG", "2048"))
SRT = [(1, 1, (1, 0, 0)), (1, 1, (-1, 1, 0)), (1, 1, (0, -1, 1))]; X = [(1, 0, 0), (-1, 1, 0), (0, -1, 1)]; neg = lambda n: tuple(-v for v in n)
red = lambda h: (h[0] // gcd(h[0], h[1]), h[1] // gcd(h[0], h[1]), h[2]); A = []; low = {}; up = {}
for a in range(3):
    if IJK[a]: low[a] = 3 + len(A); A.append(red((251 ** IJK[a] * MN_, 125 ** IJK[a] * (MN_ + 1), X[a])))
    else: low[a] = a
    up[a] = 3 + len(A); A.append(red((125 ** (IJK[a] + 1) * MN_, 251 ** (IJK[a] + 1) * (MN_ + 1), neg(X[a]))))
A.append(red((MN_, 264 * (MN_ + 1), (0, 0, -1))))
for h in filter(None, os.environ.get('HALF', '').split(':')):   # further half-spaces num/den,e1,e2,e3:
    r, e1, e2, e3 = h.split(','); a, b = (r.split('/') + ['1'])[:2]; A.append(red((int(a) * MN_, int(b) * (MN_ + 1), (int(e1), int(e2), int(e3)))))
F = SRT + A
def prod(ix):
    p = q = 1; n = [0, 0, 0]
    for i in ix: h = F[i]; p *= h[0]; q *= h[1]; n = [x + y for x, y in zip(n, h[2])]
    return p, q, tuple(n)
def follows(b, ix): a = prod(ix); return a[2] == b[2] and b[0] * a[1] <= a[0] * b[1]
# inverse exponents of the chart: E = columns bodies, rows parameters
E = [[EX[k][j] - EX[k][0] for k in range(3)] for j in (1, 2, 3)]; det = lambda M: M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1]) - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0]) + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
d = det(E); adj = [[(E[(j + 1) % 3][(i + 1) % 3] * E[(j + 2) % 3][(i + 2) % 3] - E[(j + 1) % 3][(i + 2) % 3] * E[(j + 2) % 3][(i + 1) % 3]) for j in range(3)] for i in range(3)]; g = abs(d)
for r in adj:
    for v in r: g = gcd(g, v)
DL = abs(d) // g; N = [[v * (1 if d > 0 else -1) // g for v in r] for r in adj]; assert all(sum(E[i][k] * N[k][j] for k in range(3)) == (DL if i == j else 0) for i in range(3) for j in range(3))
ex = lambda n: tuple(sum(n[j] * E[j][k] for j in range(3)) for k in range(3))
def bound(n):   # indices whose product is the best lower bound of m^n on the cell without the bound of m3
    c = (n[0] + n[1] + n[2], n[1] + n[2], n[2]); return [low[a] if c[a] > 0 else up[a] for a in range(3) for _ in range(abs(c[a]))]
bds = []
for k in range(3): bds += [((LO[k]) ** DL, U ** DL, tuple(N[k])), (U ** DL, HI[k] ** DL, neg(N[k]))]
cb = [bound(b[2]) for b in bds]; assert all(follows(b, c) for b, c in zip(bds, cb)), 'root box'
# candidates: single half-spaces, pairs with one axis cancelled, triples with two axes cancelled
nf = [ex(h[2]) for h in F]; cand = [[i] for i in range(len(F))]
for i, j in itertools.combinations(range(len(F)), 2):
    for k in range(3):
        x, y = nf[i][k], nf[j][k]
        if x * y < 0: g = gcd(x, y); cand.append([i] * (abs(y) // g) + [j] * (abs(x) // g))
for t in itertools.combinations(range(len(F)), 3):
    for k in range(3):
        a, b = [v for v in range(3) if v != k]; u, v = [nf[i][a] for i in t], [nf[i][b] for i in t]; w = [u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0]]
        if all(x < 0 for x in w): w = [-x for x in w]
        if all(x > 0 for x in w): g = gcd(gcd(w[0], w[1]), w[2]); cand.append([i for i, m in zip(t, w) for _ in range(m // g)])
HP = []; seen = set()
def products(lim):   # first products of up to 40 half-spaces, as always (every text stays as it was); only when a box is not excluded by them (a corner where slanted walls meet needs 45 to 88 factors:
    HP.clear(); seen.clear()
    for c in cand:
        if len(c) > lim: continue
        p, q, n = prod(c)
        if n == (0, 0, 0) or (n, p, q) in seen: continue
        seen.add((n, p, q)); HP.append((c, (p, q, ex(n)), math.log(p) - math.log(q)))
products(40)
def upN(e, lo, hi): return hi ** e if e >= 0 else U ** -e
def upD(e, lo, hi): return U ** e if e >= 0 else lo ** -e
def out1(w, lo, hi): p, q, e = w; return q * upN(e[0], lo[0], hi[0]) * upN(e[1], lo[1], hi[1]) * upN(e[2], lo[2], hi[2]) < p * upD(e[0], lo[0], hi[0]) * upD(e[1], lo[1], hi[1]) * upD(e[2], lo[2], hi[2])
used = {}; stat = dict(no=0, split=0, lf=0, op=0, nd=0)
lg = lambda v: math.log(v) - 64 * math.log(2)
def exclude(lo, hi, dep=0):
    a, b = [lg(v) for v in lo], [lg(v) for v in hi]; best = None
    for m, (c, w, r) in enumerate(HP):
        s = r - sum(e * (y if e > 0 else x) for e, x, y in zip(w[2], a, b))
        s /= sum(abs(e) for e in w[2])
        if s > 1e-10 and (best is None or (m < len(F) or m in used, s) > best[0]): best = ((m < len(F) or m in used, s), m)
    if best is not None and out1(HP[best[1]][1], lo, hi): used[best[1]] = used.get(best[1], 0) + 1; stat['no'] += 1; return '.no'
    if dep >= 48 or stat['split'] > 40000: raise SystemExit('region not excluded %s %s' % ([v / U for v in lo], [v / U for v in hi]))
    k = max(range(3), key=lambda k: b[k] - a[k]); v = (lo[k] + hi[k]) // 2; stat['split'] += 1; h2, l2 = list(hi), list(lo); h2[k] = v; l2[k] = v; return ('nd', k, v, exclude(lo, h2, dep + 1), exclude(l2, hi, dep + 1))
O = []
def leaf(i, lo, hi):
    r = L_[i]; nm = '%sn%d' % (ID, i)
    if i < ncl and nm in ADR: l, h = [int(c) - int(w) for c, w in zip(r['ci'], r['hi_'])], [int(c) + int(w) for c, w in zip(r['ci'], r['hi_'])]; t = ('lf', ADR[nm]); stat['lf'] += 1
    else: l, h = [I(v) for v in r['lo']], [I(v) for v in r['hi']]; t = ('lf', 1048576 + len(O)); O.append((l, h)); stat['op'] += 1
    def go(k, lo, hi):
        if k == 3: return t
        if lo[k] < l[k]:
            h2 = list(hi); h2[k] = l[k]; l2 = list(lo); l2[k] = l[k]; return ('nd', k, l[k], exclude(lo, h2), go(k, l2, hi))
        if h[k] < hi[k]:
            h2 = list(hi); h2[k] = h[k]; l2 = list(lo); l2[k] = h[k]; return ('nd', k, h[k], go(k, lo, h2), exclude(l2, hi))
        return go(k + 1, lo, hi)
    return go(0, lo, hi)
def build(ids, dep, lo, hi):
    if len(ids) == 1 and len(L_[ids[0]]['key']) == dep: return leaf(ids[0], lo, hi)
    k, m = L_[ids[0]]['key'][dep][:2]; v = I(m); assert all(L_[i]['key'][dep][:2] == (k, m) or tuple(L_[i]['key'][dep][:2]) == (k, m) for i in ids); s = [[i for i in ids if L_[i]['key'][dep][2] == e] for e in (0, 1)]; h2, l2 = list(hi), list(lo); h2[k] = v; l2[k] = v; stat['nd'] += 1
    if not lo[k] <= v <= hi[k]: raise SystemExit('cut outside')
    return ('nd', k, v, build(s[0], dep + 1, lo, h2) if s[0] else exclude(lo, h2), build(s[1], dep + 1, l2, hi) if s[1] else exclude(l2, hi))
try: tr = build(list(range(len(L_))), 0, LO, HI)
except SystemExit as e40:
    if 'region not excluded' not in str(e40): raise
    print('once more with products of up to 400 half-spaces: ' + str(e40)[:160]); products(400); used.clear(); O.clear(); stat.update(no=0, split=0, lf=0, op=0, nd=0); tr = build(list(range(len(L_))), 0, LO, HI)
D = sorted((m for m in used if m >= len(F)), key=lambda m: -used[m]); W = [(p, q, ex(n)) for p, q, n in F] + [HP[m][1] for m in D]
# the check once more, as in Lean
BX = {}
for i in range(ncl):
    r = L_[i]; nm = '%sn%d' % (ID, i)
    if nm in ADR: BX[ADR[nm]] = ([int(c) - int(w) for c, w in zip(r['ci'], r['hi_'])], [int(c) + int(w) for c, w in zip(r['ci'], r['hi_'])])
for m, b in enumerate(O): BX[1048576 + m] = b
def cov(t, lo, hi):
    if t == '.no': return min(lo) > 0 and any(out1(w, lo, hi) for w in W)
    if t[0] == 'lf': l, h = BX[t[1]]; return all(l[k] <= lo[k] and hi[k] <= h[k] for k in range(3))
    _, k, v, x, y = t; h2, l2 = list(hi), list(lo); h2[k] = v; l2[k] = v; return lo[k] <= v <= hi[k] and cov(x, lo, h2) and cov(y, l2, hi)
assert cov(tr, LO, HI), 'the check fails'; assert all((l[k] + h[k]) % 2 == 0 for l, h in O for k in range(3)), 'odd ends'
def size(t): return 1 if t == '.no' or t[0] == 'lf' else size(t[3]) + size(t[4])
defs = []; z = lambda v: 'Int.ofNat (nat_lit %d)' % v; v3 = lambda v: '(%s, %s, %s)' % tuple(z(x) for x in v)
def txt(t): return '.no' if t == '.no' else '.lf (nat_lit %d)' % t[1] if t[0] == 'lf' else '.nd (nat_lit %d) (%s) (%s) (%s)' % (t[1], z(t[2]), txt(t[3]), txt(t[4]))
def top(t):
    if size(t) <= 48: defs.append(txt(t)); return 'tr%d' % (len(defs) - 1)
    a = top(t[3]); b = top(t[4]); return '.nd (nat_lit %d) (%s) (%s) (%s)' % (t[1], z(t[2]), a, b)
KA = os.path.exists(OUT + '/kill.txt') and open(OUT + '/kill.txt').read().strip() in ('KA', 'KX'); KL = 'C31K.KAX' if KA and open(OUT + '/kill.txt').read().strip() == 'KX' else 'KA'; tp = top(tr); hs = lambda h: '⟨nat_lit %d, nat_lit %d, (%d, %d, %d)⟩' % (h[0], h[1], *h[2]); ll = lambda c: '[%s]' % ', '.join('[%s]' % ', '.join(map(str, x)) for x in c); ns = 'FWSG.UZ.' + ID
M = ['import FWSG.UZ.U' + ID, '', 'set_option autoImplicit false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', '', '/-! # FWSG.UZ.V%s (famsWrapB1, generated by py/fwb1_cover_v2.py): the cell c%d%d%d lies in the masses of the record of %s and its %d open boxes -/' % (ID, *IJK, Q['tree'], len(O)), '', 'namespace ' + ns, '', 'open FWSG FWSG.Z FWSG.K FWSG.X Set', '', 'noncomputable section', '',
     '/-- the cell c%d%d%d of the grid 251/125 with a margin of 2^-11, and m3 at most 264 (1 + 2^-11)%s -/' % (*IJK, ', and the half-spaces ' + os.environ['HALF'] if os.environ.get('HALF') else ''), 'def A : List Hs := [%s]' % ', '.join(hs(h) for h in A), '/-- products of half-spaces of the cell -/', 'def D : List Hs := [%s]' % ', '.join(hs((lambda p: p)(prod(HP[m][0]))) for m in D), '/-- the open boxes, in units 2^-64 -/', 'def O : List (FWSG.Tree.V3 × FWSG.Tree.V3) := [%s]' % ', '.join('(%s, %s)' % (v3(l), v3(h)) for l, h in O), '']
M += ['def tr%d : FWSG.Tree.Tr := %s' % (i, s) for i, s in enumerate(defs)] + ['/-- the cuts -/', 'def tr : FWSG.Tree.Tr := ' + tp, '', '/-- **the cell lies in the masses of the record and the open boxes** -/', 'theorem cov : Rg A ⊆ M ∪ ⋃ b ∈ O, OB FWSG.%s.C b :=' % CH, '  cover%s (C := FWSG.%s.C) (D := D) (lo := %s) (hi := %s)' % ('K' if KA else '', CH, v3(LO), v3(HI)), '    (cb := %s)' % ll(cb), '    (cd := %s) (tr := tr)' % ll([HP[m][0] for m in D]),
      '    fit (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)', '']
if not O: M += ['/-- **the record over exactly the cell** -/', ('theorem cell : RecXK Kd %s (Rg A) (Zs ∩ Prod.fst ⁻¹\' Rg A) := cell_recK rx cov' % KL if KA else 'theorem cell : RecX Kd (Rg A) (Zs ∩ Prod.fst ⁻¹\' Rg A) := cell_rec rx cov'), '']
M += ['end', '', 'end ' + ns, '', '#print axioms %s.cov' % ns] + ([] if O else ['#print axioms %s.cell' % ns]) + ['']
os.makedirs(SRC + '/FWSG/UZ', exist_ok=True); open('%s/FWSG/UZ/V%s.lean' % (SRC, ID), 'w').write('\n'.join(M)); open(LF, 'a').write('FWSG.UZ.V%s\t17\n' % ID)
print(ID, 'cover: leaves', stat['lf'], 'open', len(O), 'cuts of the maker', stat['nd'], 'outside parts', stat['no'], 'cut again', stat['split'], 'half-spaces', len(A), 'products', len(D), 'largest product', max([len(HP[m][0]) for m in D], default=0), 'Delta', DL)
