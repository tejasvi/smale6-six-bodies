# the last module of a flat part (charts T: FWSW, S: FWSE) with the outside test in natural numbers and only the walls that decide a box, most used first.
# Reads A, D, the tree and the root box out of the text, computes with whole numbers (the same test as Lean) which walls exclude every outside leaf, orders them greedily, writes the block block_<LIB>.lean behind "noncomputable section" and
# changes only the last argument of coverQ. Exit 3: text not as expected, nothing written.
import sys, re, time
sys.setrecursionlimit(1000000); V, BD, OUT = sys.argv[1:4]; t0 = time.time(); S = open(V).read(); U = 1 << 64; VV = 1 << 128
m = re.search(r'coverQ \(C := (FWS[WE])\.([TS])(\d)(\d)(\d)\.C\)', S)
if not m: print('no coverQ line'); sys.exit(3)
LIB = m.group(1); FL = [int(m.group(k)) for k in (3, 4, 5)]; pl = FL + [({0, 1, 2, 3} - set(FL)).pop()]
hs = lambda s: [(int(a), int(b), (int(x), int(y), int(z))) for a, b, x, y, z in re.findall(r'⟨nat_lit (\d+), nat_lit (\d+), \((-?\d+), (-?\d+), (-?\d+)\)⟩', s)]
A = hs(re.search(r'^def A : List Hs := \[(.*)\]$', S, re.M).group(1)); D = hs(re.search(r'^def D : List Hs := \[(.*)\]$', S, re.M).group(1)); SR = [(1, 1, (1, 0, 0)), (1, 1, (-1, 1, 0)), (1, 1, (0, -1, 1))]
def toP(n):
    b = (-(n[0] + n[1] + n[2]), n[0], n[1], n[2]); e = [b[q] for q in pl]
    return (2 * (e[0] + e[1] + e[3]), 2 * (e[1] + e[2] + e[3]), e[3], 2 * (e[0] + e[2])) if LIB == 'FWSW' else (3 * e[0] + 2 * (e[1] + e[3]), e[1] + e[2] + e[3], e[3], 2 * (e[1] + e[2] + e[3]))
W = [(p, q, toP(n)) for p, q, n in SR + A + D]
upN = lambda e, lo, hi: hi ** e if e >= 0 else U ** -e
upD = lambda e, lo, hi: U ** e if e >= 0 else lo ** -e
def out1(w, lo, hi):
    p, q, e = w; x, y = q, p
    for k in range(3): x *= upN(e[k], lo[k], hi[k]); y *= upD(e[k], lo[k], hi[k])
    if LIB == 'FWSW': x *= upN(e[3], U - hi[0], U - lo[0]); y *= upD(e[3], U - hi[0], U - lo[0])
    else: x *= (VV + hi[0] ** 2) ** e[3] if e[3] >= 0 else VV ** -e[3]; y *= VV ** e[3] if e[3] >= 0 else (VV + lo[0] ** 2) ** -e[3]
    return x < y
T = {}; tok = re.compile(r'\.no|\.lf \(nat_lit \d+\)|\.nd|\(nat_lit \d+\)|\(Int\.ofNat \(nat_lit \d+\)\)|tr\d+|[()]')
def parse(s):
    L = tok.findall(s); L.reverse()
    def ex():
        t = L.pop()
        if t == '(': r = ex(); assert L.pop() == ')'; return r
        if t == '.no': return None
        if t.startswith('.lf'): return int(t.split()[-1][:-1])
        if t.startswith('tr'): return T[t]
        assert t == '.nd', t; a = int(re.search(r'\d+', L.pop()).group()); v = int(re.search(r'\d+', L.pop()).group()); l = ex(); r = ex(); return (a, v, l, r)
    r = ex(); assert not L; return r
for l in S.split('\n'):
    q = re.match(r'def (tr\d*) : FWSG\.Tree\.Tr := (.*)$', l)
    if q: T[q.group(1)] = parse(q.group(2))
v3 = lambda s: [int(x) for x in re.findall(r'nat_lit (\d+)', s)]
RLO = v3(re.search(r'\(lo := (\(.*?\)\))\) \(hi', S).group(1)); RHI = v3(re.search(r'\(hi := (\(.*?\)\))\)$', S, re.M).group(1)); assert len(RLO) == 3 and len(RHI) == 3
leaves = []
def walk(t, lo, hi):
    if t is None: leaves.append((lo, hi)); return
    if not isinstance(t, tuple): return
    a, v, l, r = t; h2, l2 = list(hi), list(lo); h2[a] = l2[a] = v; walk(l, lo, h2); walk(r, l2, hi)
walk(T['tr'], RLO, RHI); yes = [frozenset(k for k, w in enumerate(W) if out1(w, lo, hi)) for lo, hi in leaves]
if not all(yes) or not leaves: print('a leaf that no wall excludes, or no leaf', len(leaves)); sys.exit(3)
rest = list(yes); I = []; first = sum(min(s) + 1 for s in yes); now = 0
while rest:
    c = {}
    for s in rest:
        for k in s: c[k] = c.get(k, 0) + 1
    b = max(c, key=lambda k: (c[k], -k)); I.append(b); now += len(rest); rest = [s for s in rest if b not in s]
B = open('%s/block_%s.lean' % (BD, LIB)).read(); old = ' (by decide +kernel)' * 6
if S.count(old) != 1 or S.count('\nnoncomputable section\n') != 1: print('text not as expected'); sys.exit(3)
S = S.replace(old, ' (by decide +kernel)' * 5 + '\n    (cov_mono (outF_outM (I := [%s])) _ _ _ (by decide +kernel))' % ', '.join(map(str, I))).replace('\nnoncomputable section\n', '\nnoncomputable section\n\n' + B, 1)
if 'import FWSG.TreeG' not in S: S = 'import FWSG.TreeG\n' + S
open(OUT, 'w').write(S); print(LIB, 'walls', len(W), 'outside leaves', len(leaves), 'wall tests in the old order', first, 'now', now, 'order', I, '%.1f s' % (time.time() - t0))
