#!/usr/bin/env python3
"""the cover module Vq<ID> of the three-zero kit (or V<ID>) with the fast test CVN.X.coverQN in place of FWSG.X.coverQ: reads A, D, the tree, lo and hi out of the text and the exponents of the chart out of the cell file,
finds for every box outside the half-spaces that shut it out, takes a small list W of them (the most used one first), checks the whole tree once more in whole numbers, and writes the same module with `import CVN.CoverV1`, `def W`, and the new call. Prints one line."""
import sys, re, gzip, pickle, collections, time
sys.set_int_max_str_digits(0); sys.setrecursionlimit(1000000); t0 = time.time()
SRC, CELL, OUT = sys.argv[1:4]; s = open(SRC).read(); d = pickle.load(gzip.open(CELL)); EX = [list(map(int, r)) for r in d['EX']]; E = [[EX[k][j] - EX[k][0] for k in range(3)] for j in (1, 2, 3)]; U = 1 << 64
assert 'coverQN' not in s, 'has the fast form already'
def hsl(nm):
    m = re.search(r'\ndef %s : List Hs := \[(.*?)\]\n' % nm, s, re.S); return [(int(a), int(b), (int(x), int(y), int(z))) for a, b, x, y, z in re.findall(r'⟨nat_lit (\d+), nat_lit (\d+), \((-?\d+), (-?\d+), (-?\d+)\)⟩', m.group(1))]
SRT = [(1, 1, (1, 0, 0)), (1, 1, (-1, 1, 0)), (1, 1, (0, -1, 1))]; F = SRT + hsl('A') + hsl('D'); ex = lambda n: tuple(sum(n[j] * E[j][k] for j in range(3)) for k in range(3)); W = [(p, q, ex(n)) for p, q, n in F]
# the tree: .no | .lf (nat_lit i) | .nd (nat_lit a) (Int.ofNat (nat_lit v)) (l) (r) | (tr<i>)
def parse(t):
    tk = re.findall(r'\(|\)|\.no|\.lf|\.nd|tr\d+|nat_lit \d+|Int\.ofNat', t); i = 0
    def node():
        nonlocal i
        while tk[i] == '(': i += 1
        x = tk[i]; i += 1
        if x == '.no': return '.no'
        if x == '.lf':
            while not tk[i].startswith('nat_lit'): i += 1
            v = int(tk[i][8:]); i += 1; return ('lf', v)
        if x == '.nd':
            while not tk[i].startswith('nat_lit'): i += 1
            a = int(tk[i][8:]); i += 1
            while not tk[i].startswith('nat_lit'): i += 1
            v = int(tk[i][8:]); i += 1
            while tk[i] == ')': i += 1
            l = node()
            while tk[i] == ')': i += 1
            r = node(); return ('nd', a, v, l, r)
        assert x.startswith('tr'), x; return ('tr', int(x[2:]))
    return node()
TR = {int(m.group(1)): m.group(2) for m in re.finditer(r'\ndef tr(\d+) : FWSG\.Tree\.Tr := (.*)', s)}; P = {i: parse(t) for i, t in TR.items()}; root = parse(re.search(r'\ndef tr : FWSG\.Tree\.Tr := (.*)', s).group(1))
m = re.search(r'\(lo := \((.*?)\)\) \(hi := \((.*?)\)\)\n', s); g = lambda t: tuple(int(v) for v in re.findall(r'nat_lit (\d+)', t)); lo, hi = g(m.group(1) + ')'), g(m.group(2) + ')'); assert len(lo) == len(hi) == 3
PW = {}
def pw(b, e):
    k = (b, e)
    if k not in PW:
        if len(PW) > 400000: PW.clear()
        PW[k] = b ** e
    return PW[k]
upN = lambda e, l, h: pw(h, e) if e >= 0 else pw(U, -e)
upD = lambda e, l, h: pw(U, e) if e >= 0 else pw(l, -e)
out1 = lambda w, l, h: w[1] * upN(w[2][0], l[0], h[0]) * upN(w[2][1], l[1], h[1]) * upN(w[2][2], l[2], h[2]) < w[0] * upD(w[2][0], l[0], h[0]) * upD(w[2][1], l[1], h[1]) * upD(w[2][2], l[2], h[2])
NO = []; nn = 0
def walk(t, l, h):
    global nn
    st = [(t, l, h)]
    while st:
        t, l, h = st.pop()
        while t[0] == 'tr': t = P[t[1]]
        if t == '.no': assert min(l) > 0, 'zero'; NO.append((l, h)); continue
        if t[0] == 'lf': continue
        nn += 1; _, a, v, x, y = t; assert l[a] <= v <= h[a]; h2, l2 = list(h), list(l); h2[a] = v; l2[a] = v; st.append((y, tuple(l2), h)); st.append((x, l, tuple(h2)))
walk(root, lo, hi)
cost = [sum(abs(e) for e in w[2]) for w in W]; order = sorted(range(len(W)), key=lambda i: cost[i]); hit = collections.Counter(); left = NO
use = []   # greedy: cheap half-spaces first, each takes the boxes it shuts out
S = {}
for i in order:
    if not left: break
    k = [b for b in left if out1(W[i], *b)]
    if k: use.append((i, len(k))); K = set(map(id, k)); left = [b for b in left if id(b) not in K]
assert not left, '%d boxes that no half-space shuts out' % len(left)
use.sort(key=lambda t: -t[1] / (1 + cost[t[0]])); W2 = [W[i] for i, _ in use]
tst = sum(next(j for j, w in enumerate(W2) if out1(w, *b)) + 1 for b in NO)
new = re.sub(r'^import (FWSG\.UZ\.U\S+)\n', r'import \1\nimport CVN.CoverV1\n', s, count=1, flags=re.M); assert new != s
hs = lambda h: '⟨nat_lit %d, nat_lit %d, (%d, %d, %d)⟩' % (h[0], h[1], *h[2])
a = '/-- **the cell lies in the masses of the record and the open boxes** -/'; assert new.count(a) == 1
new = new.replace(a, '/-- the half-spaces, in the parameters of the chart, that shut out the boxes outside, the most used one first -/\ndef W : List Hs := [%s]\n\n' % ', '.join(hs(w) for w in W2) + a)
assert len(re.findall(r'  coverQ \(C := ', new)) == 1; new = new.replace('  coverQ (C := ', '  CVN.X.coverQN (W := W) (C := ')
b = '    fit ' + ' '.join(['(by decide +kernel)'] * 6) + '\n'; assert new.count(b) == 1; new = new.replace(b, '    fit ' + ' '.join(['(by decide +kernel)'] * 7) + '\n')
open(OUT, 'w').write(new); print('VQFAST', SRC.split('/')[-1], 'boxes outside', len(NO), 'cuts', nn, 'half-spaces', len(W), 'used', len(W2), 'largest exponent', max(max(abs(e) for e in w[2]) for w in W2), 'tests', tst, '%.0f s' % (time.time() - t0))
