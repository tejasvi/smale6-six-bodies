"""cut_text.py IN.lean OUTDIR MODULE [W]: cuts ONE large module (a lift whose boxes are closed by fresh records) into parts and a small top.
A family = all declarations g<n>, g<n>_x, or one check q<n>. A g family that names no other g family is a leaf of the proof; the checks q<n> that it names go with it into the same part (leaves that share a check stay together). Parts MODULE + Q01 .., about W weight each (fresh record 10, check 3, tree 1). Everything else stays in the top MODULE, which imports the parts. No declaration is changed; the program stops if one is lost or doubled, or if a part names something that stands neither in it nor in the head."""
import sys, re, os
f, out, base = sys.argv[1:4]; WT = float(sys.argv[4]) if len(sys.argv) > 4 else 120.0
L = open(f).read().split('\n'); st = re.compile(r'^(theorem|noncomputable def|def|lemma|abbrev|instance) (\S+)'); i0 = next(i for i, l in enumerate(L) if st.match(l) or l.startswith('/-- the census data object')); i1 = max(i for i, l in enumerate(L) if l.startswith('end ')); head, tail = L[:i0], L[i1:]
decl, cur = [], None
for l in L[i0:i1]:
    if l.startswith('/--') or (st.match(l) and not (cur and cur[0] is None)):
        cur = [None, []]; decl.append(cur)
    m = st.match(l)
    if m and cur[0] is None: cur[0] = m[2]
    cur[1].append(l)
assert all(d[0] for d in decl), 'declaration without a name'
fam = lambda n: re.match(r'(g\d+)(_\w+)?$', n)[1] if re.match(r'g\d+(_\w+)?$', n) else n
F, order = {}, []
for i, (n, t) in enumerate(decl):
    k = fam(n)
    if k not in F: F[k] = []; order.append(k)
    F[k].append((i, n, t))
names = {n for n, _ in decl}; assert len(names) == len(decl), 'name twice'
tok = re.compile(r'(?<![\w.])([A-Za-z_][\w\']*)(?![\w])'); refs = {}
for k in order:
    s = set()
    for _, n, t in F[k]:
        for w in tok.findall('\n'.join(t)):
            if w in names and fam(w) != k: s.add(fam(w))
    refs[k] = s
isq = lambda k: re.match(r'q\d+$', k) is not None
qok = {k for k in order if isq(k) and not refs[k]}
leaf = [k for k in order if re.match(r'g\d+$', k) and refs[k] <= qok]; wt = lambda k: 10.0 if any(n.endswith('_hc') for _, n, _ in F[k]) else (3.0 if isq(k) else 1.0)
root = {k: k for k in leaf}
def find(x):
    while root[x] != x: root[x] = root[root[x]]; x = root[x]
    return x
own = {}
for k in leaf:
    for q in refs[k]:
        if q in own: root[find(k)] = find(own[q])
        else: own[q] = k
comp = {}
for k in leaf: comp.setdefault(find(k), []).append(k)
parts, acc, w = [], [], 0.0
for g in comp.values():
    g = sorted(set(g) | {q for k in g for q in refs[k]}, key=lambda k: F[k][0][0]); x = sum(map(wt, g))
    if acc and w + x > WT: parts.append(acc); acc, w = [], 0.0
    acc += g; w += x
if acc: parts.append(acc)
os.makedirs(out, exist_ok=True); j = base.split('.')[-1]; hi = max(i for i, l in enumerate(head) if l.startswith('import ')); ns = tail[0].split()[1]; n = 0; S = set()
for p, ks in enumerate(parts, 1):
    ds = sorted(d for k in ks for d in F[k]); assert all(refs[k] <= set(ks) for k in ks), 'part %d names something outside' % p; assert not (S & set(ks)), 'family twice'; S |= set(ks); n += len(ds)
    open('%s/%sQ%02d.lean' % (out, j, p), 'w').write('\n'.join(head + [l for _, _, t in ds for l in t] + ['end ' + ns, '', '#print axioms %s.%s' % (ns, ds[-1][1]), '']))
b = [l for m, t in decl if fam(m) not in S for l in t]; n += sum(fam(m) not in S for m, _ in decl); assert n == len(decl), 'lost %d of %d' % (len(decl) - n, len(decl))
open('%s/%s.lean' % (out, j), 'w').write('\n'.join(head[:hi + 1] + ['import %sQ%02d' % (base, p) for p in range(1, len(parts) + 1)] + head[hi + 1:] + b + tail))
print('declarations %d, families %d, leaf families %d (fresh %d), checks moved %d, parts %d, top %.2f MB of %.1f MB' % (len(decl), len(order), len(leaf), sum(wt(k) > 5 for k in leaf), sum(map(isq, S)), len(parts), os.path.getsize('%s/%s.lean' % (out, j)) / 1e6, os.path.getsize(f) / 1e6))
