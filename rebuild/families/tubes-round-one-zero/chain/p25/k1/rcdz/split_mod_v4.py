import sys, re, os
src, out, N = sys.argv[1], sys.argv[2], int(sys.argv[3]); t = open(src).read().split('\n'); pk = os.path.basename(os.path.dirname(os.path.abspath(src))); M = os.path.basename(src)[:-5]
i0 = next(i for i, l in enumerate(t) if l.startswith('namespace ')); i1 = next(i for i in range(i0, len(t)) if t[i].startswith('open ')) + 1; assert sum(l.startswith('namespace ') for l in t) == 1, 'one lift a module only'
end = next(i for i in range(len(t) - 1, 0, -1) if t[i].startswith('end ')); imp = [l for l in t[:i0] if l.startswith('import ')]; pre = [l for l in t[:i0] if not l.startswith('import ')]; ns = t[i0:i1]
DEF = re.compile(r'(?:noncomputable def|theorem) ([A-Za-z0-9_]+)'); B = []; cur = []
for l in t[i1:end]:
    m = DEF.match(l)
    if (m or l.startswith(('set_option ', '/--'))) and cur and any(DEF.match(x) for x in cur): B.append(cur); cur = []
    cur.append(l)
if any(x.strip() for x in cur): B.append(cur)
nm = lambda b: next(DEF.match(x).group(1) for x in b if DEF.match(x)); own = {nm(b)[:-3] for b in B if re.fullmatch(r'[a-z]\d+_pc', nm(b))}; P = {}; base, cheap, fin = [], [], []
for b in B:
    n = nm(b); k = re.match(r'([a-z]\d+)(?:_|$)', n)
    if n.startswith('cen_'): base.append(b)
    elif k and k[1] in own: P.setdefault(k[1], []).append(b)
    elif k or re.fullmatch(r'c\d+(?:_b\d+)?', n): cheap.append(b)
    else: fin.append(b)
assert [nm(b) for b in fin][-2:] == ['hT', 'kill'], [nm(b) for b in fin][-3:]; assert sum(len(x) + 1 for b in fin for x in b) < 300000, 'join too large: %s' % [nm(b) for b in fin][:5]; keys = list(P); N = max(1, min(N, len(keys)))
size = {k: sum(len(x) + 1 for b in P[k] for x in b) for k in keys}; G = [[] for _ in range(N)]; load = [0] * N
for k in sorted(keys, key=lambda k: -size[k]): j = min(range(N), key=lambda j: (load[j], j)); G[j].append(k); load[j] += size[k]
for g in G: g.sort(key=keys.index)
os.makedirs(out + '/' + pk, exist_ok=True); L = []
loc = [i for i, l in enumerate(pre) if l.startswith('open Lean Elab Term in')]; plain = pre[:loc[0]] if loc else pre
def w(name, im, body, p=plain): open('%s/%s/%s.lean' % (out, pk, name), 'w').write('\n'.join(im + p + ns + [''] + [x for b in body for x in b] + ['', t[end], ''] )); L.append(name)
w(M + 'B', imp, base); parts = []
for i, g in enumerate(G):
    if g: parts.append('%sP%02d' % (M, i + 1)); w(parts[-1], ['import %s.%sB' % (pk, M)], [b for k in g for b in P[k]])
if cheap: parts.append(M + 'C'); w(M + 'C', ['import %s.%sB' % (pk, M)], cheap)
w(M, ['import %s.%s' % (pk, x) for x in parts], fin, pre); tail = [l for l in t[end + 1:] if l.strip()]
if tail: open('%s/%s/%s.lean' % (out, pk, M), 'a').write('\n'.join(tail) + '\n')
def cmds(lines):
    i0_ = next(i for i, l in enumerate(lines) if l.startswith('namespace ')); i1_ = next(i for i in range(i0_, len(lines)) if lines[i].startswith('open ')) + 1; e_ = next(i for i in range(len(lines) - 1, 0, -1) if lines[i].startswith('end '))
    return [x for x in lines[i1_:e_]]
inn = [x for x in cmds(t) if x.strip()]; outl = []
for name in L: outl += [x for x in cmds(open('%s/%s/%s.lean' % (out, pk, name)).read().split('\n')) if x.strip()]
names_in = sorted(DEF.match(x).group(1) for x in inn if DEF.match(x)); names_out = sorted(DEF.match(x).group(1) for x in outl if DEF.match(x))
if names_in != names_out or sorted(inn) != sorted(outl) or len(set(names_out)) != len(names_out): sys.exit('CUT CHECK FAILED %s: names in %d out %d' % (src, len(names_in), len(names_out)))
print('LEVEL1', M + 'B'); print('LEVEL2', ' '.join(parts)); print('LEVEL3', M); print('pieces with own certificate', len(keys), 'parts', len(parts), 'loads', ' '.join(str(x) for x in load), 'commands', len(B), 'cut check ok')
