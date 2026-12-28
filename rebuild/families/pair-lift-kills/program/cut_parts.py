"""cut_parts.py TEXT MODULE OUTDIR KB: cuts ONE long proof of writer_c into parts and a small top.
The text consists of a definition, lemmas `theorem q<i> .. := by pk_fast` and the end theorem `kill`. The lemmas go, word for word, into the modules MODULE + P01, P02, .., at most KB thousand characters of lemmas each;
the rest of the text imports the parts and stands in TEXT.top. When every lemma names its tree of boxes and the end theorem names the same tree, the part defines the tree (qt<i>) and both name it, which keeps the top small.
Prints the names of the parts, one a line; prints and writes nothing when the text has another form or gives fewer than two parts."""
import sys, os, re
F, M, S, KB = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]); L = open(F).read().split('\n'); ns = [i for i, l in enumerate(L) if l.startswith('namespace ')]
if len(ns) != 1: sys.exit()
X = L[ns[0]].split()[1]; q = [i for i, l in enumerate(L) if re.match(r'theorem q\d+ ', l)]; k = [i for i, l in enumerate(L) if l.startswith('theorem kill ')]
if len(q) < 2 or len(k) != 1 or q[-1] > k[0]: sys.exit()
end = k[0]
while end > q[-1] + 1 and (not L[end - 1].strip() or L[end - 1].startswith('/--')): end -= 1
B = [L[a:b] for a, b in zip(q, q[1:] + [end])]
for b in B:
    t = '\n'.join(b); n = b[0].split()[1]
    if any(re.match(r'(theorem|def|noncomputable|lemma|private|instance|abbrev|end|namespace|section|open|set_option|#)', l) for l in b[1:]) or not t.rstrip().endswith('by pk_fast'): sys.exit()
    if re.search(r'\bq\d+\b', t.replace('theorem ' + n + ' ', '', 1)) or re.search(r'(?<![\w.])D(?![\w.])', t): sys.exit()
E = '\n'.join(L[end:]); T = {}; C = []
for b in B:   # small top
    m = re.match(r'(theorem q(\d+) : NPH2Z\.PKS\.chkPK .*? \(NKDCore\.PKA\.cL (?:true|false)\) )(\(.*\))$', b[0])
    if not m or len(b) < 2 or E.count(m.group(3)) != 1: T = {}; break
    n = 'qt' + m.group(2); T[n] = m.group(3); C.append(['def %s : NPH2Z.PKS.PKT := %s' % (n, m.group(3)), m.group(1) + n] + b[1:])
if T and not re.search(r'(?<![\w.])qt\d+(?![\w.])', E):
    for n, t in sorted(T.items(), key=lambda x: -len(x[1])):
        if E.count(t) != 1: T = {}; break   # one tree inside another
        E = E.replace(t, n)
if T: B = C
else: E = '\n'.join(L[end:])
G = [[]]; z = 0
for b in B:
    n = sum(map(len, b))
    if G[-1] and z + n > KB * 1000: G.append([]); z = 0
    G[-1].append(b); z += n
if len(G) < 2: sys.exit()
im = [l for l in L[:ns[0]] if l.startswith('import ')]; op = [l for l in L[ns[0]:q[0]] if l.startswith('open ')]; names = []
nm = lambda b: next(l for l in b if l.startswith('theorem ')).split()[1]
for i, g in enumerate(G, 1):
    m = '%sP%02d' % (M, i); names.append(m); p = os.path.join(S, m.replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(p), exist_ok=True); last = nm(g[-1])
    open(p, 'w').write('\n'.join(im) + '\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n/-! %s: lemmas %s to %s of %s, word for word but for the names qt<i> of the trees (zcJ2p1, pk_split_nr_v2.py). -/\n\nnamespace %s\n\n' % (m, nm(g[0]), last, X, X) + '\n'.join(op) + '\n\n' + '\n'.join('\n'.join(b).rstrip() + '\n' for b in g) + '\nend %s\n\n#print axioms %s.%s\n' % (X, X, last))
i0 = max(i for i, l in enumerate(L[:ns[0]]) if l.startswith('import ')) + 1
open(F + '.top', 'w').write('\n'.join(L[:i0] + ['import ' + m for m in names] + L[i0:q[0]]) + '\n' + E); print('\n'.join(names))
