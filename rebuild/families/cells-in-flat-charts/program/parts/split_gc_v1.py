# the module Gc<ID> of a flat part holds one definition a piece (namespace PQ) and one a box (namespace PL): 1 to 13 minutes in one process.
# they import all Gp), SIZE definitions each, built beside each other; Gc imports them and stays the name that the later modules import.
# Stages of LIST: Gp at the old stage s of Gc, Gl at s + 1, Gc at s + 2, everything behind Gc two later. No statement changes.  Exit 3: text not as expected, nothing written.
import sys, re, os
SRC, ID, LIST, LIB = sys.argv[1:5]; SIZE = int(sys.argv[5]) if len(sys.argv) > 5 else 400; Z = '%s/%s/' % (SRC, LIB); G = Z + 'Gc%s.lean' % ID; L = open(G).read().split('\n'); gn = '%s.Gc%s' % (LIB, ID)
if any(l.startswith('import %s.Gp%s' % (LIB, ID)) for l in L): print('split_gc', ID, 'done before'); sys.exit(0)
def bad(w): print('split_gc', ID, 'text not as expected:', w); sys.exit(3)
im = [l for l in L if l.startswith('import ')]; op = [l for l in L if l.startswith('open ')]; ns = [i for i, l in enumerate(L) if l.startswith('namespace ')]; en = [i for i, l in enumerate(L) if l.startswith('end ')]
if len(ns) != 2 or len(en) != 2 or [L[i] for i in ns] != ['namespace %s.PQ' % LIB, 'namespace %s.PL' % LIB] or len(set(op)) != 1 or len(op) != 2: bad('namespaces')
D = [[i for i in range(ns[k], en[k]) if L[i].startswith('def ')] for k in (0, 1)]; rest = [l for i, l in enumerate(L) if l and not l.startswith(('import ', 'open ', 'namespace ', 'end', 'def ', 'set_option ', '/-!', 'noncomputable section'))]
if rest: bad('other lines ' + rest[0][:60])
if len(D[0]) + len(D[1]) < 2 * SIZE: print('split_gc', ID, 'only', len(D[0]) + len(D[1]), 'definitions, left as it is'); sys.exit(0)
if any(re.search(r'\bP[LQ]\.', L[i]) for i in D[0]) or any('PL.' in L[i] for i in D[1]): bad('a definition uses another one')
R = [l.rstrip('\n').split('\t') for l in open(LIST) if l.strip()]; st = {m[0]: int(m[1]) for m in R}
if gn not in st or [m for m in st if st[m] == st[gn] and m != gn]: bad('stages')
s = st[gn]; so = [l for l in L if l.startswith('set_option ')]; new = []
def put(m, imp, sp, ds, what): new.append(m); open(Z + m + '.lean', 'w').write('\n'.join(imp + [''] + so + ['', '/-! # %s.%s (split_gc_v1.py of c31zbk1): %s of Gc%s -/' % (LIB, m, what, ID), '', 'namespace %s.%s' % (LIB, sp), '', op[0], '', 'noncomputable section', ''] + [L[i] for i in ds] + ['', 'end', '', 'end %s.%s' % (LIB, sp), '']))
gp = []; gl = []
for g in range(0, len(D[0]), SIZE): m = 'Gp%sB%02d' % (ID, g // SIZE); gp.append(m); put(m, im, 'PQ', D[0][g:g + SIZE], 'pieces %d to %d' % (g, min(g + SIZE, len(D[0])) - 1))
for g in range(0, len(D[1]), SIZE): m = 'Gl%sB%02d' % (ID, g // SIZE); gl.append(m); put(m, ['import %s.%s' % (LIB, x) for x in gp], 'PL', D[1][g:g + SIZE], 'end boxes %d to %d' % (g, min(g + SIZE, len(D[1])) - 1))
doc = [l for l in L if l.startswith('/-!')]; open(G + '.new', 'w').write('\n'.join(['import %s.%s' % (LIB, x) for x in gp + gl] + ['', doc[0] if doc else '', ''])); os.replace(G + '.new', G)
out = ['%s.%s\t%d' % (LIB, x, s) for x in gp] + ['%s.%s\t%d' % (LIB, x, s + 1) for x in gl]
for m in R: out.append('\t'.join([m[0], str(int(m[1]) + 2 if int(m[1]) >= s else int(m[1]))] + m[2:]))
open(LIST + '.new', 'w').write('\n'.join(out) + '\n'); os.replace(LIST + '.new', LIST); print('split_gc', ID, len(D[0]), 'pieces in', len(gp), 'and', len(D[1]), 'boxes in', len(gl), 'modules, stages', s, s + 1, 'Gc now', s + 2)
