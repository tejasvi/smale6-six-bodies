# the tree module T of a flat part (UZ/Tq<ID>.lean) spends most of its time reading the definitions t0, t1, .. of its box tree (6 to 17 MB of numbers).
# T imports them. No statement changes.
# Does nothing (says so) below 16 definitions or when done before.  Exit 3: text not as expected, nothing written.
import sys, re, os
SRC, ID, LIST, LIB = sys.argv[1:5]; SIZE = int(sys.argv[5]) if len(sys.argv) > 5 else 10; Z = '%s/%s/UZ/' % (SRC, LIB); T = Z + 'Tq%s.lean' % ID; s = open(T).read()
if 'import %s.UZ.Dq%s' % (LIB, ID) in s: print('split_defs', ID, 'done before'); sys.exit(0)
L = s.split('\n'); D = [i for i, l in enumerate(L) if re.match(r'def t\d+ : DT := ', l)]
if len(D) < 16: print('split_defs', ID, 'only', len(D), 'definitions, left as it is'); sys.exit(0)
ns = [l for l in L if l.startswith('namespace ')]; op = [l for l in L if l.startswith('open ')]; im = [i for i, l in enumerate(L) if l.startswith('import ')]
if len(ns) != 1 or len(op) != 1 or not im or [int(re.match(r'def t(\d+)', L[i]).group(1)) for i in D] != list(range(len(D))) or any(re.search(r'\bt\d+\b', L[i].split(' := ', 1)[1]) for i in D): print('split_defs', ID, 'text not as expected'); sys.exit(3)
R = [l.rstrip('\n').split('\t') for l in open(LIST) if l.strip()]; st = {m[0]: int(m[1]) for m in R}; tn = '%s.UZ.Tq%s' % (LIB, ID)
if tn not in st: print('split_defs', ID, 'T is not in the list'); sys.exit(3)
low = min(st.values()); mods = []; assert low < st[tn]
for g in range(0, len(D), SIZE):
    m = 'Dq%sB%02d' % (ID, g // SIZE); mods.append(m); open(Z + m + '.lean', 'w').write('import %s.PairC\nimport %s.CFS\n\nset_option autoImplicit false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n\n/-! # %s.UZ.%s (split_defs_v1.py of c31zbk1): the parts t%d to t%d of the box tree of Tq%s -/\n\n%s\n\n%s\n\nnoncomputable section\n\n' % (LIB, LIB, LIB, m, g, min(g + SIZE, len(D)) - 1, ID, ns[0], op[0])
        + '\n'.join(L[i] for i in D[g:g + SIZE]) + '\n\nend\n\nend %s\n' % ns[0].split()[1])
ds = set(D); N = [l for i, l in enumerate(L) if i not in ds]; k = max(i for i, l in enumerate(N) if l.startswith('import ')) + 1; N[k:k] = ['import %s.UZ.%s' % (LIB, m) for m in mods]
open(T + '.new', 'w').write('\n'.join(N)); os.replace(T + '.new', T); open(LIST + '.new', 'w').write(''.join('%s.UZ.%s\t%d\n' % (LIB, m, low) for m in mods) + ''.join('\t'.join(m) + '\n' for m in R)); os.replace(LIST + '.new', LIST)
print('split_defs', ID, len(D), 'definitions in', len(mods), 'modules of stage', low)
