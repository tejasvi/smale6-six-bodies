#!/usr/bin/env python3
"""split_b2_v1.py SRC NC BASE..): a module of bridge cells LWZ.FKr<BASE>b2 with many cells written again as LWZ.FKr<BASE>b2s<j> (NC cells each, same names) and LWZ.FKr<BASE>b2 that imports them; the list SRC/fam/LWL.r<BASE>.mods gets them in front."""
import os, re, sys
S, NC = sys.argv[1], int(sys.argv[2])
for b in sys.argv[3:]:
    p = '%s/LWZ/FKr%sb2.lean' % (S, b); t = open(p).read(); M = 'LWZ.FKr%sb2' % b; i = t.index('\nnamespace LWZ.FKr%s\n' % b) + 1; head = t[:i]; body = t[i:]; j = body.index('\nnamespace ', 5) + 1; top = body[:j]; rest = body[j:]
    B = []
    for m in re.finditer(r'(?ms)^namespace ((?:p\d+)?z\d+)$\n(.*?)^end \1$', rest):
        for c in re.finditer(r'(?ms)^namespace (C\d+)$\n.*?^end \1$', m.group(2)): B.append((m.group(1), c.group(0)))
    n = len(re.findall(r'(?m)^namespace C\d+$', t)); assert len(B) == n, (b, len(B), n)
    names = []
    for k in range(0, n, NC):
        mod = '%ss%d' % (M, k // NC); names.append(mod); out = [head.rstrip('\n').replace(M, mod, 1) + '\n', top.rstrip('\n') + '\n']; cur = None
        for z, c in B[k:k + NC]:
            if z != cur:
                if cur: out.append('end %s\n' % cur)
                out.append('namespace %s\n' % z); cur = z
            out.append(c + '\n')
        out += ['end %s\n' % cur, 'end LWZ.FKr%s\n' % b]; open('%s/%s.lean' % (S, mod.replace('.', '/')), 'w').write('\n'.join(out))
    open(p, 'w').write('\n'.join('import ' + m for m in names) + '\n\n/-! # %s (farS3sL1, lw/py/split_b2_v1.py): the %d bridge cells of this box, in %d modules -/\n' % (M, n, len(names)))
    f = '%s/fam/LWL.r%s.mods' % (S, b); L = open(f).read().split(); assert M in L; k = L.index(M); open(f, 'w').write('\n'.join(L[:k] + names + L[k:]) + '\n'); print(b, n, 'cells', len(names), 'modules')
