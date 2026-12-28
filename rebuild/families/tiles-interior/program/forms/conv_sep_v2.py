#!/usr/bin/env python3

import os, re, sys
P = re.compile(r'(sepAt_add \(E := \[\]\) \(F := \[\]\) \S+ \S+ \S+) \(by decide \+kernel\) \(by decide \+kernel\)')
nf = ch = ns = 0
for f in sys.argv[1:]:
    nf += 1; t = open(f).read()
    if 'NPSREF1S' in t:
        continue
    n, k = P.subn(r'\1 (NPSREF1S.cross_nilV (by decide +kernel)) (NPSREF1S.own_nilV rfl (by decide +kernel))', t)
    if not k:
        continue
    i = n.index('import '); n = n[:i] + 'import NPSREF1S.SepF3\n' + n[i:]
    open(f + '_new', 'w').write(n)
    os.replace(f, f + '_old')
    os.replace(f + '_new', f); ch += 1; ns += k
print('CONV_SEP files %d changed %d steps %d' % (nf, ch, ns))
