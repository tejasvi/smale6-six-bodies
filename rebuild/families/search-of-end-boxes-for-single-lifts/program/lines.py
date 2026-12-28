#!/usr/bin/env python3
"""lines.py FOLDER STEM CLASS D: the two lines (sides S and N) that the search reads for the datum d<D> of the data module CLU5S.D.<STEM> (FOLDER holds its text, or the texts of its parts <STEM>x0, <STEM>x1, ..):
name, side, class, 6, 0, 0 | centre and half widths of the box in the three parameters | the box [-1, 1]^3 | for each of the six unknowns 35 + 35 coefficients and two radii. All integers at 2^-64."""
import os, re, sys
fo, st, cls, i = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]); d = {}; part = re.compile(re.escape(st) + r'(x\d+)?\.lean\Z')
for f in sorted(x for x in os.listdir(fo) if part.match(x)):
    t = open(os.path.join(fo, f), encoding='utf-8').read()
    if '\nnoncomputable def d%d_p : ' % i not in t: continue
    for k in ('pc', 'h', 'p'):
        a = re.search(r'^noncomputable def d%d_%s : List \S+ := (.*?)(?=^noncomputable def|^theorem|^end |\Z)' % (i, k), t, re.M | re.S)
        d[k] = re.findall(r'-?\d+', a.group(1)) if a else []
if not d: sys.exit('no datum d%d in CLU5S.D.%s' % (i, st))
if [len(d[k]) for k in ('pc', 'h', 'p')] != [3, 3, 432]: sys.exit('unexpected form of CLU5S.D.' + st)
b = ' '.join([cls, '6', '0', '0'] + d['pc'] + d['h'] + ['-1', '-1', '-1', '1', '1', '1'] + d['p'])
for s in 'SN': print('CLU5S.D.%s.d%d %s %s' % (st, i, s, b))
