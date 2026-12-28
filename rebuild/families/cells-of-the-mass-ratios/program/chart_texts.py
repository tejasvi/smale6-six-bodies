#!/usr/bin/env python3
"""chart_texts.py CHART SRC KIT VARIANTS [EXPONENTS] : the files of the chart CHART = C<u>_<a>_<b>_<c> below SRC/FWSG, from the name alone.
u = the scaling of the ten unknowns (P, S0..S3, Z0..Z3), a, b, c = the exponents of the four masses in the parameters p0, p1, p2 (one digit a body).
Always: CHART (the ten equations as a program), CHARTJ, CHARTJ_ok (the same with every common part once), CHARTK (that the programs compute the equations);
VARIANTS, with commas between: Q<j> = two solutions in one tube, T<j> = three (j = the unknown in which they are told apart). KIT = the programs of one edition.
EXPONENTS, where one of them has two digits: a,b,c,d_a,b,c,d_a,b,c,d"""
import sys, os, gzip, pickle
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from plain import rows_text
CH, SRC, KIT, VAR = sys.argv[1:5]; SRC = os.path.abspath(SRC); KIT = os.path.abspath(KIT); PIN = KIT + '/ZENV_v1/zenv/zpin'; os.environ.update(UTR=KIT + '/ZENV_v1/zenv/tubes', FWZPIN=PIN); sys.set_int_max_str_digits(0)
unk, *E = CH[1:].split('_'); EX = [list(map(int, r)) for r in E] if len(sys.argv) < 6 or sys.argv[5] == '-' else [list(map(int, r.split(','))) for r in sys.argv[5].split('_')]; assert all(len(r) == 4 for r in EX), 'four exponents a parameter'; V = [v for v in VAR.split(',') if v and v != '-']
H = dict(tree='-', unk=unk, V=[], EX=EX, rows_tree=rows_text(unk, EX), boxes=[]); os.makedirs(SRC + '/FWSG', exist_ok=True); rec = SRC + '/chart_' + CH + '.pkl.gz'; pickle.dump(H, gzip.open(rec, 'wb')); sys.path.insert(0, PIN)
t = open(PIN + '/fwb1_pair_v3.py', encoding='utf-8').read(); t = t[:t.index('\nJS = sorted(')]      # the program for two solutions up to the place where it begins with the boxes of a cell: it writes the chart itself first
sys.argv = [PIN + '/fwb1_pair_v3.py', 'x', SRC, SRC + '/out', '1', '0', rec]; g = {'__name__': 'pair', '__file__': PIN + '/fwb1_pair_v3.py'}; exec(compile(t, sys.argv[0], 'exec'), g)
for v in V:
    if v[0] == 'Q': g['chart2'](int(v[1:]))
if any(v[0] == 'T' for v in V):
    sys.path.insert(0, KIT + '/step/gen'); import e3c_triR_v3 as T3; W3 = T3.WHO
    for v in V:      # the head of a file names the program that wrote the chart first: the first edition, or with an r behind the number the third
        if v[0] == 'T': T3.WHO = W3 if v[-1] == 'r' else W3.replace('e3c_triR_v3.py', 'e3c_tri_v1.py'); T3.chart3(H, SRC, int(v[1:].rstrip('r')))
os.unlink(rec)
