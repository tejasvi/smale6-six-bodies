"""one of the programs behind write_sides.py; README.md says what they do"""
import os, re, sys
sys.path.insert(0, os.environ['PK2FAST'])
import hp_kernel_v2 as HK
KS = {}
PRMS = tuple(tuple(int(v) for v in q.split(",")) for q in os.environ.get("PRMS", "8,5,12,8;8,3,10,6").split(";"))
def rows(ch):
    f = re.match(r'^ChartSX(Mix1|Mx2|Mix3)FE([m0-9p]+?)(?:E([m0-9p]+))?V1$', ch)
    if f:
        ex = [int(v.replace('m', '-')) for v in f.group(2).split('p')]; e2 = [int(v.replace('m', '-')) for v in f.group(3).split('p')] if f.group(3) else [0] * 6
        return '%s/rows_%s_pow_%s_e_%s.py' % (os.environ['ROWSDIR'], f.group(1).lower(), '_'.join(str(v) for v in ex), '_'.join(str(v) for v in e2))
    g = re.match(r'^ChartSX(Mix1|Mx2|Mix3)([VT])E([m0-9p]+)V1$', ch); return '%s/rows_%s_sx%s_%s.py' % (os.environ['ROWSDIR'], g.group(1).lower(), g.group(2).lower(), g.group(3).replace('p', '_'))
def dec(v, n): return [(-(w // 2) if w % 2 else w // 2) for w in [(v >> (96 * i)) % (1 << 96) for i in range(n)]]
def tight(ch, pol, box, prms=PRMS):
    U = 2. ** 64; bi = [v for b in box for v in b]; x = [complex(pol[j][0][(0, 0, 0)], pol[j][1][(0, 0, 0)]) / U for j in range(6)]
    for prm in prms:
        K = KS.get((ch, prm)) or KS.setdefault((ch, prm), HK.KernelX(rows(ch), *prm)); r = K.cell([bi[0] / U, bi[2] / U, bi[4] / U], [bi[1] / U, bi[3] / U, bi[5] / U], x, certout=True, facs=(1.3, 1.7, 1.15, 2.2), its=8, box_int=bi)
        if r['rc'] == 0:
            C = r['cert']; ts = [tuple(t) for t in K.ts6]; P = [tuple(dict(zip(ts, dec(int(C['cen_st'][j][0][k]), len(ts)))) for k in (0, 1)) for j in range(6)]; return P, [int(v) for v in C['rinN']], box, C, prm
    return None
