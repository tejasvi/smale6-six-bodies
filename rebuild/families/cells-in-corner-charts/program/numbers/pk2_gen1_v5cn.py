#!/usr/bin/env python3
"""The certificate of one cell: centre polynomials, approximate inverse, radii and inner radii; the exact integer test runs in C (pk2k_v3.so).
usage: pk2_gen1_v5cn.py ROWS.py POINT.json H0 H1 H2 OUT_JSON   environment: PK2_DC degree of the centre polynomials (6), PK2_DY degree of the approximate inverse (3), PK2_LR (8) and PK2_LM (6) truncation degrees, PK2CENTRE limit of the residual at the centre (1e-9), PK2_RADMUL (1.0).   exit 0 pass, 2 node solve failed, 3 exact test failed"""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import pk2fast_v3cn as F
a = sys.argv; e = os.environ.get; K = F.Kernel(a[1], int(e('PK2_DC', '6')), int(e('PK2_DY', '3')), int(e('PK2_LR', '8')), int(e('PK2_LM', '6'))); D = json.load(open(a[2])); H = [float(D['h'][b]) if a[3 + b] == '-' else float(a[3 + b]) for b in range(3)]
p0 = list(K.RM.dz_p(D)) if hasattr(K.RM, 'dz_p') else [float(v) for v in D['p']]; x = np.array([complex(u, v) for u, v in D.get('xE', D.get('x'))])
try: r = K.cell(p0, H, x, facs=(1.3, 1.7, 1.15, 2.2), certout=True, its=8)
except np.linalg.LinAlgError: r = dict(rc=2, worst=float('inf'))
if r['rc'] == 0:
    c = r['cert']; c['point'] = os.path.abspath(a[2]); m = float(e('PK2_RADMUL', '1.0'))
    if m > 1:
        A = K.normA(r['d']); R = [int(np.ceil(m * q)) for q in r['radN']]; B = K.normB(r['d'], R); ok, w, rin = K.test(A, B, R) if B else (False, 0, 0)
        if ok: c.update(radN=R, rinN=rin, worst=w, RADMUL=m)
    json.dump(c, open(a[6], 'x'))
print('rc', r['rc'], 'worst', r['worst']); sys.exit(r['rc'])
