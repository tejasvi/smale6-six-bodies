#!/usr/bin/env python3
"""certificate of one box from its row of the table: Newton in floating point, then the exact integer test"""


import json
import os
import sys

import numpy as np

sys.dont_write_bytecode = True
sys.set_int_max_str_digits(0)
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import q7b_pk2nt_test_v1 as T
F = T.F
KIT = __import__('os').path.dirname(__import__('os').path.abspath(__file__))


def main():
    tab, tag, od = sys.argv[1:4]
    hdr, row = None, None
    for ln in open(tab):
        f = ln.rstrip('\n').split('\t')
        if hdr is None:
            hdr = f
            continue
        if f[0] == tag:
            row = dict(zip(hdr, f))
            break
    if row is None:
        raise SystemExit('no row %s in %s' % (tag, tab))
    w, J = int(row['w']), int(row['J'])
    rp = os.path.join(KIT, 'rows_w%d_J%d.py' % (w, J))
    if not os.path.exists(rp):
        print('%s: NO_ROWS for w %d J %d' % (tag, w, J))
        sys.exit(3)
    st = [int(a) for a in row['setting'].split(',')]
    lo = np.array([float(row[k]) for k in ('e0', 's0', 'v0')])
    hi = np.array([float(row[k]) for k in ('e1', 's1', 'v1')])
    p0, H = (lo + hi) / 2, (hi - lo) / 2
    x0 = np.array([complex(a, b) for a, b in json.loads(row['x0'])], complex)
    K = F.Kernel(rp, *st)
    N = K.N
    assert N == 16 and len(x0) == N
    r = K.cell(list(p0), list(H), x0, certout=True)
    if r['rc'] != 0:
        print('%s: CELL rc %d worst %.3f' % (tag, r['rc'], r.get('worst', -1)))
        sys.exit(2)
    Cc = r['cert']
    A = K.normA(r['d'])
    B = K.normB(r['d'], r['radN'])
    Cc['point'] = ''
    Cc['rowA'] = [str(a) for a in A] * 2
    Cc['rowB'] = [[str(B[a * N + b]) for b in range(N)] for a in range(N)]
    Cc['x0'] = [[z.real, z.imag] for z in x0]
    csd = r['sc'][:, N - 1]
    rd = max(r['radN'][N - 1], r['radN'][2 * N - 1]) / 2. ** F.SD
    Cc['Dabs'] = max(abs(csd[0].real), abs(csd[0].imag)) + float(np.sum(np.abs(csd[1:]))) + rd
    Cc['J'] = J
    Cc['NX'] = 8
    Cc['chart'] = 'PKC.F_w%d.RJ' % w
    Cc['set'] = st
    for k in ('cell', 'zero1', 'zero2', 'path', 'meets', 'point', 'route', 'bound', 'worst'):
        Cc['table_' + k] = row[k]
    Cc['table'] = tab
    Cc['tag'] = tag
    os.makedirs(od, exist_ok=True)
    json.dump(Cc, open(os.path.join(od, 'cert.json'), 'w'))
    print('%s: worst %.3f (table %s), |D| <= %.3g, J %d, w %d' % (tag, r['worst'], row['worst'], Cc['Dabs'], J, w))


if __name__ == '__main__':
    main()
