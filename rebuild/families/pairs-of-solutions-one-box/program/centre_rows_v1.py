#!/usr/bin/env python3
"""centre_rows_v1"""


import json
import os
import subprocess
import sys
sys.dont_write_bytecode = True
sys.set_int_max_str_digits(0)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import normw_rows_v1 as NW
import numpy as np


def main(pd, k, suf, deg='2'):
    k, C, name = int(k), json.load(open(os.path.join(pd, 'cert.json'))), os.path.basename(pd.rstrip('/'))
    S, N2 = C['SDATA'], int(C['N'])
    cn = [(NW.dyad(complex(c), 20), NW.dyad(complex(1 / h), 6)) for c, h in zip(C['p0'], C['H'])]
    val = lambda q: q[0] * 2. ** -q[2]
    for d in (int(deg), int(deg) + 1):
        pts = NW.points(C, d + 3)
        A = np.array([[np.prod([(p[i] - val(cn[i][0])) * val(cn[i][1]) for i in m]) if m else 1. for m in NW.MON[d]] for p, _ in pts], complex)
        v = np.array([complex(x[k]) for _, x in pts])
        c = np.linalg.lstsq(A * v[:, None], np.ones(len(pts), complex), rcond=None)[0]
        W, rw = NW.wprog(N2 + 3, N2, c, d, cn)
        body, outs = W + [('mul', k, rw)], [N2 + 3 + len(W)]
        f, res, log = (os.path.join(pd, q % suf) for q in ('nz_norm%s.py', 'nzres_norm%s.json', 'nzdc_norm%s.out'))
        open(f, 'w').write(NW.V1.TMPL.replace('nz_norm.py', 'nz_norm%s.py' % suf) % dict(J=int(C['J']), kp=NW.KP, nx=N2, body=body, outs=outs, nin=N2 + 3))
        if os.path.exists(res): os.replace(res, res + '.old')
        r = subprocess.run([sys.executable] + ([] if os.environ.get('N3B_NOI') else ['-I']) + ['-B', os.path.join(NW.KP, 'nz_dc_v1.py'), os.path.join(pd, 'cert.json'), f, res], capture_output=True, text=True)
        open(log, 'w').write(r.stdout + '\n' + r.stderr)
        if not os.path.exists(res):
            print('%s: twin failed %s' % (name, r.stderr[-300:]), flush=True)
            return 2
        cs = json.load(open(res))['cs']
        ok = all(int(t[3]) * 2 ** int(t[2]) < int(t[0]) * 2 ** S for t in cs)
        q = [int(t[3]) * 2.0 ** (int(t[2]) - S) / int(t[0]) if int(t[0]) > 0 else float('inf') for t in cs]
        json.dump(dict(k=k, W=[list(t) for t in W], rw=rw, ok=ok, ratios=q, deg=d, J=int(C['J'])), open(os.path.join(pd, 'centre%s.json' % suf), 'w'))
        print('%s: CENTRE ROW c_%d (Lean test, degree %d) %s | %.2f' % (name, k, d, 'ALL PASS' if ok else 'FAIL', q[0]), flush=True)
        if ok: return 0
    return 1


if __name__ == '__main__': sys.exit(main(*sys.argv[1:]))
