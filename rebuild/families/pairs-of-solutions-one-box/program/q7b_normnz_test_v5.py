#!/usr/bin/env python3
"""q7b_normnz_test_v5"""


import importlib.util, json, math, os, subprocess, sys
sys.dont_write_bytecode = True
sys.set_int_max_str_digits(0)
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import q7b_normnz_test_v1 as V1
import numpy as np
P, G, KP = V1.P, V1.G, V1.KP
NZF = os.environ.get('N3B_NZF', '')
SUF = os.environ.get('N3B_SUF', '3')


def dyadint(z, bits=16):
    m = max(abs(z.real), abs(z.imag), 1e-300)
    e = bits - int(math.floor(math.log2(m)))
    return int(round(z.real * 2 ** e)), int(round(z.imag * 2 ** e)), e


def main():
    for pd in sys.argv[1:]:
        C = json.load(open(os.path.join(pd, 'cert.json')))
        J, N2 = int(C['J']), int(C['N'])
        N = N2 // 2
        mb = V1.load(NZF, 'nzb3_' + os.path.basename(pd))
        b, o = V1.trace(mb, N)
        body, outs = V1.norm_body(N, J, b, o)
        x0 = [complex(a, c) for a, c in C['x0']]
        vals = P.replay(body, outs, x0, C['p0'], N2 + 3)
        n = N2 + 3 + len(body)
        ext, outs2 = [], []
        for k, (oi, val) in enumerate(zip(outs, vals)):
            val = complex(val)
            ar, ai, ea = dyadint(np.conj(val) / abs(val) ** 2)
            if ea >= 0:
                ext += [('cstD', ar, ai, ea), ('mul', oi, n)]
            else:
                ext += [('cst', ar << (-ea), ai << (-ea)), ('mul', oi, n)]
            outs2.append(n + 1)
            n += 2
        f = os.path.join(pd, 'nz_norm%s.py' % SUF)
        open(f, 'w').write(V1.TMPL.replace('nz_norm.py', 'nz_norm%s.py' % SUF) % dict(J=J, kp=KP, nx=N2, body=[tuple(t) for t in body + ext], outs=outs2,
                                                                                      nin=N2 + 3))
        res = os.path.join(pd, 'nzres_norm%s.json' % SUF)
        r = subprocess.run([sys.executable] + ([] if os.environ.get('N3B_NOI') else ['-I']) + ['-B', os.path.join(KP, 'nz_dc_v1.py'), os.path.join(pd, 'cert.json'), f, res], capture_output=True,
                           text=True)
        open(os.path.join(pd, 'nzdc_norm%s.out' % SUF), 'w').write(r.stdout + '\n' + r.stderr)
        if not os.path.exists(res):
            print('%s: twin failed %s' % (pd, r.stderr[-400:]), flush=True)
            continue
        S = C['SDATA']
        Z = json.load(open(res))
        names = ['K3P', 'K3fP', 'U2', 'U3c', 'X', 'Yc', 'dom', 'Wi'] if len(Z['cs']) == 8 else ['o%d' % i for i in range(len(Z['cs']))]
        line, allok = [], True
        for i, c in enumerate(Z['cs']):
            kr, ki, e, rad = int(c[0]), int(c[1]), int(c[2]), int(c[3])
            ok = rad * 2 ** e < kr * 2 ** S
            allok = allok and ok
            line.append('%s %.2f%s' % (names[i], (rad * 2.0 ** (e - S) / kr) if kr > 0 else float('inf'), '' if ok else '!'))
        print('%s: NORM ROWS (Lean test) %s | %s' % (os.path.basename(pd), 'ALL PASS' if allok else 'FAIL', ' '.join(line)), flush=True)


if __name__ == '__main__':
    main()
