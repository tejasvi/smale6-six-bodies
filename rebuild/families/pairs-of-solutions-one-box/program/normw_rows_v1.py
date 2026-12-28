#!/usr/bin/env python3
"""normw_rows_v1"""


import itertools
import json
import math
import os
import subprocess
import sys
sys.dont_write_bytecode = True
sys.set_int_max_str_digits(0)
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import q7b_normnz_test_v1 as V1
import pk2_mixtm5_twin_v1 as MT
import numpy as np
P, KP = V1.P, V1.KP
MON = {d: [m for k in range(d + 1) for m in itertools.combinations_with_replacement(range(3), k)] for d in range(5)}


def dyad(z, bits):
    m = max(abs(z.real), abs(z.imag), 1e-300)
    e = bits - int(math.floor(math.log2(m)))
    return int(round(z.real * 2 ** e)), int(round(z.imag * 2 ** e)), e


def const(q): return ('cstD', q[0], q[1], q[2]) if q[2] >= 0 else ('cst', q[0] << (-q[2]), q[1] << (-q[2]))


def digits(x, n, wd):
    """fields of width wd: lowest bit = sign, the rest = absolute value"""
    o, m = [], (1 << wd) - 1
    for _ in range(n):
        d = x & m
        o.append(-(d >> 1) if d & 1 else d >> 1)
        x >>= wd
    assert x == 0, 'digits left'
    return o


def points(C, lev):
    """(p, x) at lev^3 points of the box, x = the pair zero read from the certificate"""
    mon, S = [tuple(t)[:3] for t in MT.monos(C.get('DC', 6))], C['SDATA']
    A = np.array([[complex(r / 2. ** S, i / 2. ** S) for r, i in zip(digits(int(st[0][0]), len(mon), C['wd']), digits(int(st[0][1]), len(mon), C['wd']))] for st in C['cen_st']])
    x0 = np.array([complex(a, b) for a, b in C['x0']])
    assert np.max(np.abs(A[:, 0] - x0) / (1 + np.abs(x0))) < 1e-3, 'certificate not decoded'
    ls = [0.] if lev == 1 else [math.cos(math.pi * k / (lev - 1)) for k in range(lev)]
    p0, H = np.array(C['p0'], float), np.array(C['H'], float)
    return [(p0 + H * np.array(u), A @ np.array([u[0] ** e[0] * u[1] ** e[1] * u[2] ** e[2] for e in mon])) for u in itertools.product(ls, repeat=3)]


def wprog(n, pr, c, deg, cn):
    """instructions from register n on, value register: sum c_m u^m, u_i = (p_i - c_i) k_i"""
    I, acc = [], None
    if deg:
        for i in range(3):
            j = n + len(I)
            I += [const(cn[i][0]), ('sub', pr + i, j), const(cn[i][1]), ('mul', j + 1, j + 2)]
        pr = [n + 3, n + 7, n + 11]
    for m, t in zip(MON[deg], c):
        I.append(const(dyad(complex(t), 30)) if abs(t) > 0 else ('cst', 0, 0))
        r = n + len(I) - 1
        for i in m:
            I.append(('mul', r, pr[i]))
            r = n + len(I) - 1
        if acc is None: acc = r
        else:
            I.append(('add', acc, r))
            acc = n + len(I) - 1
    return I, acc


def build(C, nzf, deg):
    J, N2 = int(C['J']), int(C['N'])
    N = N2 // 2
    b, o = V1.trace(V1.load(nzf, 'nzw_' + os.path.basename(nzf)[:-3]), N)
    pb, st = [tuple(t) for t in P.pair_body(N, J, b)], P.pair_t(N, J, b)[1]
    n, rD, I, rows = N2 + 3 + len(pb), N2 - 1, [], []
    for i in o:
        x, x1 = st[i]
        if x1 is None: rows.append(x)
        else:
            m = n + len(I)
            I += [('mul', x, x), ('mul', x1, x1), ('mul', rD, m + 1), ('sub', m, m + 2)]
            rows.append(m + 3)
    pts = points(C, deg + 3 if deg else 1)
    cn = [(dyad(complex(c), 20), dyad(complex(1 / h), 6)) for c, h in zip(C['p0'], C['H'])]
    val = lambda q: q[0] * 2. ** -q[2]
    U = [[(p[i] - val(cn[i][0])) * val(cn[i][1]) for i in range(3)] for p, _ in pts]
    A = np.array([[np.prod([u[i] for i in m]) if m else 1. for m in MON[deg]] for u in U], complex)
    V = np.array([[complex(t) for t in P.replay(pb + I, rows, list(x), list(p), N2 + 3)] for p, x in pts])
    W, ws = [], []
    for i in range(len(rows)):
        c = np.linalg.lstsq(A * V[:, i][:, None], np.ones(len(pts), complex), rcond=None)[0]
        Q, r = wprog(n + len(I) + len(W), N2, c, deg, cn)
        W += Q
        ws.append(r)
    m = n + len(I) + len(W)
    return pb + I + W + [('mul', r, q) for r, q in zip(rows, ws)], list(range(m, m + len(rows))), W, ws, o, J, N2


def main(pd, nzf, suf, deg='2'):
    C = json.load(open(os.path.join(pd, 'cert.json')))
    S, name = C['SDATA'], os.path.basename(pd.rstrip('/'))
    for d in (int(deg), int(deg) + 1):
        body, outs, W, ws, o, J, N2 = build(C, nzf, d)
        f, res, log = (os.path.join(pd, q % suf) for q in ('nz_norm%s.py', 'nzres_norm%s.json', 'nzdc_norm%s.out'))
        open(f, 'w').write(V1.TMPL.replace('nz_norm.py', 'nz_norm%s.py' % suf) % dict(J=J, kp=KP, nx=N2, body=body, outs=outs, nin=N2 + 3))
        if os.path.exists(res): os.replace(res, res + '.old')
        r = subprocess.run([sys.executable] + ([] if os.environ.get('N3B_NOI') else ['-I']) + ['-B', os.path.join(KP, 'nz_dc_v1.py'), os.path.join(pd, 'cert.json'), f, res], capture_output=True, text=True)
        open(log, 'w').write(r.stdout + '\n' + r.stderr)
        if not os.path.exists(res):
            print('%s: twin failed %s' % (name, r.stderr[-400:]), flush=True)
            return 2
        cs = json.load(open(res))['cs']
        ok = all(int(c[3]) * 2 ** int(c[2]) < int(c[0]) * 2 ** S for c in cs)
        q = [int(c[3]) * 2.0 ** (int(c[2]) - S) / int(c[0]) if int(c[0]) > 0 else float('inf') for c in cs]
        json.dump(dict(W=[list(t) for t in W], ws=ws, J=J, N=N2 // 2, outs=o, deg=d, nzfile=nzf, ok=ok, ratios=q), open(os.path.join(pd, 'normw%s.json' % suf), 'w'))
        print('%s: NORM ROWS WITH WEIGHTS (Lean test, degree %d) %s | %s' % (name, d, 'ALL PASS' if ok else 'FAIL', ' '.join('%.2f' % t for t in q)), flush=True)
        if ok: return 0
    return 1


if __name__ == '__main__': sys.exit(main(*sys.argv[1:]))
