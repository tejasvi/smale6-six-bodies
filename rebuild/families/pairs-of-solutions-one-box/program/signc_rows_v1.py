#!/usr/bin/env python3
"""signc_rows_v1"""


import json
import math
import os
import subprocess
import sys
sys.dont_write_bytecode = True
sys.set_int_max_str_digits(0)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import normw_rows_v1 as NW
import numpy as np
P, KP, V1, MON, dyad, const = NW.P, NW.KP, NW.V1, NW.MON, NW.dyad, NW.const
DIRS = [('cstD', 363, 0, 8), ('cstD', 0, 363, 8), ('cstD', -363, 0, 8), ('cstD', 0, -363, 8)]


def sym(rD, n, a0, a1, b0, b1): return [('mul', a0, b0), ('mul', a1, b1), ('mul', rD, n + 1), ('sub', n, n + 2)]


def pins(n, pr, cn):
    I = []
    for i in range(3):
        j = n + len(I)
        I += [const(cn[i][0]), ('sub', pr + i, j), const(cn[i][1]), ('mul', j + 1, j + 2)]
    return I, [n + 3, n + 7, n + 11]


def poly(n, u, c, deg):
    I, acc = [], None
    for m, t in zip(MON[deg], c):
        I.append(const(dyad(complex(t), 30)) if abs(t) > 0 else ('cst', 0, 0))
        r = n + len(I) - 1
        for i in m:
            I.append(('mul', r, u[i]))
            r = n + len(I) - 1
        if acc is None: acc = r
        else:
            I.append(('add', acc, r))
            acc = n + len(I) - 1
    return I, acc


def build(C, b, o, deg, pts):
    J, N2 = int(C['J']), int(C['N'])
    N = N2 // 2
    pb, st = [tuple(t) for t in P.pair_body(N, J, b)], P.pair_t(N, J, b)[1]
    n, rD = N2 + 3 + len(pb), N2 - 1
    (x0, x1), (y0, y1), (c0, c1) = st[o[0]], st[o[1]], st[o[2]]
    assert x1 is not None and y1 is not None
    regs = [x0, x1, y0, y1, c0] + ([c1] if c1 is not None else [])
    V = [[complex(t) for t in P.replay(pb, regs, list(x), list(p), N2 + 3)] + ([] if c1 is not None else [0j]) + [complex(x[N2 - 1])] for p, x in pts]
    mus = [(v[0] + g * np.sqrt(v[6]) * v[1]) / (v[2] + g * np.sqrt(v[6]) * v[3]) for v in V for g in (1, -1)]
    kr, _, ke = dyad(complex(math.exp(np.mean([math.log(max(abs(m), 1e-30)) for m in mus]))), 8)
    if ke < 0: kr, ke = kr << (-ke), 0
    k = kr / 2 ** ke
    cn = [(dyad(complex(c), 20), dyad(complex(1 / h), 6)) for c, h in zip(C['p0'], C['H'])]
    val = lambda q: q[0] * 2. ** -q[2]
    U = [[(p[i] - val(cn[i][0])) * val(cn[i][1]) for i in range(3)] for p, _ in pts]
    A = np.array([[np.prod([u[i] for i in m]) if m else 1. for m in MON[deg]] for u in U], complex)
    fit = lambda q: np.linalg.lstsq(A * np.array(q)[:, None], np.ones(len(q), complex), rcond=None)[0]
    cw = fit([(v[0] - k * v[2]) ** 2 - v[6] * (v[1] - k * v[3]) ** 2 for v in V])
    cc = fit([v[4] ** 2 - v[6] * v[5] ** 2 if c1 is not None else v[4] for v in V])
    I = [('cstD', kr, 0, ke), ('mul', y0, n), ('mul', y1, n), ('add', x0, n + 1), ('add', x1, n + 2), ('sub', x0, n + 1), ('sub', x1, n + 2)]
    I += sym(rD, n + 7, n + 5, n + 6, n + 5, n + 6) + sym(rD, n + 11, n + 3, n + 4, n + 3, n + 4) + sym(rD, n + 15, n + 3, n + 4, n + 5, n + 6) + [('add', n + 18, n + 18)]
    W, u = pins(n + 20, N2, cn)
    q, rw = poly(n + 20 + len(W), u, cw, deg)
    W += q
    q, wc = poly(n + 20 + len(W), u, cc, deg)
    W += q
    a = n + 20 + len(W)
    I += W + [('mul', n + 10, rw), ('mul', n + 14, rw), ('mul', n + 19, rw)]
    B0, B1, m, O = a + 1, a + 2, a + 3, []
    for d in DIRS:
        for e in DIRS:
            I += [d, ('mul', B1, m), e, ('mul', B0, m + 2), ('sub', a, m + 1), ('sub', m + 4, m + 3)]
            O.append(m + 5)
            m += 6
    if c1 is None: r = c0
    else:
        I += sym(rD, m, c0, c1, c0, c1)
        r = m + 3
        m += 4
    I.append(('mul', r, wc))
    return pb + I, O + [m], dict(J=J, N=N, oX=o[0], oY=o[1], oC=o[2], kr=kr, ke=ke, W=[list(t) for t in W], rw=rw, ws=[wc], deg=deg, mu=[min(abs(t) for t in mus), max(abs(t) for t in mus)],
                                 re=max((t / abs(t)).real for t in mus))


def run(pd, C, suf, body, outs, dat):
    """the kit's exact test; returns None (twin failed) or (ok, ratios)"""
    S, N2 = C['SDATA'], int(C['N'])
    f, res, log = (os.path.join(pd, q % suf) for q in ('nz_norm%s.py', 'nzres_norm%s.json', 'nzdc_norm%s.out'))
    open(f, 'w').write(V1.TMPL.replace('nz_norm.py', 'nz_norm%s.py' % suf) % dict(J=dat['J'], kp=KP, nx=N2, body=body, outs=outs, nin=N2 + 3))
    if os.path.exists(res): os.replace(res, res + '.old')
    r = subprocess.run([sys.executable] + ([] if os.environ.get('N3B_NOI') else ['-I']) + ['-B', os.path.join(KP, 'nz_dc_v1.py'), os.path.join(pd, 'cert.json'), f, res], capture_output=True, text=True)
    open(log, 'w').write(r.stdout + '\n' + r.stderr)
    if not os.path.exists(res):
        print('%s: twin failed %s' % (os.path.basename(pd.rstrip('/')), r.stderr[-400:]), flush=True)
        return None
    cs = json.load(open(res))['cs']
    q = [int(c[3]) * 2.0 ** (int(c[2]) - S) / int(c[0]) if int(c[0]) > 0 else float('inf') for c in cs]
    return all(int(c[3]) * 2 ** int(c[2]) < int(c[0]) * 2 ** S for c in cs), q


def main(pd, nzf, suf, deg='2'):
    C, name = json.load(open(os.path.join(pd, 'cert.json'))), os.path.basename(pd.rstrip('/'))
    b, o = V1.trace(V1.load(nzf, 'nzs_' + os.path.basename(nzf)[:-3]), int(C['N']) // 2)
    b = [tuple(t) for t in b]
    for d in (int(deg), int(deg) + 1):
        body, outs, dat = build(C, b, o, d, NW.points(C, d + 3))
        r = run(pd, C, suf, body, outs, dat)
        if r is None: return 2
        ok, q = r
        dat.update(nzfile=nzf, ok=ok, ratios=q)
        json.dump(dat, open(os.path.join(pd, 'signc%s.json' % suf), 'w'))
        print('%s: SIGN ROWS (Lean test, degree %d) %s | worst sign row %.2f, C23 %.2f; cos(X/Y) at the sample points <= %.3f' % (name, d, 'ALL PASS' if ok else 'FAIL', max(q[:16]), q[16], dat['re']), flush=True)
        if ok: return 0
        if dat['re'] >= 0: return 1
    return 1


if __name__ == '__main__': sys.exit(main(*sys.argv[1:]))
