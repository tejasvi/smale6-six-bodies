import sys, os, json, time, itertools
sys.dont_write_bytecode = True; HERE = os.path.dirname(os.path.abspath(__file__)); os.environ['BOTH'] = '1'
import bk_pc8reg_v5 as R5
P = R5.P
_a = sys.argv; sys.argv = ['x']; import hkill_emit_v3 as N3; sys.argv = _a
import numpy as np, bk_pts_v1 as PT
MAXP = int(os.environ.get('MAXP9', '48')); DMAX = int(os.environ.get('DMAX9', '6')); TMAX = float(os.environ.get('TMAX9', '600')); KEYS = ('xA', 'xB', 'uPolys', 'rhoC', 'ucR', 'ucI', 'lam', 'rd', 'ell', 'G', 'E'); CO = np.array(list(itertools.product((-1.0, 0.0, 1.0), repeat=3)))


def norm(c):
    d = dict(c)
    for k in KEYS: d[k] = [int(v) for v in c[k]]
    d['degUsed'] = int(c['degUsed']); return d


def cheap_ok(r, a, b):

    F = PT.F; G = np.array([int(v) for v in r['G']]).reshape(3, 3); E = np.array([int(v) for v in r['E']]).reshape(10, 3); rc = np.array([int(x) / F for x in r['rhoC']]); uc = np.array([int(x) / F + 1j * (int(y) / F) for x, y in zip(r['ucR'], r['ucI'])]); xa = np.array([int(x) / F for x in r['xA']]); xb = np.array([int(x) / F for x in r['xB']])
    X = np.array([(x + y) / 2 / F for x, y in zip(a, b)]) + np.array([(y - x) / 2 / F for x, y in zip(a, b)]) * CO; T = (X - xa) / xb; V = np.stack([T[:, 0] ** m[0] * T[:, 1] ** m[1] * T[:, 2] ** m[2] for m in PT.M6], 1) @ np.array([PT.dec(int(x)) for x in r['uPolys']]).T
    rho = rc * np.prod(X[:, None, :] ** G[None], 2); u = uc * np.prod(X[:, None, :] ** E[None], 2) * (V[:, 0::2] + 1j * V[:, 1::2]); lo = 9.0
    for p, w in zip(rho, u):
        t, h, s, _ = PT.K.kills(p, w); lo = min(lo, max(t, min(max(x, y) for x, y in zip(h, s))))
        if lo <= 0: break
    return lo


def test(r, a, b, whole=False):

    hs = R5.outside(r, a, b)
    if hs: return ('out', hs)
    c = r if whole else P.piece(r, a, b); o = N3.solve(norm(c))
    if o['kill']: return ('leaf', 'N', o, c)
    if cheap_ok(r, a, b) > 0:
        k, D = P.kill(c)
        if k: return ('leaf', k, D, c)
    return ('open', N3.trouble(o), (o.get('X') or '-', o.get('W') or '-'))


def solve(r):
    a = tuple(max(x - y, 0) for x, y in zip(r['xA'], r['xB'])); b = tuple(x + y for x, y in zip(r['xA'], r['xB'])); st = dict(n=0, open=1, dp=0, kinds={}, bad=None); t0 = time.time()
    def count(q): st['kinds'][q] = st['kinds'].get(q, 0) + 1
    def go(a, b, d, q):
        st['dp'] = max(st['dp'], d)
        if q[0] == 'out': st['open'] -= 1; count('X'); return ('out', a, b, q[1])
        if q[0] == 'leaf': st['n'] += 1; st['open'] -= 1; count(q[1]); return ('leaf', a, b, q[1], q[2], q[3])
        if time.time() - t0 > TMAX: st['bad'] = st['bad'] or (a, b, 'time limit of %d s per tube reached' % TMAX); return None
        if st['n'] + st['open'] >= MAXP or d >= DMAX: st['bad'] = st['bad'] or (a, b, 'open: solutions X %s W %s, trouble %.3g' % (q[2] + (q[1],))); return None
        best = None
        for i in range(3):
            m = (a[i] + b[i]) // 2; L = [(a, b[:i] + (m,) + b[i + 1:]), (a[:i] + (m,) + a[i + 1:], b)]; Q = [test(r, *x) for x in L]; s = (sum(x[0] == 'open' for x in Q), sum(x[1] for x in Q if x[0] == 'open'), -(b[i] - a[i]) / r['xB'][i])
            if best is None or s < best[0]: best = (s, i, m, L, Q)
            if s[0] == 0: break
        _, i, m, L, Q = best; st.setdefault('axis', i); st['open'] += 1; l = go(*L[0], d + 1, Q[0])
        if l is None: return None
        q = go(*L[1], d + 1, Q[1]); return None if q is None else ('cut', a, b, i, m, l, q)
    q = test(r, a, b, True)
    if q[0] == 'leaf': st['kinds'][q[1]] = 1; return ('whole', a, b, q[1], q[2], q[3]), st
    return go(a, b, 0, q), st
