import sys, os, json, time, itertools
sys.dont_write_bytecode = True; HERE = os.path.dirname(os.path.abspath(__file__)); os.environ['BOTH'] = '1'
import bk_pc8reg_v5 as R5
P = R5.P
_a = sys.argv; sys.argv = ['x']; import hkill_emit_v8g as N3; sys.argv = _a
import numpy as np, bk_pts_v1 as PT
try:
    from gmpy2 import mpz; import nkmirror_v1 as _K
    def _pmul(L, MASK, x, y):
        a, b, c, d = mpz(x[0]), mpz(x[1]), mpz(y[0]), mpz(y[1]); xp = a * c + b * d; xm = a * d + b * c; kp = xp & MASK; km = xm & MASK
        dropped = int(_K.dsum(L, _K.nsub(xp, kp) + _K.nsub(xm, km))); ax = int(_K.dsum(L, a + b)); ay = int(_K.dsum(L, c + d)); return (kp, km, x[2] + y[2], ax * y[3] + ay * x[3] + x[3] * y[3] + dropped, 2 * _K.nmon(L.D) * x[4] * y[4], x[5] and y[5] and _K.guard(L, 2 * _K.nmon(L.D) * x[4] * y[4]))
    _K.pmul = _pmul; GMP = True
except Exception: GMP = False
MAXP = int(os.environ.get('MAXP9', '64')); DMAX = int(os.environ.get('DMAX9', '9')); TMAX = float(os.environ.get('TMAX9', '600')); KEYS = ('xA', 'xB', 'uPolys', 'rhoC', 'ucR', 'ucI', 'lam', 'rd', 'ell', 'G', 'E'); CO = np.array(list(itertools.product((-1.0, 0.0, 1.0), repeat=3)))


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


def quick(c):

    V = N3.V3; e = V.exact; V.exact = lambda k: False
    try: o = N3.solve(norm(c))
    finally: V.exact = e
    if o.get('lowW') is None or o.get('lowX') is None: return 200.0, o, False
    ok = lambda l: l.get('T', 9.) < .999 or l.get('mod', 9.) < .97 or l.get('tri', -1.) > TRI
    return N3.trouble(o), o, bool(ok(o['lowW']) and ok(o['lowX']))


def test(r, a, b, whole=False):

    hs = R5.outside(r, a, b)
    if hs: return ('out', hs)
    c = r if whole else P.piece(r, a, b); D = None
    if cheap_ok(r, a, b) > 0:
        k, D = P.kill(c)
        if k: return ('leaf', k, D, c)
    q, _, pr = quick(c)
    if not pr: return ('open', q, ('?', '?'), D, c, False)
    o = N3.solve(norm(c))
    if o['kill']: return ('leaf', 'N', o, c)
    return ('open', N3.trouble(o), (o.get('X') or '-', o.get('W') or '-'), D, c, True)


def old_axis(c, a, b, D):

    i = P.axisW(D) if P.CUTW else None
    if i is None and 'two: value' in D: i = P.axisD(c, a, b, D)
    if i is None: w = P.weights(c) or [y - x for x, y in zip(a, b)]; i = w.index(max(w))
    return i


def tail_axis(r):

    s = [0.0, 0.0, 0.0]
    for p in r['uPolys']:
        q = np.abs(PT.dec(int(p))); w = [sum(q[k] * m[i] / sum(m) for k, m in enumerate(PT.M6) if sum(m) >= 5) for i in range(3)]; s = [max(x, y) for x, y in zip(s, w)]
    return s.index(max(s)), s


def promise(r, a, b):

    if R5.outside(r, a, b): return 0.0
    l = cheap_ok(r, a, b)
    return 0.5 if l > 0 else quick(P.piece(r, a, b))[0] + 0.0


def outlook(r, a, b, i):

    h = (b[i] - a[i]) // 8; m = (a[i] + b[i]) // 2; A = a[:i] + (m - h,) + a[i + 1:]; B = b[:i] + (m + h,) + b[i + 1:]
    if R5.outside(r, A, B): return 0.0
    q = quick(P.piece(r, A, B))[0]; return min(q, .5) if cheap_ok(r, A, B) > 0 else q


TRY = float(os.environ.get('TRY9', '1.0')); TRI = float(os.environ.get('TRI9', '.5')); BIG = float(os.environ.get('BIG9', '0')); GIVEUP = int(os.environ.get('GIVEUP9', '0'))


def solve(r):
    a = tuple(max(x - y, 0) for x, y in zip(r['xA'], r['xB'])); b = tuple(x + y for x, y in zip(r['xA'], r['xB'])); st = dict(n=0, open=1, dp=0, kinds={}, bad=None); t0 = time.time()
    def count(q): st['kinds'][q] = st['kinds'].get(q, 0) + 1
    def go(a, b, d, q):
        st['dp'] = max(st['dp'], d)
        if q[0] == 'out': st['open'] -= 1; count('X'); return ('out', a, b, q[1])
        if q[0] == 'leaf': st['n'] += 1; st['open'] -= 1; count(q[1]); return ('leaf', a, b, q[1], q[2], q[3])
        if time.time() - t0 > TMAX: st['bad'] = st['bad'] or (a, b, 'time limit of %d s per tube reached' % TMAX); return None
        if len(q) > 5 and q[5]: st['refused'] = st.get('refused', 0) + 1
        if GIVEUP and st.get('refused', 0) >= GIVEUP: st['bad'] = st['bad'] or (a, b, 'radius: the float numbers promise a kill, the exact test refuses (X %s W %s)' % tuple(q[2] if len(q) > 2 else ('?', '?'))); return None
        if st['n'] + st['open'] >= MAXP or d >= DMAX: st['bad'] = st['bad'] or (a, b, 'open: solutions X %s W %s, trouble %.3g' % (tuple(q[2]) + (q[1],))); return None
        best = None; old = None
        if len(q) > 3 and q[3]:
            try: old = old_axis(q[4], a, b, q[3])
            except Exception: old = None
        for i in ([old] if old is not None else range(3)):
            m = (a[i] + b[i]) // 2; L = [(a, b[:i] + (m,) + b[i + 1:]), (a[:i] + (m,) + a[i + 1:], b)]; s = (0.0 if old is not None else round(outlook(r, a, b, i), 2), -(b[i] - a[i]) / r['xB'][i])
            if best is None or s < best[0]: best = (s, i, m, L)
        _, i, m, L = best; st.setdefault('axis', i); st['open'] += 1; l = go(*L[0], d + 1, test(r, *L[0]))
        if l is None: return None
        q = go(*L[1], d + 1, test(r, *L[1])); return None if q is None else ('cut', a, b, i, m, l, q)
    q = test(r, a, b, True)
    if q[0] == 'leaf': st['kinds'][q[1]] = 1; return ('whole', a, b, q[1], q[2], q[3]), st
    if q[0] == 'open' and BIG and q[1] > BIG and not q[3]:
        s = [(round(outlook(r, a, b, i), 2), -(b[i] - a[i]) / r['xB'][i], i) for i in range(3)]; st['axis'] = min(s)[2]; st['bad'] = (a, b, 'too wide: trouble %.3g' % q[1]); return None, st
    return go(a, b, 0, q), st
