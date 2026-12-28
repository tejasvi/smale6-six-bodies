import sys, os, json, math, time
sys.dont_write_bytecode = True; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pc_emit_v8 as P
import t1_side_v1 as TS
import t1_tube_emit_v7z as T1Z
if os.environ.get('T1ROOT', '1') != '0':
    _t1 = P.t1quick
    import numpy as _np
    _PA = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]; _F = 2.0 ** 64
    def _dec(n, ms):
        o = []
        for m in ms: wd = 96 if sum(m) <= 1 else 80; f = n & ((1 << wd) - 1); n >>= wd; v = (f >> 1) / _F; o.append(-v if f & 1 else v)
        return _np.array(o)
    def t1pts(c):

        ms = P.M4 if int(c['degUsed']) <= 4 else P.M6; cen = _np.array([_dec(int(v), ms) for v in c['uPolys']]); G = _np.array([int(v) for v in c['G']]).reshape(3, 3); E = _np.array([int(v) for v in c['E']]).reshape(10, 3); rc = _np.array([int(v) / _F for v in c['rhoC']]); uc = _np.array([int(a) / _F + 1j * (int(b) / _F) for a, b in zip(c['ucR'], c['ucI'])]); xa = _np.array([int(v) / _F for v in c['xA']]); xb = _np.array([int(v) / _F for v in c['xB']]); lo = 9.0
        for t in [(0, 0, 0)] + [(a, b, d) for a in (-1, 1) for b in (-1, 1) for d in (-1, 1)]:
            x = xa + xb * _np.array(t); m = _np.array([1.0, *(rc * _np.prod(x[None] ** G, 1))]); mo = _np.array([float(t[0]) ** e[0] * float(t[1]) ** e[1] * float(t[2]) ** e[2] for e in ms]); u = uc * _np.prod(x[None] ** E, 1) * (cen[0::2] @ mo + 1j * (cen[1::2] @ mo)); R01, R02, R03, R12, R13, R23 = u[4:10]; out = []
            for z2 in _np.roots([R01, -(R02 + R01 - R12), R02]):
                for z3 in _np.roots([R01, -(R03 + R01 - R13), R03]): v = (z2 - z3) * ((R02 + R01 - R12 - R01 * z2) - (R03 + R01 - R13 - R01 * z3)); out.append((abs(v - R23) / max(abs(R23), 1e-300), _np.array([0, 1, z2, z3], complex)))
            out.sort(key=lambda q: q[0]); q = []
            for _, z in out[:2]: X = z - (m * z).sum() / m.sum(); a = m * _np.maximum(_np.abs(X), 1e-300) ** -.5; q.append((a / (a.sum() - a)).max())
            lo = min(lo, min(q) - 1)
            if lo <= 0: return lo
        return lo
    def t1full(c):

        try:
            if t1pts(c) <= 0: return None
        except Exception: pass
        d = {k: [int(v) for v in c[k]] for k in ('G', 'E', 'rhoC', 'ucR', 'ucI', 'xA', 'xB', 'lam', 'rd', 'ell', 'uPolys', 'ys')}; d['degUsed'] = int(c['degUsed'])
        try: q = TS.solve(d)
        except Exception: q = None
        if q is not None or os.environ.get('T1OLD', '0') == '0': return q
        try: return _t1(c) or T1Z.solve(d)
        except Exception: return None
    P.t1quick = t1full
M3 = int(os.environ.get('M3MAX', '264')); MAXP = P.MAXP; DMAX = int(os.environ.get('DMAX', '12')); TMAX = float(os.environ.get('TMAX', '900')); CUTW = P.CUTW; T64 = 1 << 64


SORT = [(1, 1, (1, 0, 0)), (1, 1, (-1, 1, 0)), (1, 1, (0, -1, 1))]
if os.environ.get('GLUECFG'): REG = json.load(open(os.environ['GLUECFG']))['H']
elif os.environ.get('REGION'): REG = json.loads(os.environ['REGION'])
else: REG = [[1, M3, [0, 0, -1]]]
REG = [(int(h[0]), int(h[1]), tuple(int(v) for v in h[2])) for h in REG]


def outside(r, a, b):

    G = r['G']; c = [int(v) for v in r['rhoC']]
    for h in SORT + REG:
        p, q, n = h; e = [n[0] * G[l] + n[1] * G[3 + l] + n[2] * G[6 + l] for l in range(3)]; X = [b[l] if e[l] > 0 else a[l] if e[l] < 0 else 1 for l in range(3)]
        if min(X) <= 0: continue
        num, den = q, p
        for v, k in list(zip(c, n)) + list(zip(X, e)):
            if k > 0: num *= v ** k; den *= T64 ** k
            elif k < 0: num *= T64 ** -k; den *= v ** -k
        if num < den: return 'sort' if h in SORT else h
    return None


def solve(r):
    a = tuple(max(x - y, 0) for x, y in zip(r['xA'], r['xB'])); b = tuple(x + y for x, y in zip(r['xA'], r['xB'])); st = dict(n=0, open=1, dp=0, kinds={}, bad=None, cw=False, old=False); t0 = time.time()
    def go(a, b, d):
        st['dp'] = max(st['dp'], d)
        hs = outside(r, a, b)
        if hs: st['open'] -= 1; st['kinds']['X'] = st['kinds'].get('X', 0) + 1; return ('out', a, b, hs)
        if time.time() - t0 > TMAX: st['bad'] = st['bad'] or (a, b, 'time limit of %d s per tube reached' % TMAX); return None
        c = P.piece(r, a, b); k, D = P.kill(c)
        if k: st['n'] += 1; st['open'] -= 1; st['kinds'][k] = st['kinds'].get(k, 0) + 1; return ('leaf', a, b, k, D, c)
        if st['n'] + st['open'] >= MAXP or d >= DMAX: st['bad'] = st['bad'] or (a, b, D); return None
        i = P.axisW(D) if D and CUTW and not st['old'] else None
        if i is not None: st['cw'] = True
        if i is None and D and 'two: value' in D: i = P.axisD(c, a, b, D)
        if i is None: w = P.weights(c) or [y - x for x, y in zip(a, b)]; i = w.index(max(w))
        m = (a[i] + b[i]) // 2; st['open'] += 1
        l = go(a, b[:i] + (m,) + b[i + 1:], d + 1)
        if l is None: return None
        q = go(a[:i] + (m,) + a[i + 1:], b, d + 1); return None if q is None else ('cut', a, b, i, m, l, q)
    if outside(r, a, b): return go(a, b, 0), st
    k, D = P.kill(r)
    if k: st['kinds'][k] = 1; return ('whole', a, b, k, D, r), st
    t = go(a, b, 0)
    if t is None and CUTW and st['cw'] and time.time() - t0 < TMAX / 2:
        s1 = dict(st, kinds=dict(st['kinds'])); st.update(n=0, open=1, dp=0, kinds={}, bad=None, old=True); t = go(a, b, 0)
        if t is None: st.update(s1)
    return t, st


if __name__ == '__main__':
    g = lambda r, a, i: r['rhoC'][i] / P.T64 * math.prod((v / P.T64) ** e for v, e in zip(a, r['G'][3 * i:3 * i + 3]))
    with open(sys.argv[2], 'w') as fo:
        for l in open(sys.argv[1]):
            r = json.loads(l); nm = '%sn%s' % (r['tag'], r['node']); t0 = time.time(); t, st = solve(r); q = ''
            if t is None:
                a, b, w = st['bad']; m = [(x + y) / 2 for x, y in zip(a, b)]
                q = w + ' at masses ' + ' '.join('%.5g' % g(r, m, i) for i in range(3)) + ' | least m3 %.5g | half widths of the box / tube %s' % (g(r, b, 2), ' '.join('%.3g' % ((y - x) / 2 / z) for x, y, z in zip(a, b, r['xB'])))
            fo.write('\t'.join([nm, 'ok' if t else 'no', str(st['n']), ','.join('%s:%d' % x for x in sorted(st['kinds'].items())), str(st['dp']), '%.2f' % (time.time() - t0), q]) + '\n'); fo.flush()
