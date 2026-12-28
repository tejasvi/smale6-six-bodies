import sys, os, json, time
sys.dont_write_bytecode = True; HERE = os.path.dirname(os.path.abspath(__file__)); os.environ['BOTH'] = '1'
import bk_pc8reg_v5 as R5
P = R5.P
import numpy as np, bk_pts_v1 as PT
_a = sys.argv; sys.argv = ['x']; import hkill_emit_v8g as N3, fast_search_v8g as FS; sys.argv = _a
MAXP = int(os.environ.get('MAXP9', '32')); DMAX = int(os.environ.get('DMAX9', '7')); TMAX = float(os.environ.get('TMAX9', '400')); KEYS = ('xA', 'xB', 'uPolys', 'rhoC', 'ucR', 'ucI', 'lam', 'rd', 'ell', 'G', 'E')
import bk_pc9reg_v2 as _R2
cheap_ok, old_axis, tail_axis = _R2.cheap_ok, _R2.old_axis, _R2.tail_axis
GMP = _R2.GMP
if GMP:
    import nkmirror_v1 as _K
    _pm = _K.pmul
    def _pmul(L, MASK, x, y): r = _pm(L, MASK, x, y); return (int(r[0]), int(r[1])) + tuple(r[2:])
    _K.pmul = _pmul


def norm(c):
    d = dict(c)
    for k in KEYS: d[k] = [int(v) for v in c[k]]
    d['degUsed'] = int(c['degUsed']); return d


def whole(r):

    r = norm(r); a = tuple(max(x - y, 0) for x, y in zip(r['xA'], r['xB'])); b = tuple(x + y for x, y in zip(r['xA'], r['xB'])); q = {}
    if cheap_ok(r, a, b) > 0:
        k, D = P.kill(r)
        if k: return k, q
    B_ = FS.Box(r)
    if B_.m is None: return None, 'start'
    for s in 'WX':
        n, c, d = B_.side(s); q[s] = round(float(n), 2)
        if d is None: return None, q
    return 'N', q


def solve(r):
    r = norm(r); a0 = tuple(max(x - y, 0) for x, y in zip(r['xA'], r['xB'])); b0 = tuple(x + y for x, y in zip(r['xA'], r['xB'])); st = dict(n=0, open=1, dp=0, kinds={}, bad=None, runs=0); t0 = time.time(); bx = {}
    def count(q): st['kinds'][q] = st['kinds'].get(q, 0) + 1
    def piece(a, b): return r if (a, b) == (a0, b0) else P.piece(r, a, b)
    def box(a, b):
        if (a, b) not in bx: bx[a, b] = FS.Box(piece(a, b))
        return bx[a, b]
    def half(a, b, k): m = (a[k] + b[k]) // 2; return (a, b[:k] + (m,) + b[k + 1:]), (a[:k] + (m,) + a[k + 1:], b)
    def stop(a, b, w):
        if st['bad'] is None: st['bad'] = (a, b, w)
        return None
    def go(a, b, d, hint):
        st['dp'] = max(st['dp'], d); hs = R5.outside(r, a, b)
        if hs: st['open'] -= 1; count('X'); return ('out', a, b, hs)
        old = None
        if cheap_ok(r, a, b) > 0:
            c = piece(a, b); k, D = P.kill(c)
            if k: st['n'] += 1; st['open'] -= 1; count(k); return ('leaf', a, b, k, D, c)
            try: old = old_axis(c, a, b, D)
            except Exception: old = None
        B_ = box(a, b); q = {}
        if B_.m is not None:
            for s in 'WX':
                q[s] = B_.side(s, hint.get(s, ()))
                if q[s][2] is None: break
            if len(q) == 2 and all(q[s][2] is not None for s in q):
                o = B_.pack(q); st['n'] += 1; st['open'] -= 1; st['runs'] += B_.runs; bx.pop((a, b)); count('N'); return ('leaf', a, b, 'N', o, B_.c)
        s = next((s for s in 'WX' if s in q and q[s][2] is None), None); w = 'start refused%s' % B_.why[:80] if s is None else 'solution %s number %.2f candidate %s' % (s, q[s][0], q[s][1])
        if time.time() - t0 > TMAX: return stop(a, b, 'time limit; ' + w)
        if st['n'] + st['open'] >= MAXP or d >= DMAX: return stop(a, b, w)
        nh = {j: ((q[j][1],) if q[j][1] else ()) + tuple(x for x in hint.get(j, ()) if x != q[j][1])[:1] for j in q}
        for j in hint: nh.setdefault(j, hint[j])
        k = None
        if s is not None and q[s][0] < 19:
            sc = []
            for j in range(3):
                z = [0.0 if R5.outside(r, *h) else box(*h).exact(s, q[s][1])[0] if box(*h).m is not None else 30. for h in half(a, b, j)]; sc.append((-sum(x < 1 for x in z), max(z), sum(z), -(b[j] - a[j]) / r['xB'][j], j))
            g = min(sc)
            if g[1] < 19 or g[0] < 0: k = g[4]
            if d == 0: st['numbers'] = (round(q[s][0], 3), [round(x[1], 3) for x in sc])
            for j in range(3):
                if j != k:
                    for h in half(a, b, j):
                        if h in bx: st['runs'] += bx.pop(h).runs
        if k is None: k = old if old is not None else max(range(3), key=lambda j: (b[j] - a[j]) / r['xB'][j])
        st.setdefault('axis', k); st['runs'] += B_.runs; bx.pop((a, b), None); L, H = half(a, b, k); st['open'] += 1; m = L[1][k]; l = go(L[0], L[1], d + 1, nh)
        if l is None: return None
        h = go(H[0], H[1], d + 1, nh); return None if h is None else ('cut', a, b, k, m, l, h)
    t = go(a0, b0, 0, {})
    if t is not None and t[0] == 'leaf': t = ('whole',) + t[1:]
    return t, st


if __name__ == '__main__':
    from multiprocessing import get_context
    def work(l):
        c = json.loads(l); t0 = time.time()
        try: t, st = solve(c)
        except Exception as e: return (c.get('tag', '-'), c['node'], 'ERROR', 0, 0, '-', '%.1f' % (time.time() - t0), repr(e)[:200])
        return (c.get('tag', '-'), c['node'], 'closed' if t is not None else 'open', st['n'], st['dp'], json.dumps(st['kinds']), '%.1f' % (time.time() - t0), '' if t is not None else str(st['bad'][2])[:120] + ' axis %s numbers %s' % (st.get('axis'), st.get('numbers')))
    L = [l for l in open(sys.argv[1]) if l.strip()]; n = [0, 0]; print('tubes', len(L), 'gmpy2', GMP, flush=True)
    with get_context('fork').Pool(int(sys.argv[3])) as p, open(sys.argv[2], 'w') as f:
        for r in p.imap_unordered(work, L): n[0] += 1; n[1] += r[2] == 'closed'; print(*r, sep='\t', file=f, flush=True)
    print('tubes %d closed %d' % tuple(n))
