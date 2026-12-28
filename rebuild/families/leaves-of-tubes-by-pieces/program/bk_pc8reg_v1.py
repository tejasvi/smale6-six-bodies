import sys, os, json, math, time
sys.dont_write_bytecode = True
import pc_emit_v8 as P
M3 = int(os.environ.get('M3MAX', '264')); MAXP = P.MAXP; DMAX = int(os.environ.get('DMAX', '12')); CUTW = P.CUTW; T64 = 1 << 64


def outside(r, a, b):

    e = r['G'][6:9]; n = int(r['rhoC'][2]); d = T64 * M3
    for k in range(3):
        v = b[k] if e[k] < 0 else a[k]
        if e[k] < 0: n *= T64 ** -e[k]; d *= v ** -e[k]
        else: n *= v ** e[k]; d *= T64 ** e[k]
    return n > d


def solve(r):
    a = tuple(max(x - y, 0) for x, y in zip(r['xA'], r['xB'])); b = tuple(x + y for x, y in zip(r['xA'], r['xB'])); st = dict(n=0, open=1, dp=0, kinds={}, bad=None, cw=False, old=False)
    def go(a, b, d):
        st['dp'] = max(st['dp'], d)
        if outside(r, a, b): st['open'] -= 1; st['kinds']['X'] = st['kinds'].get('X', 0) + 1; return ('out', a, b)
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
    k, D = P.kill(r)
    if k: st['kinds'][k] = 1; return ('whole', a, b, k, D, r), st
    t = go(a, b, 0)
    if t is None and CUTW and st['cw']:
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
