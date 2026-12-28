#!/usr/bin/env python3
"""v5 = v4 with kernel v3 (wider range); v4 = v3 + (1) all three axes are compared; when the best one is already at HMIN the box fails (no useless cuts along the others); (2) a child
whose centre cannot be reached (branch curve next to it) is cut further, its children are reached from the last known zero; = tile_fast_v2 with a parameter LADDER 'DC,DY,LR,LM@cost;...' (cheapest first): a box is accepted with the cheapest
parameters that pass; if none passes it is halved along the axis whose two children are closest to passing with the strongest parameters.  A box that passes only with parameters dearer than twice the cheapest is also compared with its best
halving (children tested with the ladder) and the cheaper way is taken.  IN lines FROM..TO-1: {rows: path of the rows file, grp, c, h: exact strings, x: scaled zero at c, or at xc if given}.  OUT, one line per start box: {root, cells: [[c, h, x0, worst, prm]],
tree: [[c, h, axis]], fail, secs, tests}.  Certificates are made again at Lean emission (emit_fast_v2)."""
import gzip, json, os, sys, time
from fractions import Fraction as Q
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pk2fast_v3 as F
IN, OUT, LAD, HM, FR, TO = sys.argv[1:7]; MAXC = int(sys.argv[7]) if len(sys.argv) > 7 else 5000; FR, TO = int(FR), int(TO); HM = [Q(a) for a in HM.split(',')]; LAD = [([int(a) for a in s.split('@')[0].split(',')], float(s.split('@')[1])) for s in LAD.split(';')]; st = lambda t: [str(a) for a in t]
KS = {}   # every input line names its rows file: key 'rows' (absolute path)


def ker(law, i):
    if (law, i) not in KS: KS[(law, i)] = F.Kernel(law, *LAD[i][0])
    return KS[(law, i)]


def follow(K, x, p, q):
    p, q = np.array(p, float), np.array(q, float); t, h = 0., 1.
    while t < 1 - 1e-12:
        s = min(h, 1 - t)
        try: y, r = K.zero(p + (q - p) * (t + s), x, 12)
        except np.linalg.LinAlgError: y, r = x, 9.
        if not r < 1e-10 or np.max(np.abs(y - x) / np.maximum(1, np.abs(x))) > .15:
            h = s / 2
            if h < 1e-3: return None
            continue
        x, t = y, t + s; h = min(1., 2 * h)
    return x


def test(law, i, c, h, x):
    global NT; NT += 1
    try: r = ker(law, i).cell([float(a) for a in c], [float(a) for a in h], x)
    except np.linalg.LinAlgError: r = dict(rc=2, worst=np.inf)
    return r['rc'] == 0, float(r['worst']) if np.isfinite(r['worst']) else 1e30


def move(K, c, h, x, a):
    o = 0.
    for s in (1, -1):
        q = [float(b) for b in c]; q[a] += s * float(h[a]) * .98; y = follow(K, x, [float(b) for b in c], q)
        if y is None: return 9e9
        o = max(o, float(np.max(np.abs(y - x) / np.maximum(1, np.abs(x)))))
    return o


def grade(law, c, h, x):
    """(index of the cheapest passing parameters or None, worst with the strongest)"""
    ok, w = test(law, len(LAD) - 1, c, h, x)
    if not ok: return None, w
    for i in range(len(LAD) - 1):
        o, v = test(law, i, c, h, x)
        if o: return i, v
    return len(LAD) - 1, w


def halve(law, c, h, x, ref):
    """best halving over all axes: (axis, [(c, h, x or None, grade, worst)] * 2); the zeros of the children are followed from the centre of the box, or from ref = (point, zero) when the centre is not reachable"""
    K = ker(law, 0); opt = []; p0, x0 = (c, x) if x is not None else ref
    for a in range(3):
        hh = list(h); hh[a] /= 2; ch = []
        for s in (1, -1):
            k = list(c); k[a] += s * hh[a]; y = follow(K, x0, [float(b) for b in p0], [float(b) for b in k])
            if y is None: ch.append((tuple(k), tuple(hh), None, None, 1e30)); continue
            g, w = grade(law, k, hh, y); ch.append((tuple(k), tuple(hh), y, g, w))
        opt.append((a, ch))
    sc = [sum(LAD[q[3]][1] / LAD[-1][1] - 3 if q[3] is not None else np.log(max(min(q[4], 1e30), 1.)) for q in ch) for a, ch in opt]
    if min(sc) < 65: return opt[int(np.argmin(sc))]
    if x is None: return opt[int(np.argmax([float(b) for b in h[:2]]))]  # nothing testable around an unreachable centre: cut the wider of the first two axes
    return opt[int(np.argmax([move(K, c, h, x, a) for a in range(3)]))]


L = gzip.open(IN, 'rt') if IN.endswith('.gz') else open(IN)
with open(OUT + '.part', 'w') as fo:
    for n, l in enumerate(L):
        if n < FR or n >= TO: continue
        d = json.loads(l); t0 = time.time(); NT = 0; law = d['rows']; c = tuple(Q(a) for a in d['c']); h = d['h']; h = tuple(Q(a) for a in (h if isinstance(h, list) else [h] * 3)); x = np.array([complex(u, w) for u, w in d['x']]); cells, tree, fail, stack = [], [], [], []
        if 'xc' in d: x = follow(ker(law, 0), x, [float(Q(a)) for a in d['xc']], [float(a) for a in c])
        if x is None: fail.append([st(c), st(h), 'lost at the start'])
        else: g, w = grade(law, c, h, x); stack = [(c, h, x, g, w)]
        stack = [q + (None,) for q in stack]
        while stack:
            c, h, x, g, w, ref = stack.pop(); hv = None
            if g is not None and LAD[g][1] > 2 * LAD[0][1]:
                hv = halve(law, c, h, x, ref)
                if any(q[3] is None for q in hv[1]) or sum(LAD[q[3]][1] for q in hv[1]) >= LAD[g][1]: hv = None
            if g is not None and hv is None: cells.append([st(c), st(h), [[a.real, a.imag] for a in x], round(w, 4), LAD[g][0]]); continue
            if len(cells) + len(stack) >= MAXC or all(h[a] / 2 < HM[a] for a in range(3)): fail.append([st(c), st(h), 'worst %.3g' % w]); continue
            a, ch = hv or halve(law, c, h, x, ref)
            if h[a] / 2 < HM[a]: fail.append([st(c), st(h), '%s at hmin' % ('lost' if x is None else 'worst %.3g' % w)]); continue
            tree.append([st(c), st(h), a]); nr = (c, x) if x is not None else ref; stack += [q + (nr,) for q in ch]
        dt = time.time() - t0; cnt = [sum(1 for q in cells if q[4] == p[0]) for p in LAD]; fo.write(json.dumps(dict(n=n, root={k: v for k, v in d.items() if k not in ('x', 'xc')}, cells=cells, tree=tree, fail=fail, secs=round(dt, 1), tests=NT)) + '\n'); fo.flush()
        print('%d %s %s c %s h %s: cells %d %s splits %d fails %d tests %d secs %.1f' % (n, os.path.basename(law), d.get('grp', d.get('fold', '')), ','.join(d['c']), ','.join(st(h if False else tuple(Q(a) for a in (d['h'] if isinstance(d['h'], list) else [d['h']] * 3)))), len(cells), cnt, len(tree), len(fail), NT, dt), flush=True)
os.replace(OUT + '.part', OUT); print('END')
