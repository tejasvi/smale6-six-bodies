"""make.py MODULE OUT: the Lean text of MODULE (MmwT_<place>_c<number>, certificates, or MmwT_<place>_f<number>, closed tiles) at OUT/MODULE.lean.
make.py LIST OUT: the texts of all names in the file LIST (one a line), PROCESSES=<n> parts at a time.
data/<box>.xz: all numbers of the certificates of one mass box, data/closings/<box>.xz: those of its closed tiles, data/stored/<box>.xz: a few texts as they are (see README.md)."""
import collections, functools, json, lzma, os, re, sys
from concurrent.futures import ProcessPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(HERE), 'data'); sys.path.insert(0, HERE)


@functools.lru_cache(1)
def table(box):
    """the rows of all files of a mass box: {(place, number of the file): (box numbers, first row, rows, where its digits stand)}, a function that gives one row and one that gives the digits"""
    import numpy as np
    b = lzma.open(os.path.join(DATA, box + '.xz')).read(); i = b.index(b'\n'); H = json.loads(b[:i]); b = b[i + 1:].replace(b'\x1b3', b'.').replace(b'\x1b2', b'@').replace(b'\x1b1', b'\x1b'); p = 0; A = {}          # the bytes 27, 64, 46 are written as 27 49, 27 50, 27 51
    for k, shape, ty in H['arrays']:          # the bytes of the numbers lie apart: first all first bytes, then all second bytes, ..
        t = np.dtype(ty); n = 1
        for v in shape: n *= v
        raw = np.frombuffer(b, np.uint8, n * t.itemsize, p); p += n * t.itemsize; A[k] = np.frombuffer(raw.reshape(t.itemsize, -1).T.tobytes(), t).reshape(shape)
    own = np.unpackbits(A['own'])[:A['code'].size].astype(bool); six = np.cumsum(own) - 1; num, cell = np.cumsum(A['number'].astype(np.int64)), np.cumsum(A['cell'].astype(np.int64)); X, p, f, s, w, u = {}, 0, 0, 0, 0, 0

    def wide(k, q): return [int(v) + (int(u) << 60) for v, u in zip(A[k][:, q], A[k + '_above'][:, q] if k + '_above' in A else [0] * 5)]

    def row(q):
        c = int(A['code'][q]); l = wide('bounds', q); z = A['start'][:, q] / 2.0 ** 14
        while l and not l[-1]: l.pop()
        return (int(num[q]), c // 15 > 3, c // 5 % 3, c % 5, tuple(int(v) for v in A['cells'][:, cell[q]]), [v << 30 for v in wide('discs', q)], tuple(int(v) << 30 for v in A['sixth'][:, six[q]]) if own[q] else None,
                wide('radii', q), wide('lower', q), l, c // 15, [complex(z[2 * k], z[2 * k + 1]) for k in range(5)])
    for t, i, j, k in H['places']:
        for n in (k if isinstance(k, list) else range(k)):
            m, ns, nw = (int(A[q][f]) for q in ('count', 'sides_of', 'parts_of')); nb = int(A['parts_long'][w:w + nw].sum()); X[t, n] = (i, j, p, m, s, ns, w, nw, u); p += m; s += ns; w += nw; u += nb; f += 1

    def digits(s, ns, w, nw, u):
        """what does not follow from the numbers of a file: {(row, polynomial, part, monomial): 0 down, 1 up} and {(row, polynomial, part): record}"""
        o = {(v >> 17, v >> 9 & 255, v >> 8 & 1, v >> 1 & 127): v & 1 for v in map(int, A['sides'][s:s + ns])}
        for q in range(w, w + nw): v, k = int(A['parts_key'][q]), int(A['parts_long'][q]); o[v >> 7, v >> 1 & 63, v & 1] = int.from_bytes(A['parts'][u:u + k].tobytes(), 'little'); u += k
        return o
    return X, row, digits, num


def put(out, name, text):          # whole, by one step: several calls may write into the same folder
    q = os.path.join(out, name + '.lean'); open(q + '.%d' % os.getpid(), 'w').write(text); os.replace(q + '.%d' % os.getpid(), q)


@functools.lru_cache(1)
def stored(box):
    """the texts of the few files that do not come out of their numbers: a line with names and lengths, then the texts"""
    f = os.path.join(DATA, 'stored', box + '.xz')
    if not os.path.exists(f): return {}
    b = lzma.open(f).read(); i = b.index(b'\n'); p = i + 1; o = {}
    for n, k in json.loads(b[:i]): o[n] = b[p:p + k].decode(); p += k
    return o


@functools.lru_cache(1)
def closings(box):
    """{place: {number of the file: groups}}, and for every place which file holds which certificate"""
    f = os.path.join(DATA, 'closings', box + '.xz')
    return json.loads(lzma.open(f).read()) if os.path.exists(f) else {}


@functools.lru_cache(4)
def files_of(box, place):          # number of a certificate: number of the file that holds it
    X, row, digits, num = table(box); return {int(c): n for (t, n), w in X.items() if t == place for c in num[w[2]:w[2] + w[3]]}


def box(a):
    """the wanted files of one mass box"""
    import pieces
    code, names, out = a; X, row, digits, _ = table(code); bad = []
    for n in names:
        if n in stored(code): put(out, n, stored(code)[n]); continue
        m = re.fullmatch(r'MmwT_(.+)_([cf])(\d+)', n)
        if m and m.group(2) == 'f':
            import closing
            g = closings(code).get(m.group(1), {}).get(m.group(3))
            if not g: bad.append('no such module in the table: ' + n); continue
            G = closing.unfold(g); N = files_of(code, m.group(1)); put(out, n, closing.text(m.group(1), *(int(v.replace('p', '').replace('m', '-')) for v in (code[:3], code[3:])), sorted({N[c] for q in G for c in q[1]}), G)); continue
        w = X.get((m.group(1), int(m.group(3)))) if m else None
        if not w: bad.append('no such module in the table: ' + n); continue
        i, j, p, k = w[:4]; pieces.load(i, j); put(out, n, pieces.text(m.group(1), i, j, [row(q) for q in range(p, p + k)], digits(*w[4:])))
    return bad


if __name__ == '__main__':
    OUT = os.path.abspath(sys.argv[2]); NAMES = [l.split()[0] for l in open(sys.argv[1]) if l.strip()] if os.path.isfile(sys.argv[1]) else [sys.argv[1]]; os.makedirs(OUT, exist_ok=True); W = collections.defaultdict(list)
    for n in NAMES: W[n[5:11]].append(n)
    none = [W[b][0] for b in W if not os.path.exists(os.path.join(DATA, b + '.xz'))]
    if none: sys.exit('no such module in the table: ' + ' '.join(sorted(none)[:5]))
    J = [(b, W[b][i:i + 200], OUT) for b in sorted(W) for i in range(0, len(W[b]), 200)]; P = int(os.environ.get('PROCESSES') or 1)
    if P == 1 or len(J) == 1: bad = [e for a in J for e in box(a)]
    else:
        with ProcessPoolExecutor(P) as E: bad = [e for r in E.map(box, J) for e in r]
    for e in bad: print(e, file=sys.stderr)
    sys.exit(1 if bad else 0)
