#!/usr/bin/env python3
# make.py: writes the chunk files of the seam trees, HS2Ch<base point><variant><sub-box>[_<path>], out of the tables in data/
#   python3 make.py MODULE OUT        the Lean text of MODULE into the folder OUT
#   python3 make.py @FILE OUT         the modules that FILE names, one a line
#   python3 make.py --all OUT [JOBS]  all files
#   python3 make.py --list            the names of all modules
import os, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(HERE, '..', 'data'); sys.path.insert(0, HERE)
import chunk_text, leaf_numbers as numbers, root_chain
sys.setrecursionlimit(10000)
if hasattr(sys, 'set_int_max_str_digits'): sys.set_int_max_str_digits(0)
TOP = 3 << 47; HEX = '0123456789abcdef'


def unpacked(name):
    p = subprocess.Popen(['zstd', '-dcq', os.path.join(DATA, name)], stdout=subprocess.PIPE)
    for l in p.stdout: yield l.decode()
    if p.wait(): raise SystemExit('zstd could not read data/' + name)


class Point:
    """constants of one base point: x2 = a/b, x3 = c/d"""
    _all = None; lines = None

    def __init__(self, name):
        if Point._all is None:
            Point._all = {l.split('\t')[0]: l.rstrip('\n').split('\t') for l in open(os.path.join(DATA, 'points.tsv'), encoding='utf-8') if l[0] != '#'}; Point.order = list(Point._all)
        f = Point._all[name]; self.name = name; self.place = tuple(int(x) for x in f[1:5]); self.head = f[5] == '1'; self.whole = {}
        for g in f[6:]:
            v = [int(x) for x in g.split()]; self.whole[v[0]] = v[1:]
        self.matrix = {}; self.rows = None

    def constants(self, var, P):
        """nine constants, their errors, kappa and its error, whole numbers in units of 2^-P"""
        v = self.whole[P]; s2 = 1 if var[0] == 't' else -1; s3 = 1 if var[1] == 't' else -1; S = 2 << P
        k = ((s2 * v[0], s2 * v[1]), (v[2], v[3]), (s3 * v[4], s3 * v[5]), (v[6], v[7]), (S, v[8]), (S, v[9]), (S, -v[8]), (S, -v[9]), (v[10], 0))
        return k, (v[11], v[12], v[13], v[14], v[15], v[16], v[15], v[16], v[17]), v[18], v[19]

    def matrices(self, var):
        """for each power of r the coefficients of t^16 .. t^0"""
        if var not in self.matrix:
            if Point.lines is None: Point.lines = dict(l.rstrip('\n').split('\t') for l in unpacked('matrices.tsv.zst'))
            v = [float(x) for x in Point.lines[self.name + var].split()]
            self.matrix[var] = [[(v[34 * i + 2 * j], v[34 * i + 2 * j + 1]) for i in range(16, -1, -1)] for j in range(17)]
        return self.matrix[var]

    def table(self):
        if self.rows is None:
            self.rows = {l[:5]: l.rstrip('\n').split('\t') for l in unpacked('trees-%s.tsv.zst' % self.name)}
        return self.rows


def tree_of(s):
    """prefix form -> nested tuples; J joins four files, P four quarters of one file; a sheet leaf gets its number in the row"""
    pos = 0; leaf = 0

    def node():
        nonlocal pos, leaf
        c = s[pos]; pos += 1
        if c in 'PJ': return (c, node(), node(), node(), node())
        if c == 'S': leaf += 1; return ('S', leaf - 1)
        return (c,)
    t = node()
    if pos != len(s): raise ValueError('tree')
    return t


def square(k, path=''):
    w = TOP >> 4; x = -TOP + (2 * (k >> 4) + 1) * w; y = -TOP + (2 * (k & 15) + 1) * w
    for c in path:
        w >>= 1; i = int(c); x += w if i > 1 else -w; y += w if i & 1 else -w
    return x, y, w


class Row:
    """one sub-box: trees, order of the solutions, kinds, exceptions, known solutions"""

    def __init__(self, point, f):
        self.point = point; self.var = f[0][:2]; self.k = int(f[0][2:]); self.tree = tree_of(f[1]); self.orders = f[2].split(','); self.kinds = f[3].split(','); self.off = {}; self.roots = {}; self.most = {}
        for x in f[4].split():
            a, b = x[1:].split(':')
            if x[0] == 'd': self.off.setdefault(int(a), []).append((HEX.index(b[0]), 'xyuv'.index(b[1]), int(b[2:])))
            elif x[0] == 'r': self.roots.setdefault(int(a), []).append(tuple(int(v) for v in b.split('/')))
            else: self.most[a] = int(b)

    def modules(self, t=None, path=''):
        t = t or self.tree; yield path, t
        if t[0] == 'J':
            for i in range(4): yield from self.modules(t[1 + i], path + str(i))

    def leaf(self, i, x, y, w):
        p = self.point; mine = numbers.lines(p.matrices(self.var), x, y); L = []
        for c in self.orders[i].ljust(16, '0'): L.append(list(mine.pop(HEX.index(c))))
        for j, q, d in self.off.get(i, ()): L[j][q] += d << (24 if q < 2 else 32)
        K, E, kappa, kappaE = p.constants(self.var, 48); RT = numbers.side(w); r = numbers.radii(K, tuple((abs(a[0]) + abs(a[1]) + e, e) for a, e in zip(K, E)), x, y, RT, L)
        kinds = iter(self.kinds[i] or '1' * 16); nodes = []; known = iter(self.roots.get(i, ())); entries = []
        for j in range(16):
            kind = 0 if numbers.outside(*L[j], RT, r[j]) else int(next(kinds)); rho = numbers.up16(r[j]); nodes.append(tuple(L[j]) + (rho, kind))
            if kind == 3:
                k, lift, n = next(known); RV = -(-(rho * numbers.ONE + (abs(L[j][2]) + abs(L[j][3])) * RT) // numbers.ONE)
                entries.append((j, k, RV, lift, root_chain.steps({P: p.constants(self.var, P) for P in p.whole}, lift, (x, y), L[j][:2], RT, RV, n)))
        return ('S', str(numbers.packed(nodes)), tuple(entries))

    def filled(self, t, x, y, w):
        if t[0] == 'P': h = w >> 1; return ('P',) + tuple(self.filled(t[1 + i], x + (h if i > 1 else -h), y + (h if i & 1 else -h), h) for i in range(4))
        return self.leaf(t[1], x, y, w) if t[0] == 'S' else t

    def name(self, path): return 'HS2Ch%s%s%03d' % (self.point.name, self.var, self.k) + ('_' + path if path else '')

    def text(self, path, t):
        full = None if t[0] == 'J' else self.filled(t, *square(self.k, path))
        return chunk_text.text(self.name(path), self.point.place, self.point.head, full, self.most.get(path or '-', 1))


_points = {}


def point(name):
    if name not in _points: _points[name] = Point(name)
    return _points[name]


def points(): Point(next(l.split('\t')[0] for l in open(os.path.join(DATA, 'points.tsv'), encoding='utf-8') if l[0] != '#')); return Point.order


def module_text(module):
    L, var, k, path = chunk_text.split_name(module); r = Row(point(L), point(L).table()['%s%03d' % (var, k)])
    for p, t in r.modules():
        if p == path: return r.text(p, t)
    raise SystemExit('no such module: ' + module)


def put(out, module, text):
    p = os.path.join(out, '.%s.part%d' % (module, os.getpid()))
    with open(p, 'w', encoding='utf-8', newline='\n') as f: f.write(text)
    os.replace(p, os.path.join(out, module + '.lean'))


def box_job(a):
    """all files of one sub-box: [(module, text)]"""
    L, f = a; r = Row(point(L), f); return [(r.name(p), r.text(p, t)) for p, t in r.modules()]


def write_box(a):
    n = 0
    for m, t in box_job(a[:2]): put(a[2], m, t); n += 1
    return n


def main():
    a = sys.argv[1:]
    if a == ['--list']:
        for L in points():
            for f in point(L).table().values():
                r = Row(point(L), f)
                for p, t in r.modules(): print(r.name(p))
        return
    if len(a) < 2: raise SystemExit('make.py MODULE OUT | @FILE OUT | --all OUT [JOBS] | --list')
    os.makedirs(a[1], exist_ok=True)
    if a[0] == '--all':
        import multiprocessing; n = 0
        with multiprocessing.Pool(int(a[2]) if len(a) > 2 else os.cpu_count()) as pool:
            for x in pool.imap_unordered(write_box, ((L, f, a[1]) for L in points() for f in point(L).table().values()), 4): n += x
        print(n, 'files written'); return
    names = [l.strip() for l in open(a[0][1:], encoding='utf-8') if l.strip()] if a[0][0] == '@' else [a[0]]
    for m in names: put(a[1], m, module_text(m))
    print(len(names), 'files written')


if __name__ == '__main__':
    main()
