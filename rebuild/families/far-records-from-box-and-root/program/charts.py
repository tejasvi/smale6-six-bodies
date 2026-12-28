"""charts.py: the equations of a chart as a straight list of steps, handed to series.c, which computes the numbers of its records."""
import os, sys, json, ctypes, itertools, tempfile, subprocess, hashlib
from array import array
SC = 2 ** 80
WPOS = [(0, 0), (0, 1), (1, 1), (0, 2), (1, 2), (2, 2)]                                                                     # order of the second order numbers of a record
C3POS = [(0, 0, 0), (0, 0, 1), (0, 1, 1), (0, 0, 2), (0, 1, 2), (0, 2, 2), (1, 1, 1), (1, 1, 2), (1, 2, 2), (2, 2, 2)]      # and of the third order ones
MONO = sorted(set(m for d in range(4) for m in itertools.product(range(d + 1), repeat=3) if sum(m) == d), key=lambda m: (sum(m), [-x for x in m]))
IX = {m: i for i, m in enumerate(MONO)}
PAIRS = [(i, j, IX[s]) for i, a in enumerate(MONO) for j, b in enumerate(MONO) for s in [tuple(x + y for x, y in zip(a, b))] if sum(s) <= 3]


def _ix(p):
    m = [0, 0, 0]
    for t in p: m[t] += 1
    return IX[tuple(m)]


ORDER = [0] + [_ix((t,)) for t in range(3)] + [_ix(p) for p in WPOS] + [_ix(p) for p in C3POS]      # the 20 coefficients in the order of a record
AT = {m: 4 + ORDER[4:].index(IX[m]) for m in MONO if sum(m) >= 2}                                   # monomial -> its place there
_I = lambda xs: (ctypes.c_int * len(xs))(*xs)
_P = [_I(q) for q in zip(*PAIRS)]; _O = _I(ORDER); OPS = {'cst': 0, 'var': 1, 'add': 2, 'sub': 3, 'mul': 4, 'neg': 5}


def library():
    """series.c, compiled once: with the instructions of this processor, else plain (the digits are the same). CC = another compiler, SERIES_LIB = a library that is already there"""
    so = os.environ.get('SERIES_LIB')
    if not so:
        src = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'series.c'); cc = os.environ.get('CC', 'cc'); flags = ['-std=c11', '-O2', '-ffp-contract=off', '-shared', '-fPIC']
        tag = hashlib.sha256(open(src, 'rb').read() + open(os.path.join(os.path.dirname(src), 'fused_exact.h'), 'rb').read() + repr((cc, flags)).encode()).hexdigest()[:16]; so = os.path.join(tempfile.gettempdir(), 'series-%s-%d.so' % (tag, os.getuid())); t = '%s.%d' % (so, os.getpid())
        if not os.path.exists(so):
            if subprocess.run([cc, '-march=native'] + flags + ['-o', t, src, '-lm'], stderr=subprocess.DEVNULL).returncode: subprocess.run([cc] + flags + ['-o', t, src, '-lm'], check=True)
            os.replace(t, so)
    L = ctypes.CDLL(so); L.numbers.restype = ctypes.c_int; return L


class Chart:
    def __init__(self, rows):
        S, seen = [], {}

        def put(e):
            op = e[0]; q = (op, int(e[1]), int(e[2])) if op == 'cst' else (op, int(e[1])) if op == 'var' else (op,) + tuple(put(x) for x in e[1:])
            if q not in seen: seen[q] = len(S); S.append(q)
            return seen[q]
        row = [put(r) for r in rows]; assert len(row) == 7; dep = []      # does a step depend on the unknowns?
        for q in S: dep.append(q[0] != 'cst' and (q[1] >= 3 if q[0] == 'var' else any(dep[x] for x in q[1:])))
        val = (ctypes.c_double * (2 * len(S)))(*[v for q in S for v in ((q[1] / SC, q[2] / SC) if q[0] == 'cst' else (0.0, 0.0))])
        two = lambda q, k: 0 if q[0] == 'cst' or len(q) <= k else q[k]
        self.head = len(S), _I([OPS[q[0]] for q in S]), _I([two(q, 1) for q in S]), _I([two(q, 2) for q in S]), val, _I(row), bytes(dep), len(PAIRS), _P[0], _P[1], _P[2], _O


LIB = []


def numbers(chart, pc, h, z0, third, sky, last=None):
    """pc, h: 3 whole numbers in units of 2^-80 a record, z0: 14 doubles a record (7 real, then 7 imaginary parts); for each record F (14 rows of 20 or, without third, 4 numbers), Y (14 rows of 14), Y1 (3 x 14 x 14), whole numbers in units of 2^-80.
    last: for each record a list of (place, difference): last digits that do not follow from the root, because a small part of it lost its low bits when it was written in units of 2^-80; places run through the 7 x 20 pairs of F, the 7 x 7 pairs of Y and the 3 x 7 x 7 pairs of Y1"""
    if not LIB: LIB.append(library())
    n = len(z0); D = lambda xs: (ctypes.c_double * len(xs))(*xs); T, Y, Y1 = ((ctypes.c_double * (n * k))() for k in (280, 98, 294))
    if LIB[0].numbers(*chart.head, n, D([x / SC for q in pc for x in q]), D([x / SC for q in h for x in q]), D([v for z in z0 for j in range(7) for v in (z[j], z[7 + j])]), int(third), int(sky), T, Y, Y1): raise SystemExit('a chart with too many steps')
    T, Y, Y1 = [int(x) for x in T], [int(x) for x in Y], [int(x) for x in Y1]; w = 20 if third else 4; o = []
    for q, x in enumerate(last or ()):
        for i, d in x: M, i, k = (T, i, 280) if i < 280 else (Y, i - 280, 98) if i < 378 else (Y1, i - 378, 294); M[k * q + i] += d

    def real(M, o):      # a 7 x 7 table of pairs as a real 14 x 14 table
        a = [M[o + 14 * j:o + 14 * j + 14:2] for j in range(7)]; b = [M[o + 14 * j + 1:o + 14 * j + 14:2] for j in range(7)]
        return [a[j] + [-x for x in b[j]] for j in range(7)] + [b[j] + a[j] for j in range(7)]
    for q in range(n): o.append(([T[280 * q + 40 * j + s:280 * q + 40 * j + s + 2 * w:2] for s in (0, 1) for j in range(7)], real(Y, 98 * q), [real(Y1, 294 * q + 98 * t) for t in range(3)]))
    return o


def charts(path):
    """name of a chart -> Chart, built when it is asked for"""
    J = json.load(open(path)); K = {}

    def get(c):
        if c not in K: K[c] = Chart(J[c])
        return K[c]
    return get
