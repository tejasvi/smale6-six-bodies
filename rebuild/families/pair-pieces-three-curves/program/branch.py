"""branch.py: the numbers of many records at once, out of the equations of their chart, their boxes and the 14 doubles of their roots.

A record encloses one solution branch z(p) (seven complex unknowns z, three real parameters p) of a polynomial system F(p, z) = 0 over a box with centre pc and half-widths h:
the Taylor polynomial of order three at the centre, an approximate inverse Y of dF/dz together with its first derivatives (centred differences), and 14 radii.
Given the root at the centre as 14 double numbers, everything but the radii follows in double precision; the steps of the arithmetic are in series.c, which gives the same digits on every processor. All numbers of a record are whole numbers in units of 2^-80."""
import os, re, sys, ctypes, shlex, subprocess, tempfile, shutil, itertools
import numpy as np
SC = 2 ** 80; HERE = os.path.dirname(os.path.abspath(__file__)); LIB = {}
WPOS = [(0, 0), (0, 1), (1, 1), (0, 2), (1, 2), (2, 2)]
C3POS = [(0, 0, 0), (0, 0, 1), (0, 1, 1), (0, 0, 2), (0, 1, 2), (0, 2, 2), (1, 1, 1), (1, 1, 2), (1, 2, 2), (2, 2, 2)]
MONO = sorted(set(m for d in range(4) for m in itertools.product(range(d + 1), repeat=3) if sum(m) == d), key=lambda m: (sum(m), [-x for x in m]))
IX = {m: i for i, m in enumerate(MONO)}


def _ix(p):
    m = [0, 0, 0]
    for t in p: m[t] += 1
    return IX[tuple(m)]


PAIRS = [(i, j, IX[s]) for i, a in enumerate(MONO) for j, b in enumerate(MONO) for s in [tuple(x + y for x, y in zip(a, b))] if sum(s) <= 3]      # the terms of a product of two polynomials
ORDER = [0] + [_ix((t,)) for t in range(3)] + [_ix(p) for p in WPOS] + [_ix(p) for p in C3POS]                                                      # the order of the 20 coefficients in a record
_ints = lambda xs: (ctypes.c_int * len(xs))(*xs)
_P, _O = [_ints(q) for q in zip(*PAIRS)], _ints(ORDER); OPS = {'cst': 0, 'var': 1, 'add': 2, 'sub': 3, 'mul': 4, 'neg': 5}
_d = lambda x: x.ctypes.data_as(ctypes.POINTER(ctypes.c_double))


def library(k):
    """series.c for k parameters, compiled with the instructions of this processor, else plain (the digits are the same). In the environment: CC = the C compiler (else cc), SERIES_LIB = a compiled library that is there already (for k other than 3 with k behind its name)"""
    if k in LIB: return LIB[k]
    so = os.environ.get('SERIES_LIB'); said = b''
    if so: LIB[k] = ctypes.CDLL(os.path.abspath(so) + ('' if k == 3 else str(k))); return LIB[k]
    d = tempfile.mkdtemp()
    try:
        for own in (['-march=native'], []):
            try: r = subprocess.run(shlex.split(os.environ.get('CC', 'cc')) + own + ['-std=c11', '-O2', '-ffp-contract=off', '-DK=%d' % k, '-shared', '-fPIC', '-o', d + '/series.so', HERE + '/series.c', '-lm'], stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            except FileNotFoundError: sys.exit('a C compiler is needed: cc, or its name in the environment, CC=..')
            if r.returncode == 0: LIB[k] = ctypes.CDLL(d + '/series.so'); return LIB[k]
            said = r.stdout
        sys.exit('series.c was not compiled:\n' + said.decode(errors='replace'))
    finally: shutil.rmtree(d)


# ------------------------------------------------ the equations: terms ('cst', re, im) | ('var', i) | ('add' | 'sub' | 'mul', a, b) | ('neg', a); var 0..2 = parameters, var 3..9 = unknowns
_CST, _VAR = re.compile(r'\s*\((-?\d+)\)\s*\((-?\d+)\)\)|\s*(-?\d+)\s+(-?\d+)\)'), re.compile(r'\s*(\d+)\)')


def term(s, i=0):
    """one Lean term (.op a b) or (CE.op a b) of the text s from place i: (term, place behind it)"""
    while s[i] in ' \n,': i += 1
    assert s[i] == '(', s[i:i + 40]
    j = i + (2 if s[i + 1] == '.' else 4); k = j
    while s[j].isalpha(): j += 1
    op = s[k:j]
    if op == 'cst':
        m = _CST.match(s, j); return ('cst', int(m[1] or m[3]), int(m[2] or m[4])), m.end()
    if op == 'var':
        m = _VAR.match(s, j); return ('var', int(m[1])), m.end()
    a = []
    for _ in range(1 if op in ('neg', 'conj') else 2):
        x, j = term(s, j); a.append(x)
    while s[j] in ' \n': j += 1
    assert s[j] == ')', s[j:j + 30]
    return (op,) + tuple(a), j + 1


def rows_at(text, i):
    """the list of terms [t, t, ..] that begins at the first [ from place i"""
    while text[i] != '[': i += 1
    i += 1; rows = []
    while True:
        while text[i] in ' \n,': i += 1
        if text[i] == ']': return rows
        x, i = term(text, i); rows.append(x)


class Chart:
    """a polynomial system (seven terms) as a straight list of steps, equal terms once"""
    def __init__(self, rows, k=3):
        self.k, S, seen, dep = k, [], {}, []

        def put(e):
            op = e[0]; q = (op, int(e[1]), int(e[2])) if op == 'cst' else (op, int(e[1])) if op == 'var' else (op,) + tuple(put(x) for x in e[1:])
            if q not in seen: seen[q] = len(S); S.append(q)
            return seen[q]
        row = [put(tuple(r)) for r in rows]; assert len(row) == 7
        for q in S: dep.append(False if q[0] == 'cst' else q[1] >= k if q[0] == 'var' else any(dep[x] for x in q[1:]))      # does a step depend on the unknowns?
        arg = lambda q, i: 0 if q[0] == 'cst' or len(q) <= i else q[i]; val = [v for q in S for v in ((q[1] / SC, q[2] / SC) if q[0] == 'cst' else (0.0, 0.0))]
        self.head = len(S), _ints([OPS[q[0]] for q in S]), _ints([arg(q, 1) for q in S]), _ints([arg(q, 2) for q in S]), (ctypes.c_double * len(val))(*val), _ints(row), bytes(dep), len(PAIRS), _P[0], _P[1], _P[2], _O


def numbers(chart, pc, h, z0, third, avx512):
    """pc, h: B x k doubles, z0: B x 14 doubles (7 real, then 7 imaginary parts); avx512: the kind of matrix routines the record was made with (S = 1, H = 0, see write.py).
    F: B x 14 x 20 (value, slopes, second and third order; without third B x 14 x (1 + k)), Y: B x 14 x 14, Y1: B x k x 14 x 14, whole numbers as doubles in units of 2^-80"""
    k, n = chart.k, len(z0); T, Y, Y1 = np.zeros((n, 7, 20, 2)), np.empty((n, 7, 7, 2)), np.empty((n, k, 7, 7, 2)); w = 20 if third else 1 + k; assert k == 3 or not third; z = np.empty((n, 7, 2)); z[:, :, 0] = z0[:, :7]; z[:, :, 1] = z0[:, 7:]
    pc, h = np.ascontiguousarray(pc, dtype=float), np.ascontiguousarray(h, dtype=float); assert pc.shape == h.shape == (n, k)
    if library(k).numbers(*chart.head, n, _d(pc), _d(h), _d(z), int(third), int(avx512), _d(T), _d(Y), _d(Y1)): sys.exit('a chart with too many steps for series.c')
    return np.concatenate([T[:, :, :w, 0], T[:, :, :w, 1]], axis=1), _real(Y), _real(Y1)


def _real(M):
    """a complex 7 x 7 table as a real 14 x 14 table"""
    R = np.empty(M.shape[:-3] + (14, 14)); R[..., :7, :7] = R[..., 7:, 7:] = M[..., 0]; R[..., :7, 7:] = -M[..., 1]; R[..., 7:, :7] = M[..., 1]
    return R


# ------------------------------------------------ the light form
def rounded(Y, Y1, shift=None):
    """the 14 rows of the inverse with its derivatives, rounded to 63 bits: shift (B), rows B x 14 x 56 as whole doubles; shift: other shifts than those that follow from the size of the numbers"""
    B = len(Y); U = np.empty((B, 14, 14, 4)); U[..., 0] = Y; U[..., 1:] = np.moveaxis(Y1, 1, -1); U = U.reshape(B, 14, 56)
    s = np.maximum(0, np.frexp(np.max(np.abs(U), axis=(1, 2)))[1] - 62) if shift is None else np.asarray(shift); y = np.ldexp(U, -s[:, None, None]); f = np.floor(y); return s, f + (y - f >= 0.5)
