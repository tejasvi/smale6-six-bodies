"""branch.py: the numbers of many records at once, out of the equations of their chart, their boxes and the 14 doubles of their roots. The steps of the arithmetic are in series.c.

A record encloses one solution branch z(p) (seven complex unknowns z, three real parameters p, in one old chart four) of a polynomial system F(p, z) = 0 over a box with centre pc and half-widths h:
the Taylor polynomial of order three at the centre, an approximate inverse Y of dF/dz together with its first derivatives (centred differences), and 14 radii.
Given the root at the centre as 14 double numbers, everything but the radii follows in double precision. All numbers of a record are whole numbers in units of 2^-80."""
import os, sys, ctypes, shlex, subprocess, tempfile, shutil
from crec import SC, MONO, IX, WI, CI
HERE = os.path.dirname(os.path.abspath(__file__)); LIB = {}
PAIRS = [(i, j, IX[s]) for i, a in enumerate(MONO) for j, b in enumerate(MONO) for s in [tuple(x + y for x, y in zip(a, b))] if sum(s) <= 3]      # the terms of a product of two polynomials
ORDER = [0] + [IX[tuple(int(t == s) for s in range(3))] for t in range(3)] + WI + CI                                                               # the order of the 20 coefficients in a record
_ints = lambda xs: (ctypes.c_int * len(xs))(*xs)
_doubles = lambda xs: (ctypes.c_double * len(xs))(*xs)
_P, _O = [_ints(q) for q in zip(*PAIRS)], _ints(ORDER); OPS = {'cst': 0, 'var': 1, 'add': 2, 'sub': 3, 'mul': 4, 'neg': 5}


def library(k):
    """series.c for k parameters, compiled with the instructions of this processor, else plain (the digits are the same). In the environment: CC = the C compiler (else cc), SERIES_LIB = a compiled library that is there already (its name with a 4 behind it for k = 4)"""
    if k in LIB: return LIB[k]
    so = os.environ.get('SERIES_LIB'); said = b''
    if so: LIB[k] = ctypes.CDLL(os.path.abspath(so) + ('4' if k == 4 else '')); return LIB[k]
    d = tempfile.mkdtemp()
    try:
        for own in (['-march=native'], []):
            try: r = subprocess.run(shlex.split(os.environ.get('CC', 'cc')) + own + ['-std=c11', '-O2', '-ffp-contract=off', '-DK=%d' % k, '-shared', '-fPIC', '-o', d + '/series.so', HERE + '/series.c', '-lm'], stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            except FileNotFoundError: sys.exit('a C compiler is needed: cc, or its name in the environment, CC=..')
            if r.returncode == 0: LIB[k] = ctypes.CDLL(d + '/series.so'); return LIB[k]
            said = r.stdout
        sys.exit('series.c was not compiled:\n' + said.decode(errors='replace'))
    finally: shutil.rmtree(d)


class Chart:
    """a polynomial system (seven terms) as a straight list of steps, equal terms once"""
    def __init__(self, rows, k=3):
        self.k, S, seen, dep = k, [], {}, []

        def put(e):
            op = e[0]; q = (op, int(e[1]), int(e[2])) if op == 'cst' else (op, int(e[1])) if op == 'var' else (op,) + tuple(put(x) for x in e[1:])
            if q not in seen: seen[q] = len(S); S.append(q)
            return seen[q]
        row = [put(r) for r in rows]; assert len(row) == 7
        for q in S: dep.append(False if q[0] == 'cst' else q[1] >= k if q[0] == 'var' else any(dep[x] for x in q[1:]))      # does a step depend on the unknowns?
        arg = lambda q, i: 0 if q[0] == 'cst' or len(q) <= i else q[i]
        self.head = len(S), _ints([OPS[q[0]] for q in S]), _ints([arg(q, 1) for q in S]), _ints([arg(q, 2) for q in S]), _doubles([v for q in S for v in ((q[1] / SC, q[2] / SC) if q[0] == 'cst' else (0.0, 0.0))]), _ints(row), bytes(dep), len(PAIRS), _P[0], _P[1], _P[2], _O


def numbers(chart, pc, h, z0, third, kind):
    """pc, h: for each record k whole numbers in units of 2^-80, z0: 14 doubles (7 real, then 7 imaginary parts); kind: 'x' or 'h', the kind of matrix routines the record was made with (see write.py).
    For each record F (14 rows: value, slopes, second and third order; without third value and slopes only), Y (14 x 14), Y1 (k x 14 x 14), whole numbers in units of 2^-80"""
    k, n = chart.k, len(z0); T, Y, Y1 = ((ctypes.c_double * (n * c))() for c in (280, 98, 98 * k)); w = 20 if third else 1 + k; assert k == 3 or not third
    if library(k).numbers(*chart.head, n, _doubles([x / SC for q in pc for x in q]), _doubles([x / SC for q in h for x in q]), _doubles([v for z in z0 for j in range(7) for v in (z[j], z[7 + j])]), int(third), int(kind == 'x'), T, Y, Y1): sys.exit('a chart with too many steps')
    T, Y, Y1 = [int(x) for x in T], [int(x) for x in Y], [int(x) for x in Y1]

    def real(M, o):      # a complex 7 x 7 table as a real 14 x 14 table
        a, b = ([M[o + 14 * j + s:o + 14 * j + 14:2] for j in range(7)] for s in (0, 1)); return [a[j] + [-x for x in b[j]] for j in range(7)] + [b[j] + a[j] for j in range(7)]
    return [([T[280 * q + 40 * j + s:280 * q + 40 * j + s + 2 * w:2] for s in (0, 1) for j in range(7)], real(Y, 98 * q), [real(Y1, 98 * (k * q + t)) for t in range(k)]) for q in range(n)]


def rounded(Y, Y1):
    """for the light form: the 14 rows of the inverse with its derivatives, rounded to 63 bits: shift, rows of 56 whole numbers"""
    U = [[M[a][c] for c in range(14) for M in (Y, *Y1)] for a in range(14)]; s = max(0, max(max(max(u), -min(u)) for u in U).bit_length() - 62); o = (1 << s) >> 1
    return s, [[(x + o) >> s for x in u] for u in U]
