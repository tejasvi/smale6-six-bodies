#!/usr/bin/env python3
"""ptm_gen_mm_v2: PTM tube generator on the real-box layer (PTMCore1/RBCoreV1), n = 3 base variables. Programs read the box through pins
pv i = (c_i + h_i z_i) / 2^SC. Exact part = ptmc1_base_v1.py + ptmc1_rb_v1.py (make_kind: JP / JO by diffP; pins; tubeCheckF = fused Krawczyk rows).
Per tube: seed at the box centre -> followed to the torus |z_i| = 1, 12 points in each letter -> Fourier transform: centres (degree <= d, rounded to
keep_bits) -> Y = J(c(z))^-1 on the torus, transform to degree dY -> radii loop with the exact tubeCheckF.
The floating-point part stands in tubes.c, every step in a fixed order; ORDER_OF_SUMS = 0 or 1 names the order of the box (data/forms.tsv, set by make_text.py)."""
import ctypes
import itertools
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE + '/checks')
import ptmc1_base_v1 as B  # noqa: E402
import ptmc1_rb_v1 as RB  # noqa: E402
sys.path.insert(0, os.path.dirname(os.path.dirname(HERE)))
from steps import FORM, Doubles, Ints, flat, library, pairs  # noqa: E402


# ---------------------------------------------------------------- layout helpers (mirror Lay has no pack)
def monos(n, d):
    out = [a for k in range(d + 1) for a in itertools.product(range(k + 1), repeat=n) if sum(a) == k]
    out.sort(key=lambda a: (sum(a), tuple(-x for x in a)))
    return out


def idx(ly, a):
    D = 2 * ly.d + 1
    return sum(x * D ** i for i, x in enumerate(a))


def pack(ly, co):
    return sum(int(c) << (ly.s * idx(ly, a)) for a, c in co.items() if c)


def model_pair(ly, co, keep_bits=None):
    """complex coefficients dict a -> c (values) -> (re packed, im packed) at scale 2^SC; keep_bits rounds each
    coefficient to its top keep_bits bits relative to the largest one (another package: 52 centres, 32 Y)."""
    vals = {a: complex(c) for a, c in co.items() if sum(a) <= ly.d}
    re = {a: int(round(v.real * ly.ONE)) for a, v in vals.items()}
    im = {a: int(round(v.imag * ly.ONE)) for a, v in vals.items()}
    if keep_bits:
        mx = max([abs(x) for x in list(re.values()) + list(im.values())] + [1])
        drop = max(0, mx.bit_length() - keep_bits)
        if drop:
            re = {a: (x >> drop) << drop for a, x in re.items()}
            im = {a: (x >> drop) << drop for a, x in im.items()}
    return (pack(ly, re), pack(ly, im))


# ---------------------------------------------------------------- the floating-point part, in tubes.c
POINTS = 1728


class FSys:
    """float system of a Kind (FP / FO rows, JP / JO Jacobian from diffP), as tubes.c takes it: step 0 is the number 0, an operand x means x steps back"""

    def __init__(self, K, SC):
        self.K, self.SC, self.m = K, SC, K['m']
        self.F, self.J = self.program(K['FP'], K['FO']), self.program(K['JP'], [k for row in K['JO'] for k in row])

    def program(self, prog, outs):
        one, q = 2.0 ** self.SC, [(2, 0, 0, 0., 0.)]
        for n, nd in enumerate(prog):
            def at(x):
                i = n - 1 - (x - 1 if x >= 1 else 0)
                return i + 1 if 0 <= i < n else 0
            t = nd[0]
            if t == 'fv':
                q.append((0, nd[1], 0, 0., 0.))
            elif t == 'pv':
                q.append((1, nd[1], 0, 0., 0.) if nd[1] < 3 else (2, 0, 0, 0., 0.))
            elif t == 'cst':
                q.append((2, 0, 0, nd[1] / one, nd[2] / one))
            elif t == 'neg':
                q.append((5, at(nd[1]), 0, 0., 0.))
            elif t == 'smul':
                q.append((7, at(nd[2]), 0, float(nd[1]), 0.))
            else:
                q.append(({'add': 3, 'sub': 4, 'mul': 6}[t], at(nd[1]), at(nd[2]), 0., 0.))
        q = list(zip(*q))
        return len(q[0]), Ints(q[0]), Ints(q[1]), Ints(q[2]), Doubles(q[3]), Doubles(q[4]), Ints([k + 1 for k in outs])


def newton(fs, z, c, iters=6):
    """Newton's method at the centre c of the box"""
    x = Doubles(flat(z))
    if library().centre(*fs.F, *fs.J, fs.m, x, Doubles(c), iters, FORM):
        raise MemoryError
    return pairs(x)


def track(fs, seed, c, h):
    """from the centre to the torus: the solutions (m rows of 1,728 numbers) and whether every step stayed small"""
    z = (ctypes.c_double * (2 * POINTS * fs.m))()
    r = library().follow(*fs.F, *fs.J, fs.m, Doubles(flat(seed)), Doubles(c), Doubles(h), z, FORM)
    if r < 0:
        raise MemoryError
    return z, r == 1


def fft_coeffs(vals, k, d, rest=True):
    """row k of vals -> (dict a -> coefficient for |a| <= d; rest: the sum of the lengths of the other coefficients with a_i < 6)"""
    out = (ctypes.c_double * (2 * POINTS))()
    library().coefficients(ctypes.byref(vals, 16 * POINTS * k), out)
    at = lambda a: complex(out[2 * (144 * a[0] + 12 * a[1] + a[2])], out[2 * (144 * a[0] + 12 * a[1] + a[2]) + 1])
    return {a: at(a) for a in monos(3, d)}, sum(abs(at(a)) for a in itertools.product(range(6), repeat=3) if sum(a) > d) if rest else None


def inverses(fs, cos, c, h, corner):
    """at the models cos (dicts of coefficients) on the torus: the inverse Y of the derivative (m * m rows) and the largest |(Y F)_i|"""
    m = fs.m
    cv, Y, largest = (ctypes.c_double * (2 * POINTS * m))(), (ctypes.c_double * (2 * POINTS * m * m))(), (ctypes.c_double * m)()
    for k, co in enumerate(cos):
        library().polynomial(len(co), Doubles(flat(co.values())), Ints([x for a in co for x in a]), ctypes.byref(cv, 16 * POINTS * k))
    if library().inverses(*fs.F, *fs.J, m, cv, Doubles(c), Doubles(h), int(corner), Y, largest, FORM):
        raise MemoryError
    return Y, list(largest)


# ---------------------------------------------------------------- exact radii loop on tubeCheckF
def check(ly, K, cenD, rad, YD, ps):
    diag = []
    ok = RB.tubeCheckF(ly, K['FP'], K['FO'], K['JP'], K['JO'], cenD, rad, YD, ps, [], diag)
    rows = [x for x in diag if x[0] == 'rowF']
    guards = [x for x in diag if x[0] == 'tube_guards']
    return ok, rows, guards


def radii_loop(ly, K, cenD, YD, ps, rad0, maxit=12):
    rad = list(rad0)
    hist = []
    for it in range(maxit):
        ok, rows, guards = check(ly, K, cenD, rad, YD, ps)
        if guards:
            return False, rad, it + 1, ('guards', guards), hist
        hist.append([(r[2], r[3]) for r in rows])
        if ok:
            return True, rad, it + 1, None, hist
        new = []
        for (_, i, rh, bs, radiONE, g0, gb) in rows:
            v = (rh * ly.ONE + bs) // ly.ONE
            new.append(max(1, v * 27 // 20 + 1))
        if max(new) > 64 * ly.ONE:
            return False, new, it + 1, 'radius blowup', hist
        rad = new
    return False, rad, maxit, 'maxit', hist
