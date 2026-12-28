"""leaf_texts.py SOLUTION.so DATA OUT MODULE ..: writes the Lean texts of the named modules S0L1WN.P1.<name> to OUT/S0L1WN/P1/<name>.lean.   MODULE may also be   all:<beginning>   for every module whose name begins so.
Exit code: 0 all written, 1 a name is not known, 3 a text does not have its recorded sum (the first 16 digits of its SHA-256); such a text is not written.

A leaf is a box of three parameters (g, p, s) with the numbers of a certificate for the solution v0 .. v9 of the ten equations below: the solution as polynomials of degree 6 in the box, whole multiples of 2^-32, and
the inverse of the Jacobian as polynomials of degree 1, whole multiples of 2^-14, each packed into one number (zN, yN), and radii.  Both polynomials are functions of the box alone: least squares fits to the
solution at 7 x 7 x 81 points.  Here they come out of the Taylor series (solution.c), corrected by the share of the higher terms in the fit.

data/leaves/<table>.xz has a line for every column of a table:   name | g gh p ph s sh  the box, middles and half widths in units of 2^-24 | slab, contraction, up  three numbers of the comment (up: 1 or 2 if the
upper end of g or p lies one unit higher) | terms  see numbers() | r0 .. r9  the radii | e0 .. e9  by how much the inner radii are smaller | ties  see rounded() | start  a rough solution where a new row of boxes begins | sum.
data/index.xz says in which table a name stands; data/frame.txt is the text without its numbers."""
import ctypes, hashlib, lzma, math, os, sys
from fractions import Fraction
getattr(sys, 'set_int_max_str_digits', lambda n: None)(0)


# ---- the equations, written down as a straight-line program
class Program:
    def __init__(s): s.rows, s.seen = [], {}
    def register(s, op, a=0, b=0, k=0.):
        if (op, a, b, k) not in s.seen: s.seen[op, a, b, k] = len(s.rows); s.rows.append((op, a, b, float(k)))
        return Term(s, s.seen[op, a, b, k])


class Term:
    def __init__(s, p, r): s.p, s.r = p, r
    def of(s, x): return x if isinstance(x, Term) else s.p.register(1, k=x)
    def __add__(s, x): return s.p.register(2, s.r, s.of(x).r)
    def __sub__(s, x): return s.p.register(3, s.r, s.of(x).r)
    def __rsub__(s, x): return s.of(x) - s
    def __mul__(s, x): return s.p.register(4, s.r, x.r) if isinstance(x, Term) else s.p.register(6, s.r, 0, x)
    def __pow__(s, n): return s.p.register(7, s.r, n)
    __radd__, __rmul__ = __add__, __mul__


def equations():
    P = Program(); g, p, s, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9 = [P.register(0, k) for k in range(13)]
    e, t, c, q, w = g ** 5 * p ** 3, g ** 3 * p ** 3, s ** 3 * g ** 4, 1 + g ** 5 * p ** 3, g ** 2 * p ** 2; m = 1 - g ** 10 * p ** 7
    a, b = v0 - e * v1, 2 * (e * v1) - v0; x = 2 * (e * (v1 * v2 + 4 * c)) - v0 * v2; y = t * (1 + 2 * (g ** 2 * v1 * v3)) - v0 * v3
    rows = [8 * (q * v1 - v0) + p ** 2 * (m * v2 + 8 * (s ** 2 * g ** 6 * v3)),
            v4 ** 3 * (v0 * b + s ** 3 * g ** 24 * p ** 15) ** 2 - 1,
            2 * (v5 ** 3 * v2 * a * (v1 * v2 + 8 * c)) - v7 * (3 * v5 ** 2 + 6 * (e * v5 * v7) + 4 * (e ** 2 * v7 ** 2)) * x ** 2,
            4 * (v6 ** 3 * v3 * a * (1 + g ** 2 * v1 * v3)) - v8 * (3 * v6 ** 2 + 3 * (t * v6 * v8) + t ** 2 * v8 ** 2) * y ** 2,
            (v5 + 2 * (e * v7)) ** 3 * x ** 2 - 1,
            (v6 + t * v8) ** 3 * y ** 2 - 1,
            v9 ** 3 * (8 + g ** 12 * p ** 9 * v2 * v3) ** 2 - 64,
            v4 * (v0 - q * e * v1) + m * v2 * v7 + v3 * v8,
            8 * (q * (v1 * v5 - v0 * v7 + 2 * (e * v1 * v7)) - v0 * v5) + 2 * (v3 * (v9 - w * v6)) - g ** 5 * p ** 5 * q * b * v4 - m * p ** 2 * v2 * v5,
            4 * (q * b * v8) + m * v2 * (v9 - w * v6) - 16 * (s ** 2 * g ** 8 * p ** 2 * v3 * v6) - 4 * (s ** 2 * g ** 11 * p ** 5 * q * b * v4) - 4 * (m * s ** 2 * g ** 6 * p ** 2 * v2 * v5)]
    return P.rows, [r.r for r in rows]


# ---- the least squares fit of a polynomial by one of lower degree over the points: 7 x 7 Chebyshev nodes in the first two letters, circles round 0 in the third
def moment(k): return Fraction(0) if k % 2 else Fraction(math.comb(k, k // 2), 2 ** k) - (Fraction(1, 2 ** 13) if k == 14 else 0)      # mean of x^k over the seven nodes


def solve(A, B):
    M = [a + b for a, b in zip(A, B)]
    for i in range(len(M)):
        j = next(j for j in range(i, len(M)) if M[j][i]); M[i], M[j] = M[j], M[i]; M[i] = [x / M[i][i] for x in M[i]]
        M = [r if k == i else [x - r[i] * y for x, y in zip(r, M[i])] for k, r in enumerate(M)]
    return [r[len(A):] for r in M]


def monomials(d): return [(a, b, n - a - b) for n in range(d + 1) for a in range(n, -1, -1) for b in range(n - a, -1, -1)]      # the order in solution.c


def shares(low, high):
    """(i, j, x): the monomial j of degree above low adds x times its coefficient to the monomial i of the fit; powers of the third letter do not mix"""
    M = monomials(high); out = []
    for c in range(low + 1):
        L = [(a, b) for a in range(low - c + 1) for b in range(low - c - a + 1)]; H = [(a, b) for a in range(high - c + 1) for b in range(high - c - a + 1) if a + b > low - c]
        f = lambda R: [[moment(a + x) * moment(b + y) for x, y in R] for a, b in L]
        out += [(M.index((*l, c)), M.index((*h, c)), float(x)) for l, r in zip(L, solve(f(L), f(H))) for h, x in zip(H, r) if x]
    return out


class Leaves:
    X, Y = 8, 8                                                        # largest degrees of the two Taylor series
    ORDER = [(a, b, n - a - b) for n in range(7) for a in range(n + 1) for b in range(n - a + 1)]      # order of the monomials in the packed numbers
    BYTES = [5 if sum(m) < 2 else 4 if sum(m) < 4 else 3 for m in ORDER]                               # and their width

    def __init__(s, so):
        s.C = ctypes.CDLL(so).solution; rows, out = equations(); ints = lambda v: (ctypes.c_int * len(v))(*v); s.real = lambda v: (ctypes.c_double * len(v))(*v)
        s.program = len(rows), ints([r[0] for r in rows]), ints([r[1] for r in rows]), ints([r[2] for r in rows]), s.real([r[3] for r in rows]), ints(out)
        s.fit = shares(6, s.X), shares(1, s.Y); at = [monomials(d).index for d in (s.X, s.Y)]; s.places = [at[0](m) for m in s.ORDER], [at[1](m) for m in s.ORDER[:4]]

    def root(s, old, new, x):
        """the solution at the point new, from the solution x at the point old, in small steps"""
        n = 1 + int(max(abs(a - b) for a, b in zip(old, new)) / .01); x = s.real(x)
        for k in range(1, n + 1):
            if s.C(*s.program, s.real([a + (b - a) * k / n for a, b in zip(old, new)]), s.real([0.] * 3), x, 0, 0, None, None): raise ArithmeticError('no solution')
        return x

    def numbers(s, box, x, terms):
        """the coefficients in units of 2^-32 and 2^-14, not yet rounded, in the order of the packed numbers; terms = degree of the Taylor series of the inverse (4, for some large boxes 6 or 8)"""
        nX, nY = (len(monomials(d)) for d in (s.X, terms)); X, Y = (ctypes.c_double * (20 * nX))(), (ctypes.c_double * (200 * nY))()
        if s.C(*s.program, s.real([v / 2 ** 24 for v in box[0::2]]), s.real([v / 2 ** 24 for v in box[1::2]]), s.real(x), s.X, terms, X, Y): raise ArithmeticError('no solution')
        out = []
        for V, n, count, fit, places, unit in (X, nX, 10, s.fit[0], s.places[0], 2. ** 32), (Y, nY, 100, s.fit[1], s.places[1], 2. ** 14):
            for i in range(2 * count):
                c = V[i // 2 * 2 * n + i % 2:(i // 2 + 1) * 2 * n:2]; f = list(c)
                for a, b, x in fit:
                    if b < n: f[a] += x * c[b]
                out += [f[k] * unit for k in places]
        return out


def pack(v, width):
    """whole numbers one after the other from the low end, each as twice its size plus one if it is negative"""
    return int.from_bytes(b''.join((2 * abs(a) + (a < 0)).to_bytes(w, 'little') for a, w in zip(v, width)), 'little')


def rounded(x, ties):
    """the nearest whole numbers; ties = places whose number lies near the middle between two, with a + behind if the upper one stands in the text"""
    v = [math.floor(a + .5) for a in x]
    for t in ties: k = int(t.rstrip('+')); v[k] = math.floor(x[k]) + t.endswith('+')
    return v


def text(frame, r, v):
    b = [int(r[k]) for k in ('g', 'gh', 'p', 'ph', 's', 'sh')]; up = int(r['up']); rd = [int(r['r%d' % k]) for k in range(10)]; el = [a - int(r['e%d' % k]) for k, a in enumerate(rd)]; L = Leaves
    ends = [b[0] - b[1], b[0] + b[1] + up % 2, b[2] - b[3], b[2] + b[3] + up // 2, b[4], b[5]]
    word = dict(name=r['name'], ends=['%.6f' % (e / 2 ** 24) for e in ends], slab=r['slab'], contraction='0.' + r['contraction'], box=b, radii=', '.join(map(str, rd)), inner=', '.join(map(str, el)),
                z=pack(v[:1680], L.BYTES * 20), y=pack(v[1680:], [3] * 800))
    return frame.format(**word)


def table(path):
    """the rows of a table as dictionaries"""
    with lzma.open(path, 'rt') as f: C = [l.split() for l in f]
    return [dict(zip([c[0] for c in C], row)) for row in zip(*(c[1:] for c in C))]


P = 'S0L1WN.P1.'


def main():
    so, data, out, names = sys.argv[1:4] + [sys.argv[4:]]; short = lambda n: '' if P.startswith(n) else n.removeprefix(P); exact, begin = {short(n) for n in names if not n.startswith('all:')}, tuple(short(n[4:]) for n in names if n.startswith('all:'))
    want = lambda n: n in exact or bool(begin) and n.startswith(begin); frame = open(data + '/frame.txt', encoding='utf-8').read(); L = Leaves(so); done = set()
    with lzma.open(data + '/index.xz', 'rt') as f: tables = sorted({t for n, t in (l.split() for l in f) if want(n)})
    for t in tables:
        path = []
        for r in table('%s/leaves/%s.xz' % (data, t)):
            box = [int(r[k]) for k in ('g', 'gh', 'p', 'ph', 's', 'sh')]; point = [v / 2 ** 24 for v in box[0::2]]
            if r['start'] != '-': path, x = [point], [float(a) for a in r['start'].split(',')]
            path.append(point)                                             # each solution is found from the one before it; the first ones have a rough start in the table
            if not want(r['name']): continue
            for old, new in zip(path, path[1:]): x = L.root(old, new, x)
            path = [point]; t = text(frame, r, rounded(L.numbers(box, x, int(r['terms'])), [] if r['ties'] == '-' else r['ties'].split(',')))
            if hashlib.sha256(t.encode()).hexdigest()[:16] != r['sum']: print('%s%s: another text than the recorded one' % (P, r['name'])); return 3
            put(out, P + r['name'], t); done.add(r['name'])
    missing = sorted(exact - done); print('written', len(done), *(['no such module:'] + missing[:5] if missing else []), flush=True); return 1 if missing or not done else 0


def put(out, module, t):
    p = '%s/%s.lean' % (out, module.replace('.', '/')); os.makedirs(os.path.dirname(p), exist_ok=True); q = '%s.%d' % (p, os.getpid())
    with open(q, 'w', encoding='utf-8') as f: f.write(t)
    os.replace(q, p)


if __name__ == '__main__': sys.exit(main())
