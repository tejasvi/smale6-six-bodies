"""crec.py: the formats of the numbers of a record, and the equations of a chart out of a Lean text. (The numbers themselves are computed by branch.py and series.c.)

A record encloses one solution branch z(p) (seven complex unknowns z, k = 3 real parameters p, in one old chart k = 4) of a polynomial system F(p, z) = 0 over a box with centre pc and half-widths h:
the Taylor polynomial of order three at the centre, an approximate inverse Y of dF/dz together with its first derivatives (centred differences), and 14 radii r.
Given the root at the centre as 14 double numbers, everything but the radii follows in double precision. All numbers are integers in units of 2^-80."""
import re, itertools
SC = 2 ** 80
WPOS = [(0, 0), (0, 1), (1, 1), (0, 2), (1, 2), (2, 2)]
C3POS = [(0, 0, 0), (0, 0, 1), (0, 1, 1), (0, 0, 2), (0, 1, 2), (0, 2, 2), (1, 1, 1), (1, 1, 2), (1, 2, 2), (2, 2, 2)]
MONO = sorted(set(m for d in range(4) for m in itertools.product(range(d + 1), repeat=3) if sum(m) == d), key=lambda m: (sum(m), [-x for x in m]))
IX = {m: i for i, m in enumerate(MONO)}


def _ix(p):
    m = [0, 0, 0]
    for t in p: m[t] += 1
    return IX[tuple(m)]


WI, CI = [_ix(p) for p in WPOS], [_ix(p) for p in C3POS]


# ------------------------------------------------ the equations: terms ('cst', re, im) | ('var', i) | ('add' | 'sub' | 'mul', a, b) | ('neg', a); var 0..2 = parameters, var 3..9 = unknowns
def term(s, i=0):
    """one Lean term (.op a b) of the text s from place i: (term, place behind it)"""
    while s[i] in ' \n,': i += 1
    assert s.startswith('(.', i), s[i:i + 40]
    j = i + 2
    while s[j].isalpha(): j += 1
    op = s[i + 2:j]
    if op == 'cst':
        m = _CST.match(s, j)
        return ('cst', int(m[1]), int(m[2])), m.end()
    if op == 'var':
        m = _VAR.match(s, j)
        return ('var', int(m[1])), m.end()
    a = []
    for _ in range(1 if op in ('neg', 'conj') else 2):
        x, j = term(s, j)
        a.append(x)
    while s[j] in ' \n': j += 1
    assert s[j] == ')', s[j:j + 30]
    return (op,) + tuple(a), j + 1


_CST, _VAR = re.compile(r'\s*\((-?\d+)\)\s*\((-?\d+)\)\)'), re.compile(r'\s*(\d+)\)')


def charts_of(text):
    """the charts of a module of keys: index -> (name, rows)"""
    K = {}
    for m in re.finditer(r'/-- (\S+) -/\n(?:noncomputable )?def k(\d+) : Key where', text):
        i = text.index('F := ', m.end())
        while text[i] != '[': i += 1
        i += 1
        rows = []
        while True:
            while text[i] in ' \n,': i += 1
            if text[i] == ']': break
            x, i = term(text, i)
            rows.append(x)
        K[int(m[2])] = (m[1], rows)
    return K


# ------------------------------------------------ the rectangle of a record: centre +- H, H known up to rounding
def _up(x): return -((-x) // SC)


def half_widths(F, r, h):
    """14 half-widths by the plain formula (deviation of the polynomial over the box + radius + one part in a thousand); the stored ones differ by a few units"""
    H = []
    for A in range(14):
        f = F[A]
        d = sum(_up(abs(f[1 + t]) * h[t]) for t in range(3)) + sum(_up(_up(abs(v) * h[p[0]]) * h[p[1]]) for p, v in zip(WPOS, f[4:10])) + sum(_up(_up(_up(abs(v) * h[p[0]]) * h[p[1]]) * h[p[2]]) for p, v in zip(C3POS, f[10:])) + r[A]
        H.append(d + max(8, d // 1000))
    return H


# ------------------------------------------------ the three written forms
def fields(xs, w):
    r = 0; o = 1 << (w - 1)
    for i, x in enumerate(xs):
        y = x + o
        assert 0 <= y < (1 << w)
        r |= y << (w * i)
    return r


def correct(fix, F, Q):
    """fix: (place, difference) for the few numbers of a record whose last digits do not follow from the stored root (a part of the root so small that its low bits are not in the text, or another program);
    places run through the rows of F without their first entry, then through the rows of Q"""
    if not fix: return
    P = [(f, i) for f in F for i in range(1, len(f))] + [(q, i) for q in Q for i in range(len(q))]
    for i, x in fix:
        q, j = P[i]; q[j] += x


def light_number(F, s, U, r, H):
    """the packed number of the light form: shift of the inverse, rectangle, 14 rows of coefficients with their radius, 14 rows of the inverse (rounded to 63 bits) with its derivatives"""
    c = [f[0] for f in F]
    R = [c[a] - H[a] for a in range(7)] + [c[a] + H[a] for a in range(7)] + [c[a] - H[a] for a in range(7, 14)] + [c[a] + H[a] for a in range(7, 14)]
    B = s | fields(R, 128) << 64
    for a in range(14):
        B |= (fields(F[a], 128) | r[a] << 2560) << (3648 + 2688 * a)
        B |= fields(U[a], 64) << (41280 + 3584 * a)
    return B


def _pack(xs):
    z = [2 * abs(x) + (x < 0) for x in xs]; w = max([1] + [x.bit_length() for x in z]); n = 0
    for i, x in enumerate(z): n |= x << (w * i)
    return w, n


def dec1(xs, v): w, n = _pack(xs); return '(NPAL1.Pack.decI %d %d %d).getD %s 0' % (w, len(xs), n, v)
def dec2(M, a, b): w, n = _pack([x for r in M for x in r]); return '((NPAL1.Pack.decI2 %d %d %d %d).getD %s []).getD %s 0' % (w, len(M[0]), len(M), n, a, b)
def dec3(M, a, b, c): w, n = _pack([x for m in M for r in m for x in r]); return '(((NPAL1.Pack.decI3 %d %d %d %d %d).getD %s []).getD %s []).getD %s 0' % (w, len(M[0]), len(M[0][0]), len(M), n, a, b, c)
def undec(s):
    m = re.search(r'NPAL1\.Pack\.decI (\d+) (\d+) (\d+)', s); w, n, N = int(m[1]), int(m[2]), int(m[3])
    return [(-1 if x & 1 else 1) * (x >> 1) for i in range(n) for x in [(N >> (w * i)) & ((1 << w) - 1)]]


def list1(xs): return '[%s]' % ', '.join('(%d)' % x for x in xs)
def list2(M): return '[%s]' % ', '.join(list1(r) for r in M)
def list3(M): return '[%s]' % ', '.join(list2(r) for r in M)


_AT = dict(zip(WI + CI, range(4, 20)))


def shift_term(re_, im_, pcI):
    """second and third order part of one unknown as a term in p - pc, out of its two rows of coefficients"""
    T = []
    for m in MONO:
        if sum(m) < 2: continue
        a, b = re_[_AT[IX[m]]], im_[_AT[IX[m]]]
        if a == 0 and b == 0: continue
        x = '(CE.cst (%d) (%d))' % (a, b)
        for s, e in enumerate(m):
            for _ in range(e): x = '(CE.mul %s (CE.sub (CE.var %d) (CE.cst (%d) (0))))' % (x, s, pcI[s])
        T.append(x)
    if not T: return '(CE.cst (0) (0))'
    r = T[0]
    for x in T[1:]: r = '(CE.add %s %s)' % (r, x)
    return r
