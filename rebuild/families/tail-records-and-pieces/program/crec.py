"""crec.py: THE NUMBERS OF A RECORD OUT OF THE EQUATIONS OF ITS CHART, ITS BOX AND THE 14 DOUBLES OF ITS ROOT.

A record encloses one solution branch z(p) (seven complex unknowns z, k = 3 real parameters p, in one old chart k = 4) of a polynomial system F(p, z) = 0 over a box with centre pc and half-widths h:
the Taylor polynomial of order three at the centre, an approximate inverse Y of dF/dz together with its first derivatives (centred differences), and 14 radii r.
Given the root at the centre as 14 double numbers, everything but the radii follows in double precision (numbers.c). All numbers are integers in units of 2^-80.
The records were searched with numpy on two kinds of processors, whose matrix library adds up in two orders: FORM 0 with AVX-512, 1 with AVX2. numbers.c does every step in
the order of either, so the digits come out on every machine; no package is needed, only a C compiler."""
import ctypes, hashlib, itertools, os, re, struct, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
FORM = 0
SC = 2 ** 80
WPOS = [(0, 0), (0, 1), (1, 1), (0, 2), (1, 2), (2, 2)]
C3POS = [(0, 0, 0), (0, 0, 1), (0, 1, 1), (0, 0, 2), (0, 1, 2), (0, 2, 2), (1, 1, 1), (1, 1, 2), (1, 2, 2), (2, 2, 2)]
MONO = sorted(set(m for d in range(4) for m in itertools.product(range(d + 1), repeat=3) if sum(m) == d), key=lambda m: (sum(m), [-x for x in m]))
IX = {m: i for i, m in enumerate(MONO)}
_I, _J, _K = zip(*[(i, j, IX[s]) for i, a in enumerate(MONO) for j, b in enumerate(MONO) for s in [tuple(x + y for x, y in zip(a, b))] if sum(s) <= 3])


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


class Chart:
    """a polynomial system as a straight list of steps (equal terms once), evaluated with gradients or on truncated polynomials"""
    def __init__(self, rows, k=3):
        self.k, self.steps, self.c, seen = k, [], None, {}

        def add(e):
            op = e[0]
            k = (op, int(e[1]), int(e[2])) if op == 'cst' else (op, int(e[1])) if op == 'var' else (op,) + tuple(add(x) for x in e[1:])
            if k not in seen:
                seen[k] = len(self.steps)
                self.steps.append(k)
            return seen[k]
        self.rows = [add(tuple(r)) for r in rows]
        assert len(self.rows) == 7

    def program(self):
        """the steps as numbers.c takes them"""
        if self.c is None:
            op, q = dict(cst=0, var=1, add=2, sub=3, mul=4, neg=5), []
            for s in self.steps:
                z = complex(s[1], s[2]) / SC if s[0] == 'cst' else 0j
                q.append((op[s[0]], 0 if s[0] == 'cst' else s[1], s[2] if s[0] in ('add', 'sub', 'mul') else 0, z.real, z.imag))
            q = list(zip(*q))
            self.c = len(q[0]), Ints(q[0]), Ints(q[1]), Ints(q[2]), Doubles(q[3]), Doubles(q[4]), Ints(self.rows)
        return self.c


Doubles = lambda v: (ctypes.c_double * len(v))(*v)
Ints = lambda v: (ctypes.c_int * len(v))(*v)
_PAIRS = len(_I), Ints(_I), Ints(_J), Ints(_K), Ints([_ix((k,)) for k in range(3)])
_lib = None


def library():
    """numbers.c, compiled at the first call; RECORDS_LIB = a folder that holds numbers.so already"""
    global _lib
    if _lib is None:
        d = os.environ.get('RECORDS_LIB') or os.path.join(tempfile.gettempdir(), 'records_%s' % getattr(os, 'getuid', lambda: 0)())
        so = os.path.join(d, 'numbers.so')
        if not os.path.exists(so):
            os.makedirs(d, exist_ok=True)
            t = '%s.%d' % (so, os.getpid())
            for own in (['-march=native'], []):                            # the processor's own instructions: speed, not digits
                r = subprocess.run([os.environ.get('CC', 'cc'), '-O3', '-ffp-contract=off'] + own + ['-shared', '-fPIC', '-o', t, os.path.join(HERE, 'numbers.c'), '-lm'], stderr=subprocess.PIPE)
                if r.returncode == 0: break
            else: sys.exit(r.stderr.decode())
            os.replace(t, so)
        _lib = ctypes.CDLL(so)
    return _lib


def record(chart, pc, h, z0, form):
    """slopes V (7 x 3), inverse Y (7 x 7), its derivatives (3 x 7 x 7), Taylor coefficients (7 x 20): real and imaginary parts one after the other"""
    V, Y, Y1, T = ((ctypes.c_double * (2 * n))() for n in (21, 49, 147, 140))
    if library().record(*chart.program(), Doubles(pc), Doubles(h), Doubles([v for z in z0 for v in (z.real, z.imag)]), *_PAIRS, form, V, Y, Y1, T): raise MemoryError
    return V, Y, Y1, T


def trial():
    """does numbers.c, as this machine's compiler built it, keep the order of the operations?  One small system in both forms, all numbers against one sum"""
    v, c = (lambda i: ('var', i)), (lambda a, b=0: ('cst', a * SC // 1000, b * SC // 1000))
    rows = [('sub', ('mul', v(3 + j), ('add', v(3 + j), ('mul', c(317 + 61 * j, 113), v(3 + (j + 1) % 7)))), ('add', c(1700 + 230 * j, 90 * j - 400), ('mul', v(j % 3), ('neg', v(3 + (j + 3) % 7))))) for j in range(7)]
    h = hashlib.sha256()
    for form in (0, 1):
        for x in record(Chart(rows), [.31, .57, .83], [.01, .02, 0.], [complex(1.1 + .1 * j, .07 * j - .2) for j in range(7)], form): h.update(struct.pack('<%dd' % len(x), *x))
    return h.hexdigest()


def _i(x): return int(round(x * SC))


def _real(M):
    """the 7 x 7 complex matrix M as 14 x 14 real integers"""
    q = [_i(x) for x in M]
    a, b = [q[14 * i:14 * i + 14:2] for i in range(7)], [q[14 * i + 1:14 * i + 14:2] for i in range(7)]
    return [x + [-w for w in y] for x, y in zip(a, b)] + [y + x for x, y in zip(a, b)]


def numbers(chart, pcI, hI, z0, third=True):
    """F: 14 rows (seven real parts, seven imaginary parts) of value, 3 slopes, 6 second and 10 third order coefficients; Y: 14 x 14; Y1: 3 x 14 x 14; the Taylor coefficients"""
    V, Y, Y1, T = record(chart, [x / SC for x in pcI], [x / SC for x in hI], z0, FORM)
    F = []
    for A in range(14):
        j, q = A % 7, A // 7
        F.append([_i(z0[j].imag if q else z0[j].real)] + [_i(V[2 * (3 * j + t) + q]) for t in range(3)] + [_i(T[2 * (20 * j + i) + q]) for i in WI + CI])
    return F, _real(Y), [_real(Y1[98 * t:98 * t + 98]) for t in range(3)], [[complex(T[2 * (20 * j + i)], T[2 * (20 * j + i) + 1]) for i in range(20)] for j in range(7)]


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


def light_number(F, Y, Y1, r, H):
    """the packed number of the light form: shift of the inverse, rectangle, 14 rows of coefficients with their radius, 14 rows of the inverse (rounded to 63 bits) with its derivatives"""
    c = [f[0] for f in F]
    R = [c[a] - H[a] for a in range(7)] + [c[a] + H[a] for a in range(7)] + [c[a] - H[a] for a in range(7, 14)] + [c[a] + H[a] for a in range(7, 14)]
    U = [[x for k in range(14) for x in (Y[a][k], Y1[0][a][k], Y1[1][a][k], Y1[2][a][k])] for a in range(14)]
    s = max(0, max(abs(x) for y in U for x in y).bit_length() - 62)
    rnd = (lambda x: (x + (1 << (s - 1))) >> s) if s else (lambda x: x)
    B = s | fields(R, 128) << 64
    for a in range(14):
        B |= (fields(F[a], 128) | r[a] << 2560) << (3648 + 2688 * a)
        B |= fields([rnd(x) for x in U[a]], 64) << (41280 + 3584 * a)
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


def shift_term(q, pcI):
    """second and third order part of one unknown as a term in p - pc"""
    T = []
    for m in MONO:
        if sum(m) < 2: continue
        a, b = _i(q[IX[m]].real), _i(q[IX[m]].imag)
        if a == 0 and b == 0: continue
        x = '(CE.cst (%d) (%d))' % (a, b)
        for s, e in enumerate(m):
            for _ in range(e): x = '(CE.mul %s (CE.sub (CE.var %d) (CE.cst (%d) (0))))' % (x, s, pcI[s])
        T.append(x)
    if not T: return '(CE.cst (0) (0))'
    r = T[0]
    for x in T[1:]: r = '(CE.add %s %s)' % (r, x)
    return r
