"""fast_forms.py : for speed only.  The function run_tail of window_cover.py by the C program fast_forms.c, with the same whole numbers.  The values stay in C and become Python numbers when somebody looks at them.
Where a number does not fit there, the Python function does the whole list of steps.  FAST_FORMS=<compiled fast_forms.c> switches it on.  At the start a short list of steps is done both ways; if a number differs, Python does everything."""
import ctypes
import os
import sys
WORDS, NUMBER, WIDTH, OPS = 23, 192, 6144, {'neg': 2, 'conj': 3, 'add': 4, 'sub': 5, 'mul': 6}
PLACE = {(s, t): k for k, (s, t) in enumerate((s, t) for s in range(4) for t in range(s, 4))}
NOTHING = bytes(NUMBER)


def number(v):
    """sign and number of 64-bit words, then the words, lowest first"""
    if not v:
        return NOTHING
    a = abs(v)
    n = (a.bit_length() + 63) >> 6
    if n > WORDS:
        raise OverflowError
    return (n if v > 0 else -n).to_bytes(8, 'little', signed=True) + a.to_bytes(8 * WORDS, 'little')


def code(part):
    """one polynomial: centre, slopes, second order terms, error"""
    c, l, q, e = part
    n = [0] * 16
    n[0], n[15] = c, e
    for t, v in enumerate(l):
        n[1 + t] = v
    for p, v in q.items():
        n[5 + PLACE[p]] = v
    return b''.join([number(v) for v in n])


class Form:
    """a complex value that lives in C; behaves as the pair of tuples (real part, imaginary part)"""
    __slots__ = ('buf', 'at', 'k', 'signs', 'h', 'parts')

    def __init__(self, buf, at, k, signs, h):
        self.buf, self.at, self.k, self.signs, self.h, self.parts = buf, at, k, signs, h, None

    def number(self, o):
        o += self.at
        n = int.from_bytes(self.buf[o:o + 8], 'little', signed=True)
        v = int.from_bytes(self.buf[o + 8:o + 8 + 8 * abs(n)], 'little')
        return v if n >= 0 else -v

    def pair(self):
        if self.parts is None:
            r = []
            for o in (0, WIDTH // 2):
                n = [self.number(o + NUMBER * j) for j in range(16)]
                r.append((n[0], n[1:1 + self.k], {(s, t): n[5 + PLACE[s, t]] for s in range(self.k) for t in range(s, self.k)}, n[15]))
            self.parts = tuple(r)
        return self.parts

    def __getitem__(self, i): return self.pair()[i]

    def __iter__(self): return iter(self.pair())

    def __len__(self): return 2


class Table(dict):
    """the slots after a list of steps; whoever reads one gets the plain pair of tuples"""

    def get(self, s, other=None):
        v = dict.get(self, s, other)
        return v.pair() if type(v) is Form else v

    def __getitem__(self, s):
        v = dict.__getitem__(self, s)
        return v.pair() if type(v) is Form else v


class Steps:
    """a list of steps in the form that the C program reads"""

    def __init__(self, steps, one):
        S, R, O, C = [], [], [], []
        for slot, kind, x, vs in steps:
            r, o = len(R), len(O)
            R += vs if kind == 'ce' else [x]
            if kind == 'ce':
                self.formula(x, O, C, one)
            S += [slot, 0, o, len(O), r, len(R)] if kind == 'ce' else [slot, 1 if kind == 'rcp' else 2, x, 0, r, len(R)]
        P, whole = [v for o in O for v in o], lambda L: (ctypes.c_int32 * max(1, len(L)))(*L)
        self.steps, self.n, self.slots = steps, len(steps), [s[0] for s in steps]
        self.high = max(self.slots + R + [a for o, a in O if o == 0] + [0]) + 1
        self.S, self.R, self.O, self.C = whole(S), whole(R), whole(P), ctypes.create_string_buffer(b''.join(C) or b'\0', max(1, WIDTH * len(C)))

    def formula(self, t, O, C, one):
        op = t[0]
        if op == 'var':
            O.append((0, t[1]))
        elif op in ('cst', 'icst'):
            re, im = (0, one) if op == 'icst' else (int(t[1]) * one, 0) if len(t) == 2 else (int(t[1]), int(t[2]))
            O.append((1, len(C)))
            C.append(code((re, [], {}, 0)) + code((im, [], {}, 0)))
        else:
            for x in t[1:]:
                self.formula(x, O, C, one)
            O.append((OPS[op], 0))


def trial(M, run_tail, fast):
    """a list with every operation, for one box, both ways"""
    k, one = 4, M.SC
    P = [(s, t) for s in range(k) for t in range(s, k)]

    def value(a):
        n = [(a * 7 ** (20 + j) % (one << j % 9) - (one << j % 9) // 3) for j in range(16)]
        return n[0], n[1:5], dict(zip(P, n[5:15])), abs(n[15]) >> 60
    x = ['add', ['mul', ['var', 0], ['conj', ['var', 1]]], ['sub', ['neg', ['mul', ['icst'], ['var', 1]]], ['cst', 3]]]
    steps = [(3, 'ce', x, [0, 1]), (4, 'rcp', 0, [0]), (5, 'sqrt', 2, [2]), (6, 'sqrt', 3, [3]), (7, 'ce', ['mul', ['var', 4], ['var', 5]], [4, 5]), (8, 'rcp', 3, [3]), (9, 'ce', ['mul', ['var', 3], ['cst', 5, -(1 << 300)]], [3]),
             (10, 'rcp', 9, [9]), (11, 'ce', ['mul', ['var', 9], ['var', 9]], [9])]
    env, X = {0: (value(5), value(11)), 1: (value(3), value(4)), 2: ((5 * one, [one, 0, -one, 9], dict.fromkeys(P, one // 7), 11), value(8))}, M.Ctx(k, [one >> 9, one >> 12, 3, one >> 7])
    a, b = fast(steps, dict(env), X), run_tail(steps, dict(env), X)
    return type(a) is Table and all(a[s] == b[s] for s in b if s > 2) and sum(b[s] is not None for s in b) > 9


def install(M, run_tail, atom_ok, lift_mids, path):
    """the three functions of window_cover.py, with run_tail in C"""
    L = ctypes.CDLL(os.path.abspath(path))
    known, codes, lifted = {}, {}, {}

    def program(steps):
        p = known.get(id(steps))
        if p is None or p.steps is not steps:
            p = known[id(steps)] = Steps(steps, M.SC)
        return p

    def coded(v):
        """a value of the start table; a value that comes again is coded once"""
        if type(v) is Form:
            return v.buf[v.at:v.at + WIDTH]
        c = codes.get(id(v))
        if c is None or c[0] is not v:
            if len(codes) > 20000:
                codes.clear()
            c = codes[id(v)] = (v, code(v[0]) + code(v[1]))
        return c[1]

    def fast(steps, env, X):
        k = X.k
        if k > 4:
            return run_tail(steps, plain(env), X)
        try:
            p, h = program(steps), b''.join([number(v) for v in X.h])
            n = max(p.high, max(env, default=0) + 1)
            buf, state, signs = bytearray(WIDTH * n), bytearray(n), bytearray(n)
            for s, v in env.items():
                if v is not None:
                    state[s] = 1
                    buf[WIDTH * s:WIDTH * (s + 1)] = coded(v)
        except OverflowError:
            return run_tail(steps, plain(env), X)
        if L.tail(p.n, p.S, p.R, p.O, p.C, k, h, (ctypes.c_char * len(buf)).from_buffer(buf), (ctypes.c_char * n).from_buffer(state), (ctypes.c_char * n).from_buffer(signs)):
            return run_tail(steps, plain(env), X)
        for s in p.slots:
            env[s] = Form(buf, WIDTH * s, k, signs[s], X.h) if state[s] else None
        return Table(env)

    def plain(env):
        for s, v in env.items():
            if type(v) is Form:
                env[s] = v.pair()
        return env

    def atom(env, a, hb):
        v = dict.get(env, a // 4)
        if type(v) is Form and v.h is hb:
            return bool(v.signs >> a % 4 & 1)
        return atom_ok(env, a, hb)

    def lift(m3):
        """the same values are lifted for every box below one node: once is enough"""
        r = lifted.get(id(m3))
        if r is None or r[0] is not m3:
            if len(lifted) > 40:
                lifted.clear()
            r = lifted[id(m3)] = (m3, lift_mids(m3))
        return r[1]
    if L.bytes() != WIDTH or not trial(M, run_tail, fast):
        print('fast_forms.c gives other numbers with this compiler: Python does the work', file=sys.stderr)
        return run_tail, atom_ok, lift_mids
    return fast, atom, lift
