"""portable.py: the two places of the search where the last digits hang on the processor, the same everywhere.

FIRST the least squares fit of the direction leaves.

A direction leaf holds four numbers a row (whole multiples of 2^-40) that came out of a fit in floating point; their last digits hang on the processor.
Here the same fit is calculated by single steps + - * / sqrt in a fixed order (the same bits everywhere); the table holds the small differences to the stored numbers.

install(D) puts it into the leaf module D.  STATE['mode']:  None = the fit as the search had it;  'text' = own fit, the numbers of the stored text (STATE['t']) are used and the differences noted in STATE['d'];
'read' = own fit, numbers = own numbers + differences STATE['d']

SECOND the end points of the first and the last piece of a cover (leaves EP, EQ, EV, HL): a bisection in which numpy's power has another last digit on some processors. cube() is the exactly rounded third power on every
machine; near() gives an end point back: 'text' = the number of the stored text (STATE['T']) when it lies next to it, the step noted in STATE['c']; 'read' = with the noted steps"""
import math
import re
import struct

import numpy as np

STATE = dict(mode=None, t=[], d=[], i=0, n=0, md=(1, 1), T=[], c=[], k=0); T40 = 2. ** 40; LIT = r'(?:\(Int\.negSucc \(nat_lit (\d+)\)\)|\(Int\.ofNat \(nat_lit (\d+)\)\)|\(?(-?\d+)\)?)'
RUN = re.compile(r'\btd := (?:\(nat_lit )?(\d+)\)?, ld := (?:\(nat_lit )?(\d+)'); ROW = re.compile(r'pv := (?:\(nat_lit )?(\d+)\)?, c0 := %s, c1 := %s, c2 := %s, c3 := %s, ' % ((LIT,) * 4))


def reset(mode, t=(), d=(), T=(), c=()): STATE.update(mode=mode, t=list(t), d=list(d), i=0, n=0, md=(1, 1), T=list(T), c=list(c), k=0)


def two(a, b):
    """a b = p + e exactly (Dekker)"""
    p = a * b; t = 134217729. * a; ah = t - (t - a); al = a - ah; t = 134217729. * b; bh = t - (t - b); bl = b - bh; return p, ((ah * bh - p) + ah * bl + al * bh) + al * bl


def cube(x): h, l = two(x, x); H, L = two(h, x); return H + (L + l * x)


def bits(x): return struct.unpack('<q', struct.pack('<d', x))[0]
def unbits(n): return struct.unpack('<d', struct.pack('<q', n))[0]


def near(x):
    S = STATE; S['k'] += 1; x = float(x)
    if S['mode'] == 'text' and S['T']:
        y = min(S['T'], key=lambda q: abs(q - x))
        if y != x and abs(y - x) <= 1e-9 * abs(x): S['c'].append((S['k'], bits(y) - bits(x))); return y
    elif S['mode'] == 'read':
        for k, n in S['c']:
            if k == S['k']: return unbits(bits(x) + n)
    return x


def ends(y):
    """the numbers of a text that are doubles"""
    out = set()
    for a, b in re.findall(r'\(?(-?\d+) / (\d+)', y):
        a, b = int(a), int(b)
        if a and b & (b - 1) == 0 and a.bit_length() <= 53: out.add(a / b)
    return sorted(out)


def numbers(y):
    """[(td, ld, [four numbers in units of 2^-40 or None for every row])] of the runs in the text of a leaf"""
    P = [m for m in RUN.finditer(y)]; out = []
    for k, m in enumerate(P):
        q = y[m.end():P[k + 1].start() if k + 1 < len(P) else len(y)]; R = []
        for r in ROW.findall(q): v = [-int(r[1 + 3 * i]) - 1 if r[1 + 3 * i] else int(r[2 + 3 * i] or r[3 + 3 * i]) for i in range(4)]; R.append(None if r[0] == '5' or any(x % 2 ** 40 for x in v) else [x // 2 ** 40 for x in v])
        out.append((int(m[1]), int(m[2]), R))
    return out


def values(M, c):
    """M c for a real matrix and a complex vector, column by column"""
    x, y = c.real, c.imag; a = M[:, 0] * x[0]; b = M[:, 0] * y[0]
    for k in range(1, M.shape[1]):
        if x[k]: a = a + M[:, k] * x[k]
        if y[k]: b = b + M[:, k] * y[k]
    r = np.empty(len(a), complex); r.real = a; r.imag = b; return r


def mul(a, b): return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]
def size(a): return np.sqrt(a[0] * a[0] + a[1] * a[1])


def root3(x):
    """cube root of positive numbers, eight Newton steps from a power of two"""
    m, e = np.frexp(x); y = np.ldexp(np.ones_like(x), (e + 2) // 3)
    for _ in range(8): y = (2. * y + x / (y * y)) / 3.
    return y


def dot(a, b): return math.fsum((a * b).tolist())


def solve4(A):
    """least squares solution of A x = (1, .., 1) for four columns, orthogonal columns one after the other, twice"""
    Q, R = [], [[0.] * 4 for _ in range(4)]
    for j in range(4):
        v = A[:, j]
        for _ in range(2):
            for i in range(j): r = dot(Q[i], v); R[i][j] += r; v = v - r * Q[i]
        R[j][j] = math.sqrt(dot(v, v)); Q.append(v / R[j][j])
    one = np.ones(len(A)); b = []
    for i in range(4): b.append(dot(Q[i], one)); one = one - b[i] * Q[i]
    x = [0.] * 4
    for i in (3, 2, 1, 0): x[i] = (b[i] - math.fsum(R[i][k] * x[k] for k in range(i + 1, 4))) / R[i][i]
    return x


def own(AF, v, bx):
    """the four numbers in units of 2^-40, or None"""
    p = lambda z: (np.array(z.real), np.array(z.imag)); a, b, m, q = p(v['X2']), p(v['X1']), p(v['m5']), p(v['a3']); n = lambda z: mul(mul(z, z), z)
    w = root3(size(n(a)) / size(n(b)) * size(m) * size(q)); co = solve4(AF * w[:, None]); pc, h = [float(z) for z in bx[0]], [float(z) for z in bx[1]]
    c = [co[0] - math.fsum(co[i + 1] * pc[i] / h[i] for i in range(3))] + [co[i + 1] / h[i] for i in range(3)]
    return [int(round(x * T40)) for x in c]


def install(D):
    old, val, core = D.fit_, D.Box.val, D.Box.core

    def fit_(j, v, bx, om, und=False):
        S = STATE; k = S['n']
        if not und: S['n'] += 1
        r = old(j, v, bx, om, und)
        if S['mode'] is None or r is None or und or list(r[0]) == [1., 0., 0., 0.]: return r
        try: o = own(D.AF, v, bx)
        except (OverflowError, ValueError, ZeroDivisionError): o = [0] * 4
        i = S['i']; S['i'] += 1
        if S['mode'] == 'text':
            C = [R[k] for a, b, R in S['t'] if (a, b) == tuple(S['md']) and k < len(R) and R[k] is not None]; m = min(C, key=lambda q: max(abs(x - y) for x, y in zip(q, o))) if C else o; S['d'].append([x - y for x, y in zip(m, o)])
        else: m = [x + y for x, y in zip(o, S['d'][i])]
        return ([x / T40 for x in m],) + tuple(r[1:])

    def val_(s, k): return val(s, k) if STATE['mode'] is None else values(D.M125, s.pol(k)[0])

    def core_(s, *a): STATE.update(n=0, md=s.md); return core(s, *a)
    D.fit_ = fit_; D.Box.val = val_; D.Box.core = core_


def steps_text(c): return ' '.join('%d:%d' % q for q in c)
def steps_read(t): return [tuple(int(x) for x in q.split(':')) for q in t.split(' ')] if t else []
def text(d): return ' '.join(','.join(str(x) for x in q) for q in d)
def read(t): return [[int(x) for x in q.split(',')] for q in t.split(' ')] if t else []
