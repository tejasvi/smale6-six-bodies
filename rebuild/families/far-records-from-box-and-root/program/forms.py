"""forms.py: the written forms of the numbers, and the half-widths of the rectangle round a record"""
import re, sys
from charts import SC, WPOS, C3POS, MONO, AT
if hasattr(sys, 'set_int_max_str_digits'): sys.set_int_max_str_digits(0)        # the packed numbers have some ten thousand digits


def _up(x): return -((-x) // SC)


def half_widths(F, r, h):
    """14 half-widths by the plain formula: deviation of the polynomial over the box + radius + one part in a thousand; the written ones differ by small numbers (table)"""
    o = []
    for f, q in zip(F, r):
        d = sum(_up(abs(f[1 + t]) * h[t]) for t in range(3)) + sum(_up(_up(abs(v) * h[p[0]]) * h[p[1]]) for p, v in zip(WPOS, f[4:10])) + sum(_up(_up(_up(abs(v) * h[p[0]]) * h[p[1]]) * h[p[2]]) for p, v in zip(C3POS, f[10:20])) + q
        o.append(d + max(8, d // 1000))
    return o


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
def list4(M): return '[%s]' % ', '.join(list3(r) for r in M)


def table2(c):
    """the six second order numbers as a 3 x 3 table, zeros below the diagonal"""
    M = [[0] * 3 for _ in range(3)]
    for (s, t), x in zip(WPOS, c): M[s][t] = x
    return M


def table3(c):
    """the ten third order numbers as a 3 x 3 x 3 table, zeros where the places do not rise"""
    M = [[[0] * 3 for _ in range(3)] for _ in range(3)]
    for (u, s, t), x in zip(C3POS, c): M[u][s][t] = x
    return M


def shift_term(re_, im_, pc):
    """second and third order part of one unknown as a term in p - pc, out of its two rows of coefficients"""
    T = []
    for m in MONO:
        if sum(m) < 2: continue
        a, b = re_[AT[m]], im_[AT[m]]
        if a == 0 and b == 0: continue
        x = '(CE.cst (%d) (%d))' % (a, b)
        for s, e in enumerate(m):
            for _ in range(e): x = '(CE.mul %s (CE.sub (CE.var %d) (CE.cst (%d) (0))))' % (x, s, pc[s])
        T.append(x)
    if not T: return '(CE.cst (0) (0))'
    r = T[0]
    for x in T[1:]: r = '(CE.add %s %s)' % (r, x)
    return r
