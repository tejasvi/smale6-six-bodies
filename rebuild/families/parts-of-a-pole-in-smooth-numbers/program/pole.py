"""A pole (a zero of the six equations at which 1/d12^2 = lam may vanish, where d12 is the distance of bodies 1 and 2) over a box in three
parameters, and the nine numbers from which a leaf starts.

A pole record of data/poles.jsonl: te, sg = signs, pc and h = centre and half widths of its box (unit 2^-64; parameters rho2, rho3, s),
x0 = approximate zero (a2, eps, phi, lam, r13, r23) at the centre, rR and rI = radii of the enclosure over the whole box."""
import json
import os

import mpmath as mp

import inverse as R  # noqa: F401
import programs as P
import record as E
import straight_line as C
import taylor as T

mp.mp.dps = 60; Z = 2. ** 64; DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data')
KIT = [T.mk_kit(g, 64, 192) for g in range(13)]; K7, K = KIT[7], KIT[5]; O7 = C.rops(K7)
EQ = json.load(open(DATA + '/equations.json')); EQS, OUT = [tuple(x) for x in EQ['program']], EQ['outputs']
# the front program: from (rho2, rho3, s, te, sg, a2, eps, phi, lam, r13, r23) to (rho2, rho3, s, a2, e, f, lam, d13/d12, d23/d12)
FRONT = [('v', i) for i in range(11)] + [('c', 1, 0), ('p', 2, 3), ('k', 12, 0, 1), ('s', 11, 13), ('a', 11, 13), ('m', 0, 5), ('m', 16, 14), ('a', 15, 17), ('m', 3, 5), ('a', 11, 6), ('m', 19, 20), ('m', 14, 1), ('i', 22), ('m', 4, 18), ('a', 11, 7), ('m', 24, 25), ('m', 26, 23), ('n', 27), ('i', 9), ('i', 10)]
NINE = [0, 1, 2, 5, 21, 28, 8, 29, 30]


class No(Exception):
    """a box that does not close: the reason, and how much the critical number changes along the three axes"""


class Numbers:
    """the operations of straight_line.tvalues on numbers with 60 digits"""
    zero = mp.mpc(0)
    def cst(s, a, b): return mp.mpc(a, b)
    def add(s, a, b): return a + b
    def sub(s, a, b): return a - b
    def mul(s, a, b): return a * b
    def neg(s, a): return -a
    def kmul(s, a, kr, ki): return a * mp.mpc(kr, ki)
    def cstD(s, kr, ki, e): return mp.mpc(kr, ki) / mp.mpf(2) ** e


def whole(v): return (int(mp.nint(v.real * Z)), int(mp.nint(v.imag * Z)))


def equations(par, x):
    r = C.tvalues(Numbers(), list(par) + list(x), EQS); return [r[i] for i in OUT]


def jacobian(par, x):
    r = equations(par, x); J = mp.matrix(6, 6)
    for j in range(6):
        d = mp.mpf(10) ** -25 * (1 + abs(x[j])); w = list(x); w[j] += d; g = equations(par, w)
        for i in range(6): J[i, j] = (g[i] - r[i]) / d
    return r, J


def zero(pole, c1, k=8):
    """the zero at the parameters c1, followed from the centre of the pole's box in k steps"""
    q64 = lambda v: mp.mpf(int(v)) / 2 ** 64; x = [mp.mpc(q64(a), q64(b)) for a, b in pole['x0']]; c0 = [q64(v) for v in pole['pc']]; tl = [mp.mpc(pole['te']), mp.mpc(pole['sg'])]
    for q in range(1, k + 1):
        par = [mp.mpc(a + (b - a) * mp.mpf(q) / k) for a, b in zip(c0, c1)] + tl
        for it in range(9 if q == k else 4):
            r, J = jacobian(par, x); d = mp.lu_solve(J, -mp.matrix(r)); x = [a + d[i] for i, a in enumerate(x)]
            if max(abs(v) for v in d) < mp.mpf(10) ** -40: break
    return x


def box(pole, path):
    """centre and half widths of the part of the pole's box with this path: a list of (axis, upper half ?)"""
    pc, h = list(pole['pc']), list(pole['h'])
    for a, up in path: assert h[a] % 2 == 0, 'this box can not be halved exactly'; h[a] //= 2; pc[a] += h[a] if up else -h[a]
    return pc, h


def record(pole, pc, h):
    """a zero over the box: centre, half widths, zero x0 and inverse y0 at the centre, radii; and the eleven numbers over the box as Taylor models"""
    c1 = [mp.mpf(int(v)) / 2 ** 64 for v in pc]; x = zero(pole, c1); te, sg = pole['te'], pole['sg']; r, J = jacobian([mp.mpc(v) for v in c1] + [mp.mpc(te), mp.mpc(sg)], x)
    if max(abs(v) for v in r) > mp.mpf(10) ** -30: raise No('no zero at the centre')
    Y = J ** -1; pc5, h5 = [int(v) for v in pc] + [te << 64, sg << 64], [int(v) for v in h] + [0, 0]; x0, y0 = [whole(v) for v in x], [[whole(Y[i, j]) for j in range(6)] for i in range(6)]
    KR, KM, KC, KY = KIT[12], KIT[7], KIT[8], KIT[4]; X, YY = C.newton(KIT, 5, 6, 8, 4, pc5, h5, x0, y0, EQS, OUT); rad = [1 << 20] * 12
    for it in range(24):
        ok, _, A, M, _ = E.checkE(KR, KM, KC, KY, 5, 6, EQS, OUT, pc5, h5, rad[:6], rad[6:], X, YY, detail=True)
        if ok: break
        rad = [max(rad[a], int(1.05 * (A[a] + sum(M[a][b] * rad[b] for b in range(12)) // 2 ** KR.S)) + 2) for a in range(12)]
        if max(rad) > 1 << 60: raise No('no record: the radii grow')
    if not ok: raise No('no record')
    return dict(pc=pc5, h=h5, x0=x0, y0=y0, rR=rad[:6], rI=rad[6:]), E.envMof(KR, KM, 6, pc5, h5, rad[:6], rad[6:], E.xR(KR, KC, X))


def rounded(z):
    """a complex model as (digits re, digits im, error re, error im) with digits that need fewer bits"""
    u = [T.psan(K, T.PM(int(x.v), 0, 0)) for x in z]; return (int(z[0].v), int(z[1].v)) + tuple(int(T.mag1(K, T.psub(K, x, y))) + 64 for x, y in zip(z, u))


def model(t):
    """the Taylor model that Lean reads from the four numbers of rounded()"""
    a, b = (T.psan(K, T.PM(int(v), 0, 0)) for v in t[:2]); return (T.PM(a.v, a.e + t[2], a.bd), T.PM(b.v, b.e + t[3], b.bd))


def front(env):
    """the nine numbers, four whole numbers each"""
    regs, ok, first = P.run_kins(K7, O7, list(env), FRONT)
    if not ok: raise No('front: reciprocal %r' % (first,))
    return [rounded(T.ccast(K7, K, regs[q])) for q in NINE]
