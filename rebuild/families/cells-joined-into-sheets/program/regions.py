# The order of two numbers in a set follows CPython (Objects/setobject.c and the hash of numbers), written again here for two numbers:
# Copyright (c) 2001-2025 Python Software Foundation, PSF-2.0; the licence text stands in THIRD_PARTY of this release.
"""regions.py: regions of masses and their common points, exact (whole numbers and fractions only).
A region is a code f and a box b = (a0, a1, x0, x1, b0, b1) in units of 2^-40.  With tau, x, q the coordinates of the masses:
  f = 0        tau, x, 1/q         f = 1, 2, 5, 6   tau/q, x, q         (the first pair has 2^40 added)
  f = 3        tau, x, e           f = 4            -tau, x, e          (e^2 = q/|tau|)
A point of the masses is (T, X, Q, V): tau = T/V, x = X/V, q = Q/V; for f = 3, 4 the number e comes with it."""
from collections import defaultdict, deque
from fractions import Fraction as Fr
from math import ceil, gcd, isqrt

U = 1 << 40
S0 = 1 << 47
Q = (1, 2, 5, 6)


# ---- a short common point of two regions ----
def simple(lo, hi):
    """the dyadic number with the fewest binary places in [lo, hi], near the middle"""
    if lo >= hi:
        return lo
    k = 0
    while Fr(1, 1 << k) > hi - lo:
        k += 1
    k = max(k - 1, 0)
    while True:
        n = ceil(lo * (1 << k))
        if Fr(n, 1 << k) <= hi:
            v = Fr(round((lo + hi) / 2 * (1 << k)), 1 << k)
            return v if lo <= v <= hi else Fr(n, 1 << k)
        k += 1


def mid(lo, hi, a):
    """a short number of [lo, hi] at least the part a of the length away from both ends"""
    return simple(lo + a * (hi - lo), hi - a * (hi - lo)) if hi > lo else lo


def first(f, b):
    o = 0 if f in (3, 4) else U
    return Fr(b[0] - o, U), Fr(b[1] - o, U)


def tau_at(f, b, q):
    """the interval of tau of a region of code 0, 1, 2, 5, 6 at the height q"""
    if f == 0:
        return first(f, b) if b[4] * q <= U <= b[5] * q else None
    s0, s1 = first(f, b)
    return (s0 * q, s1 * q) if b[4] <= q * U <= b[5] else None


def q_range(f, b):
    return (Fr(U, b[5]), Fr(U, b[4])) if f == 0 else (Fr(b[4], U), Fr(b[5], U))


def whole(t, x, q):
    """(T, X, Q, V) with the least common V"""
    v = 1
    for z in (t, x, q):
        v = v * z.denominator // gcd(v, z.denominator)
    return int(t * v), int(x * v), int(q * v), v


def root(v, up):
    k = 1 << 60
    r = isqrt(v.numerator * k * k // v.denominator)
    return Fr(r + 1, k) if up else Fr(r, k)


def point(f, b, g, d, fx, fq, ft):
    """a short common point ((T, X, Q, V), e) of the regions (f, b) and (g, d), or None; fx, fq, ft: how far from the ends"""
    x0, x1 = Fr(max(b[2], d[2]), U), Fr(min(b[3], d[3]), U)
    if x0 > x1:
        return None
    x = mid(x0, x1, fx)
    far = f if f in (3, 4) else g if g in (3, 4) else None
    if far is None:
        l0, h0 = q_range(f, b)
        l1, h1 = q_range(g, d)
        lo, hi = max(l0, l1), min(h0, h1)
        if lo > hi:
            return None
        s0, s1 = first(f, b)
        r0, r1 = first(g, d)
        s0, s1 = max(s0, r0), min(s1, r1)
        if f in Q and g in Q:
            if s0 > s1:
                return None
            s, q = mid(s0, s1, ft), mid(lo, hi, fq)
            return whole(s * q, x, q), Fr(1)
        if f == 0 and g == 0:
            y = mid(1 / hi, 1 / lo, fq)
            return (whole(mid(s0, s1, ft), x, 1 / y), Fr(1)) if s0 <= s1 else None
        best = None
        for a in (fq, Fr(1, 2), Fr(1, 8), Fr(7, 8), Fr(0), Fr(1)):          # code 0 with 1, 2, 5, 6: the height with the widest common interval of tau
            q = simple(lo + a * (hi - lo) - (hi - lo) / 16 if a > 0 else lo, min(hi, lo + a * (hi - lo) + (hi - lo) / 16)) if hi > lo else lo
            i, j = (tau_at(f, b, q), tau_at(g, d, q)) if lo <= q <= hi else (None, None)
            if i and j:
                t0, t1 = max(i[0], j[0]), min(i[1], j[1])
                if t0 <= t1 and (best is None or t1 - t0 > 2 * (best[1] - best[0])):
                    best = (t0, t1, q)
        return (whole(mid(best[0], best[1], ft), x, best[2]), Fr(1)) if best else None
    sg = 1 if far == 3 else -1
    if f == g:
        e0, e1 = Fr(max(b[4], d[4]), U), Fr(min(b[5], d[5]), U)
        t0, t1 = Fr(max(b[0], d[0]), U), Fr(min(b[1], d[1]), U)
        if e0 > e1 or t0 > t1:
            return None
        e, t = mid(e0, e1, fq), mid(t0, t1, ft)
        return whole(sg * t, x, e * e * t), e
    m, o, h = (b, d, g) if f == far else (d, b, f)
    e0, e1, t0, t1 = Fr(m[4], U), Fr(m[5], U), Fr(m[0], U), Fr(m[1], U)
    r0, r1 = first(h, o) if h not in (3, 4) else (Fr(o[0], U), Fr(o[1], U))
    r0, r1 = (r0, r1) if sg > 0 else (-r1, -r0)
    if h in Q:
        if r1 <= 0:
            return None
        lo = max(e0, root(1 / r1, 1))
        hi = e1 if r0 <= 0 else min(e1, root(1 / r0, 0))
        if lo > hi:
            return None
        e = mid(lo, hi, fq)
        q0, q1 = max(Fr(o[4], U), t0 * e * e), min(Fr(o[5], U), t1 * e * e)
        if q0 > q1:
            return None
        q = mid(q0, q1, ft)
        return whole(sg * q / (e * e), x, q), e
    t0, t1 = max(t0, r0), min(t1, r1)
    if t0 > t1:
        return None
    t = mid(t0, t1, ft)
    lo, hi = max(e0, root(Fr(U, o[5]) / t, 1)), min(e1, root(Fr(U, o[4]) / t, 0))
    if lo > hi:
        return None
    e = mid(lo, hi, fq)
    return whole(sg * t, x, e * e * t), e


def in_box(f, c, h, w, e):
    """the point (w, e) in the coordinates of the box with centre c and half widths h (unit 2^-64): (n0, n1, n2, D), the coordinates are n/D"""
    t, x, q, v = w
    p = ((t, v), (x, v), (v, q)) if f == 0 else ((t if f == 3 else -t, v), (x, v), (e.numerator, e.denominator)) if f in (3, 4) else ((t, q), (x, v), (q, v))
    u, m = [], 1
    for (n, d), ci, hi in zip(p, c, h):
        n, d = (n << 64) - ci * d, d * hi
        g = gcd(n, d) if d > 0 else -gcd(n, d)
        u.append((n // g, d // g))
        m = m * (d // g) // gcd(m, d // g)
    return tuple(n * (m // d) for n, d in u) + (m,)


# ---- hulls, the order of a sheet, trees ----
def hull(f, b):
    """whole intervals of x, tau, q, tau/q that hold the region"""
    a0, a1, x0, x1, b0, b1 = b
    if f == 0:
        t = [(a0 - U) * b0, (a0 - U) * b1, (a1 - U) * b0, (a1 - U) * b1]
        return x0, x1, a0, a1, U * U // b1, -(-U * U // b0), S0 + min(t[:2]) // U, S0 - (-max(t[2:]) // U)
    if f == 3:
        return x0, x1, a0 + U, a1 + U, b0 * b0 * a0 // (U * U), -(-b1 * b1 * a1 // (U * U)), S0 + U ** 3 // (b1 * b1), S0 - (-U ** 3 // (b0 * b0))
    if f == 4:
        return x0, x1, U - a1, U - a0, b0 * b0 * a0 // (U * U), -(-b1 * b1 * a1 // (U * U)), S0 + (-U ** 3 // (b0 * b0)), S0 - U ** 3 // (b1 * b1)
    t = [(a0 - U) * b0, (a0 - U) * b1, (a1 - U) * b0, (a1 - U) * b1]
    return x0, x1, U + min(t[:2]) // U, U - (-max(t[2:]) // U), b0, b1, a0 + S0 - U, a1 + S0 - U


def order(cells, region):
    """the cells of a sheet in the order of its list: halved again and again across the widest of tau, q, (tau/q)/4"""
    c = {}
    for k in cells:
        h = hull(*region[k])
        c[k] = h[2] + h[3], h[4] + h[5], h[6] + h[7]

    def go(l):
        if len(l) == 1:
            return l
        w = [m * (max(c[k][a] for k in l) - min(c[k][a] for k in l)) for a, m in ((0, 4), (1, 4), (2, 1))]
        a = w.index(max(w))
        l = sorted(l, key=lambda k: c[k][a])
        return go(l[:len(l) // 2]) + go(l[len(l) // 2:])
    return go(sorted(cells))


def halves(a, b):
    """how a tree over the places a .. b-1 is divided: in the middle"""
    return a + (b - a) // 2, halves, halves


def powers(a, b):
    """.. after the largest power of 2 below its length"""
    m = 1
    while 2 * m < b - a:
        m *= 2
    return a + m, powers, powers


def grown(parts, right=halves):
    """.. for a sheet that grew: parts = the lengths of its lists, oldest first; the newest list is the right part of the tree"""
    def cut(a, b):
        return powers(a, b) if len(parts) == 1 else (sum(parts[:-1]), grown(parts[:-1], powers), right)
    return cut


# ---- the table of one slab ----
def place(v):
    """the hash of a whole number or fraction in a 64-bit Python"""
    p = (1 << 61) - 1
    h = abs(v.numerator) * pow(v.denominator, -1, p) % p
    return h if v.numerator >= 0 else -h if h != 1 else -2


def two(v):
    """the two numbers in the order in which CPython's set holds them; the tables were made in this order"""
    a, b = v
    if a == b:
        return (a,)
    i, h = place(a) & 7, place(b)
    j, p = h & 7, h & ((1 << 64) - 1)
    while j == i:
        p >>= 5
        j = (5 * j + 1 + p) & 7
    return (a, b) if i < j else (b, a)


def intervals(f, b):
    """exact intervals of tau, q, tau/q that bound the region (None: this one does not)"""
    a0, a1, _, _, b0, b1 = b
    if f == 0:
        return (Fr(a0 - U, U), Fr(a1 - U, U)), (Fr(U, b1), Fr(U, b0)), None
    if f == 3:
        return (Fr(a0, U), Fr(a1, U)), None, (Fr(U * U, b1 * b1), Fr(U * U, b0 * b0))
    if f == 4:
        return (Fr(-a1, U), Fr(-a0, U)), None, (Fr(-U * U, b0 * b0), Fr(-U * U, b1 * b1))
    return None, (Fr(b0, U), Fr(b1, U)), (Fr(a0 - U, U), Fr(a1 - U, U))


def meet(a, b):
    return a if b is None else b if a is None else (max(a[0], b[0]), min(a[1], b[1]))


def corners(i, j, *more):
    """the corners (tau, q) of the common part of regions, from their intervals"""
    v = [meet(x, y) for x, y in zip(i, j)]
    for k in more:
        v = [meet(x, y) for x, y in zip(v, k)]
    if any(r is not None and r[0] > r[1] for r in v):
        return []
    t, q, s = v
    ok = lambda z, r: r is None or r[0] <= z <= r[1]
    r = []
    if t and q:
        r += [(a, b) for a in two(t) for b in two(q) if ok(a / b, s)]
    if q and s:
        r += [(c * b, b) for c in two(s) for b in two(q) if ok(c * b, t)]
    if t and s:
        r += [(a, a / c) for a in two(t) for c in two(s) if c != 0 and a / c > 0 and ok(a / c, q)]
    return list(dict.fromkeys(r))


def planes(f, b):
    """the region as x0 <= x <= x1 and A tau + B q <= C"""
    a0, a1, x0, x1, b0, b1 = b
    if f == 0:
        h = (-U, 0, U - a0), (U, 0, a1 - U), (0, b0, U), (0, -b1, -U)
    elif f == 3:
        h = (-U, 0, -a0), (U, 0, a1), (b0 * b0, -U * U, 0), (-b1 * b1, U * U, 0)
    elif f == 4:
        h = (U, 0, -a0), (-U, 0, a1), (-b0 * b0, -U * U, 0), (b1 * b1, U * U, 0)
    else:
        h = (-U, a0 - U, 0), (U, U - a1, 0), (0, -U, -b0), (0, U, b1)
    return x0, x1, h


def holds(p, w):
    t, x, q, v = w
    x0, x1, h = p
    return x0 * v <= x * U <= x1 * v and all(a * t + b * q <= c * v for a, b, c in h)


def meeting(H):
    """the pairs i < j whose hulls meet"""
    X0, X1, T0, T1, Q0, Q1, R0, R1 = zip(*H)
    r = []
    for i, (x0, x1, t0, t1, q0, q1, r0, r1) in enumerate(H):
        r += [(i, j) for j in range(i + 1, len(H)) if t0 <= T1[j] and T0[j] <= t1 and q0 <= Q1[j] and Q0[j] <= q1 and x0 <= X1[j] and X0[j] <= x1 and r0 <= R1[j] and R0[j] <= r1]
    return r


def slab(reg, contacts):
    """reg = the regions of a slab (cut to it).  Every pair of regions whose hulls meet is settled: by a contact, or because both agree with a third one at a common corner.
    contacts = the numbers of the pairs that are settled by a contact, in the order in which they are taken.
    Gives (contacts (i, j, w), derived rows (i, j, k, number of the pair i k, of k j, w), for each region the pairs that it closes, number of pairs left open)"""
    n = len(reg)
    H = [hull(*r) for r in reg]
    V = [intervals(*r) for r in reg]
    B = [planes(*r) for r in reg]
    pairs, near = meeting(H), defaultdict(set)
    for i, j in pairs:
        near[i].add(j)
        near[j].add(i)
    number, W, who, at_pair = {}, [], [], {}
    for i, j in pairs:                                                        # all corners of all pairs, and who holds them
        cs = corners(V[i], V[j])
        l = []
        for x in two((max(reg[i][1][2], reg[j][1][2]), min(reg[i][1][3], reg[j][1][3]))):
            for t, q in cs:
                k = number.setdefault((x, t, q), len(W))
                if k == len(W):
                    w = whole(t, Fr(x, U), q)
                    W.append(w)
                    who.append([m for m in sorted(near[i] | {i}) if holds(B[m], w)])
                l.append(k)
        at_pair[(i, j)] = l
    at = [[] for _ in range(n)]
    for v, k in enumerate(who):
        for i in k:
            at[i].append(v)
    ats = [set(a) for a in at]
    group = [{i: [i] for i in k} for k in who]                                # at each corner: which regions agree there already
    done, queue = {}, deque()
    key = lambda i, j: (i, j) if i < j else (j, i)

    def settle(i, j, how):
        p = key(i, j)
        if p not in done:
            done[p] = how
            queue.append(p)

    def spread():
        while queue:
            i, j = queue.popleft()
            s, l = (i, j) if len(at[i]) <= len(at[j]) else (j, i)
            for v in at[s]:
                if v not in ats[l]:
                    continue
                g = group[v]
                a, b = g[i], g[j]
                if a is b:
                    continue
                for x in a:
                    if x != i and key(x, j) not in done:
                        settle(x, j, (x, j, i, v))
                    for y in b:
                        if y != j and key(x, y) not in done:
                            settle(x, y, (x, y, j, v))
                a.extend(b)
                for y in b:
                    g[y] = a
    for m in contacts:
        i, j = pairs[m]
        settle(i, j, at_pair[(i, j)][0])
        spread()
    more = True
    while more:                                                               # what is left: a third region at a corner of all three
        more = False
        for i, j in [p for p in pairs if p not in done]:
            for k in sorted(near[i] & near[j]):
                if key(i, k) not in done or key(k, j) not in done:
                    continue
                a, e = max(reg[m][1][2] for m in (i, j, k)), min(reg[m][1][3] for m in (i, j, k))
                w = [z for z in (whole(t, Fr(a, U), q) for t, q in (corners(V[i], V[j], V[k]) if a <= e else ())) if all(holds(B[m], z) for m in (i, j, k))]
                if w:
                    W.append(w[0])
                    settle(i, j, (i, j, k, len(W) - 1))
                    spread()
                    more = True
                    break
    no = {p: m for m, p in enumerate([p for p, h in done.items() if isinstance(h, int)] + [p for p, h in done.items() if not isinstance(h, int)])}
    ct = [(i, j, W[h]) for (i, j), h in done.items() if isinstance(h, int)]
    dr = [(h[0], h[1], h[2], no[key(h[0], h[2])], no[key(h[2], h[1])], W[h[3]]) for h in done.values() if not isinstance(h, int)]
    nb = [[] for _ in range(n)]
    for i, j in pairs:
        if (i, j) in no:
            nb[j].append((i, no[(i, j)]))
    return ct, dr, nb, len(pairs) - len(no)
