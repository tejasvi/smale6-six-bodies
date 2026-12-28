"""boxes.py: boxes of the leaves of a tree, whole numbers at scale 2^80.

A cell is a box in (sig, w, s) with rho2' = sig^4, rho3' = w; a tree cuts it with planes.  A chart sees the box through (u, r, tau) = (sig^(4 g / N), sqrt w, s^3).
chart_box gives the smallest box with whole numbers around the image (whole-number arithmetic only, nothing is rounded twice)."""
from math import gcd

SC = 1 << 80
CACHE = {}


def root(a, n):
    """largest whole r with r^n <= a"""
    if a < 2:
        return a
    x = 1 << -(-a.bit_length() // n)
    while True:
        y = ((n - 1) * x + a // x ** (n - 1)) // n
        if y >= x:
            return x
        x = y


def power(v, num, den):
    """(floor, ceiling) of 2^80 (v / 2^80)^(num / den)"""
    k = (v, num, den)
    r = CACHE.get(k)
    if r is None:
        g = gcd(num, den)
        n, d = num // g, den // g
        q = v ** n
        s = SC ** (n - d) if n > d else 1
        if d > n:
            q *= SC ** (d - n)
        f = root(q // s, d)
        if len(CACHE) > 200000:
            CACHE.clear()
        r = CACHE[k] = (f, f + (f ** d * s < q))
    return r


def chart_box(N, g, lo, hi):
    """box in the parameters of the chart around the box lo, hi in (sig, w, s)"""
    e = ((4 * g, N), (1, 2), (3, 1))
    return [power(lo[i], *e[i])[0] for i in range(3)], [power(hi[i], *e[i])[1] for i in range(3)]


def leaves(tree, lo, hi):
    """[(number of the leaf, lo, hi)] of the places with a certificate, from left to right"""
    out, st = [], [(tree, tuple(lo), tuple(hi))]
    while st:
        t, a, b = st.pop()
        if t[0] == 'cert':
            out.append((t[1], a, b))
        elif t[0] == 'node':
            d, m = t[1], t[2]
            st.append((t[4], a[:d] + (m,) + a[d + 1:], b))
            st.append((t[3], a, b[:d] + (m,) + b[d + 1:]))
    return out


def spans(tree, lo, hi):
    """{number of the leaf: (lo, hi)}: a leaf that stands at several places of the tree has the box around all of them"""
    d = {}
    for i, a, b in leaves(tree, lo, hi):
        if i in d:
            p, q = d[i]
            a, b = tuple(map(min, p, a)), tuple(map(max, q, b))
        d[i] = a, b
    return d


def driver_box(N, g, lo, hi):
    """(pc, h) of a certificate made by certificate.py on the leaf lo, hi: the chart box, one unit wider where a root was taken, margin one part in 10,000"""
    a, b = chart_box(N, g, lo, hi)
    a = [max(a[0] - 1, 0), a[1] - 1, a[2]]
    b = [b[0] + 1, b[1] + 1, b[2]]
    h = [-((a[t] - b[t]) // 2) for t in range(3)]
    return [(a[t] + b[t]) // 2 for t in range(3)], [v + v // 10000 + 1 for v in h]
