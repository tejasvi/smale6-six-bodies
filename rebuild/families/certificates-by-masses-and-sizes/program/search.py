"""search.py: finds, for one tube, the tree of halved boxes on which every small box is excluded by the masses or by the sizes.

A tube is a box of three real parameters (centre pc, half widths h, in units 2^-64) and eight complex functions z0 .. z7 on it, given by polynomials of degree at most 6 with a radius.
On a small box  q = c + d u  the numbers of the configuration are computed as polynomials with a bound of the error (poly.py):  mu = m5/m1, N, L, M, kappa, s.
There are two signs of a square root ("lifts", +1 and -1); each small box has to be excluded for both.

rule M (masses): there is a half plane that contains m5/m1 on the whole box and no positive number.
rule S (sizes):  if m5/m1 is a positive number, the masses and the distances would break an inequality between them (constants X, c, k, k2 in units 1/1024).

The floating-point numbers below only PROPOSE the half plane, the constants and the direction of the next cut.  Every acceptance is decided with whole numbers, and Lean checks it again.
"""
import collections

from poly import MON, ONE, ONE_, conj, const, cube, hyp, inverse, low, math, near_inverse, poly, scale, times_i

# the 84 monomials of degree at most 6 in the order of the certificate, and how each one is a product of two earlier ones
TS = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)] + [(a, b, g - a - b) for g in range(2, 7) for a in range(g, -1, -1) for b in range(g - a, -1, -1)]
NUMBER = {m: i for i, m in enumerate(TS)}
PRODUCTS = []
for _a, _b, _c in TS[4:]:
    if _a:
        PRODUCTS.append((1, NUMBER[(_a - 1, _b, _c)]))
    elif _b:
        PRODUCTS.append((2, NUMBER[(_a, _b - 1, _c)]))
    else:
        PRODUCTS.append((3, NUMBER[(_a, _b, _c - 1)]))


class NoInverse(Exception):
    """an inverse does not exist on the whole box; the second argument is the polynomial that decides where to cut"""


class Tube:
    def __init__(s, kind, sign, pc, h, functions):
        """functions: eight triples (real parts, imaginary parts, radius), coefficients as {monomial: whole number}"""
        s.kind, s.sign, s.pc, s.h, s.z = kind, sign, pc, h, []
        # p = p1 + i p2 and s as linear forms of the box variables: constant, q0, q1, q2
        s.p = [(pc[0], pc[1]), (h[0], 0), (0, h[1])]
        s.s = [(pc[2], 0), (0, 0), (0, 0), (h[2], 0)]
        for re, im, rad in functions:
            s.z.append(([(re.get(m, 0), im.get(m, 0)) for m in TS], hyp(rad, rad)))


def combine(cs, mons, r=0):
    t = None
    for (p, q), m in zip(cs, mons):
        if p or q:
            v = type(m)(p * m.x - q * m.y, p * m.y + q * m.x, (abs(p) + abs(q)) * m.m, (abs(p) + abs(q)) * m.r, m.ok)
            t = v if t is None else t.add(v)
    return scale(t, 1, 0).wide(r)


def monomials(c, d):
    def line(i):
        xs = [0] * 35
        xs[0], xs[1 + i] = c[i], d[i]
        return poly(xs, [0] * 35, 0)
    m = [ONE] + [line(i) for i in range(3)]
    for a, b in PRODUCTS:
        m.append(m[a].mul(m[b]))
    return m


def inv(s, what):
    r = inverse(s, near_inverse(s))
    if not r.ok:
        raise NoInverse('inverse of ' + what, s)
    return r


def numbers(t, c, d):
    """the numbers of the configuration on the small box, for lift +1"""
    m = monomials(c, d)
    p, s = combine(t.p, m), combine(t.s, m)
    z = [combine(a, m, r) for a, r in t.z]
    kind = t.kind

    def sg(v):
        return v if t.sign > 0 else v.neg()
    r2, r3, z0 = z[1], z[2], z[0]
    p2 = p.mul(p)
    LL, MM = ONE.add(p2), ONE.sub(p2)
    iL, iM = inv(LL, 'L'), inv(MM, 'M')
    g = MM.mul(iL)
    x2 = g.mul(g)
    a22 = LL.mul(iM)
    a22 = a22.mul(a22)
    w = iL.mul(iL).times(4)
    x3 = z0.mul(z0)
    c7, c5, c6 = cube(z[7]).mul(w), cube(z[5]).mul(ONE.sub(x3)), cube(z[6]).mul(x2.sub(x3))
    if kind in 'AB':
        p3 = p2.mul(p)
        p4 = p2.mul(p2)
        p8 = p4.mul(p4)
        p9 = p8.mul(p)
    if kind != 'B':
        ip = inv(p, 'p')
    if kind == 'A':
        f = z[4]
        c12, c13, c23 = p8.mul(c7), p9.mul(c5), c6
        e3 = p9.mul(cube(z[3]))
        e = p3.mul(z[3])
        i3 = inv(cube(z[3]), 'z3^3')
        sm = r2.mul(c7).mul(ip).add(r3.mul(c5)).mul(i3)
    else:
        if kind == 'B':
            e, f = z[3], p3.mul(z[4])
            c12, c13, c23 = p8.mul(c7), c5, p9.mul(c6)
        elif kind == 'C':
            e, f = sg(z0).add(p2.mul(z[3])), z[4]
            c12, c13, c23 = ip.mul(c7), cube(ip).mul(c5), c6
        elif kind == 'D2':
            e, f = z[3], sg(LL.mul(z0)).add(p2.mul(z[4])).mul(iM)
            c12, c13, c23 = ip.mul(c7), c5, cube(ip).mul(c6)
        else:
            e, f = z[3], sg(LL.mul(z[3])).add(p2.mul(z[4])).mul(iM)
            i2 = ip.mul(ip)
            c12, c13, c23 = i2.mul(i2).mul(c7), c5, c6
        e3 = cube(e)
        sm = r2.mul(c12).add(r3.mul(c13)).mul(inv(e3, 'e^3'))
    if kind == 'D1' and t.sign > 0:
        df = p2.mul(z[3].times(2).add(z[4])).mul(iM).mul(f.mul(f).add(f.mul(e)).add(e.mul(e)))
    else:
        df = cube(f).sub(e3)
    mu = r2.add(a22).mul(c12).add(r3.mul(c13)).sub(r3.mul(a22).mul(c23)).mul(inv(df, 'f^3-e^3'))
    ef = e.mul(inv(f, 'f'))
    n = ONE.add(r2.mul(ef.mul(ef))).add(r3.mul(e.mul(e)))
    return dict(mu=mu, N=n, L=mu.add(sm), M=ONE.add(r2).add(r3), k=r2.add(r3).add(r2.mul(r3)), s=s)


def size_constants(sl):
    """constants in units 1/1024 for s >= sl / 2^64"""
    s = sl / 2 ** 64
    c = math.ceil((1 + s * s) / s * 1024 + 1)
    x = max(1024, -(-16 * c // 19), 1252)
    while 64 * (1024 * x + c * c) > 147 * x * x or 343 * x * x < 536870912:
        x += 1
    return x, c


def half_plane(mu, lift):
    """rule M: a direction w with Re w * lift <= 0 and Re (w mu) > 0 on the box, whole numbers / 2^10"""
    best = (-9., None, None)
    dx, dy = mu.dg()
    zc = complex(dx[0], dy[0])
    a = abs(zc) + 1e-300
    tries = []
    for w in ([1j, -1j, -lift] + [complex(-lift * math.cos(t), v * math.sin(t)) for t in (.4, .8, 1.2) for v in (1, -1)]):
        if (w * zc).real > 0:
            tries.append(((w * zc).real, w))
    tries.sort(key=lambda t: -t[0])
    for _, w in tries[:4]:
        wi = (int(round(w.real * 1024)), int(round(w.imag * 1024)))
        t = scale(mu, wi[0] << 54, wi[1] << 54)
        v = low(t) / a
        if v > best[0]:
            best = (v, wi, t)
        if v > 0:
            break
    return best


def widest(t):
    """the variable in which the real part varies most"""
    dx, _ = t.dg()
    v = [0, 0, 0]
    for m, x in zip(MON, dx):
        for i in range(3):
            if m[i]:
                v[i] += abs(x)
    return max(range(3), key=lambda i: v[i])


def rule(D, lift):
    """(rule with its constants, None) or (None, polynomial that decides the cut)"""
    mu = D['mu'] if lift > 0 else D['mu'].neg()
    v, w, t = half_plane(D['mu'], lift)
    if v > 0 and t.sure:
        return ('M', w), None
    sl = D['s'].dg()[0]
    sl = 2 * sl[0] - sum(abs(x) for x in sl) - D['s'].r - 1
    x, c = size_constants(sl)
    M = D['M']
    tx = M.times(1024).sub(mu.times(x - 1024))
    rx = low(tx)
    nb = None
    try:
        g = M.mul(mu).add(D['k'])
        ig = inv(g, 'G')
        n, l = D['N'], D['L']
        nn, ll = n.mul(conj(n)), l.mul(conj(l))
        k = max(1, int(round(1024 / abs(complex(*[y / 2 ** 64 for y in n.centre()])))))
        k2 = -(-1024 * 1024 // k)
        nb = scale(nn, k << 53, 0).add(const(k2 << 53, 0, 0))
        r = cube(nb).mul(ll).mul(mu.add(M)).mul(cube(ig))
        tr = ONE.sub(r)
        q = low(tr) / 2 ** 64
    except NoInverse as e:
        tr, q, nb = e.args[1], -9., None
    s = D['s']
    ss = s.times(c).sub(ONE.add(s.mul(s)).times(1024))
    if (q > 0 and rx >= 0 and tr.sure and tx.sure and low(ss) >= 0 and x >= 1024 and 16 * c <= 19 * x and 64 * (1024 * x + c * c) <= 147 * x * x and 343 * x * x >= 536870912 and k * k2 >= 1048576):
        return ('S', x, c, k, k2), None
    return None, (t if t is not None and (v > -1.2 or nb is None) else (tx if rx < 0 and q > 0 else tr))


def halves(c, d, ax):
    """the two halves of the box in the variable ax (the half widths are rounded up, so nothing is lost between them)"""
    for sg in (-1, 1):
        c2, d2 = list(c), list(d)
        d2[ax] = (d[ax] + 1) // 2
        c2[ax] = c[ax] + sg * d2[ax]
        yield tuple(c2), tuple(d2)


def find_tree(t, limit=5000, c=(0, 0, 0), d=(ONE_,) * 3, depth=0, count=None):
    """('lf', rule for lift +, rule for lift -) or ('nd', variable, left, right); None when more than `limit` boxes would be needed"""
    count = count if count is not None else [0]
    count[0] += 1
    if count[0] > limit or depth > 30:
        return None
    try:
        D = numbers(t, c, d)
        a, b = rule(D, 1), rule(D, -1)
        if a[0] and b[0]:
            return ('lf', a[0], b[0])
        ax = widest(a[1] if a[0] is None else b[1])
    except NoInverse as e:
        ax = widest(e.args[1])
    except OverflowError:                   # numbers too large for floating point, p near 0
        ax = 0 if d[0] * t.h[0] >= d[1] * t.h[1] else 1
    parts = []
    for c2, d2 in halves(c, d, ax):
        x = find_tree(t, limit, c2, d2, depth + 1, count)
        if x is None:
            return None
        parts.append(x)
    return ('nd', ax, parts[0], parts[1])


# ---- the same with the windows of a cell: only solutions with  w0 <= m2/m1 <= w1  and  w2 <= m3/m1 <= w3  matter

def outside(z, w):
    """number of the first window side that the whole box misses"""
    def k(n):
        return const(n, 0, 0)
    for n, t in enumerate((k(w[0]).sub(z[0]), z[0].sub(k(w[1])), k(w[2]).sub(z[1]), z[1].sub(k(w[3])))):
        if low(t) > 0 and t.sure:
            return n
    return None


def inside(z, w):
    def k(n):
        return const(n, 0, 0)
    return all(low(t) > 0 for t in (z[0].sub(k(w[0])), k(w[1]).sub(z[0]), z[1].sub(k(w[2])), k(w[3]).sub(z[1])))


def spread(z, w):
    """the larger variation of the two masses in units of its window, and the variable that causes it"""
    o = []
    for t, a, b in ((z[0], w[0], w[1]), (z[1], w[2], w[3])):
        dx, _ = t.dg()
        g = [abs(dx[1 + i]) for i in range(3)]
        o.append((2 * sum(abs(x) for x in dx[1:]) / (b - a), g.index(max(g)), t))
    m = max(o, key=lambda x: x[0])
    return m[0], widest(m[2])


def hopeless(D, lift):
    """the box lies on the surface where m5/m1 is a positive number, and rule S fails at its centre: a cut does not help"""
    def part(t):
        dx, _ = t.dg()
        return dx[0], sum(abs(x) for x in dx[1:]) + t.r
    mu = D['mu'] if lift > 0 else D['mu'].neg()
    c, v = part(times_i(mu).neg())
    r, w = part(mu)
    if abs(c) > .6 * v or r + w <= 0:
        return False

    def size(t):
        return abs(complex(*[y / 2 ** 64 for y in t.centre()]))
    M, m, k = D['M'].dg()[0][0] / 2 ** 64, r / 2 ** 64, D['k'].dg()[0][0] / 2 ** 64
    n, l = size(D['N']), size(D['L'])
    x, _ = size_constants(D['s'].dg()[0][0])
    if m <= 0:
        return False
    return n ** 3 * l * l * (m + M) >= (M * m + k) ** 3 * .97 or (x / 1024 - 1) * m > M * .97


def find_window_tree(t, w, limit=5000, maxdepth=40):
    """('wl', side), ('ho', rule or None, rule or None), ('nd', variable, left, right); returns the tree and the number of boxes that stay open"""
    root = []
    todo = collections.deque([((0, 0, 0), (ONE_,) * 3, 0, root)])
    n = left = 0
    while todo:
        c, d, depth, node = todo.popleft()
        n += 1
        ax = None
        lifts = [1, -1]
        found = {1: None, -1: None}
        m = monomials(c, d)
        z = [combine(t.z[j][0], m, t.z[j][1]) for j in (1, 2)]
        k = outside(z, w)
        if k is not None:
            node[:] = ['wl', k]
            continue
        ins = inside(z, w)
        wide, wax = (0, 0) if ins else spread(z, w)
        full = n + len(todo) >= limit or depth >= maxdepth
        try:
            D = numbers(t, c, d)
            a = {s: rule(D, s) for s in (1, -1)}
            found = {s: a[s][0] for s in (1, -1)}
            lifts = [s for s in (1, -1) if not a[s][0]]
            if not lifts:
                node[:] = ['ho', found[1], found[-1]]
                continue
            stuck = all(hopeless(D, s) for s in lifts)
            if full or (stuck and ins):
                node[:] = ['ho', found[1] or None, found[-1] or None]
                left += 1
                continue
            ax = wax if stuck or wide > 1 else widest(a[[s for s in lifts if not hopeless(D, s)][0]][1])
        except NoInverse as e:
            if full:
                node[:] = ['ho', None, None]
                left += 1
                continue
            ax = wax if wide > 1 else widest(e.args[1])
        except OverflowError:
            if full:
                node[:] = ['ho', None, None]
                left += 1
                continue
            ax = wax if wide > 1 else (0 if d[0] * t.h[0] >= d[1] * t.h[1] else 1)
        a, b = [], []
        node[:] = ['nd', ax, a, b]
        for (c2, d2), part in zip(halves(c, d, ax), (a, b)):
            todo.append((c2, d2, depth + 1, part))
    return root, left
