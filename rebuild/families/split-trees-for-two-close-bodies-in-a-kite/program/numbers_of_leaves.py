# The length of a complex number is formed after C. F. Borges, An Improved Algorithm for hypot(a,b), arXiv:1904.09481 (2019), as the GNU C Library does it.
"""numbers_of_leaves.py: the numbers of one leaf, in whole numbers.

A program P0 (a list of simple steps, read out of the text of a template file) is evaluated on a rectangle [xa, xb] x [ya, yb] with affine forms
    c + v s + t u + (at most e),   |s| <= 1, |u| <= 1,   all four numbers whole, in units of 2^-60.
Every step but two is fixed by the forms before it.  The quotient and the inverse square root of a complex number need witnesses (the form of the result
and its error bound), and these are what a leaf of the Lean files holds.  They are computed here from the rectangle alone.

One place uses floating point: the inverse square root of a complex number starts from a value in double precision, and the two slopes of its form keep the
last digits of that value.  Every operation there is written out below, one rounding each, so the result is the same on every machine.  The modulus was
taken from a C library that does not always round it correctly; here it is rounded correctly, and `step` moves it by so many units in the last place where
the library gave the neighbour (the table of these places belongs to the data)."""
import math, re
S = 1 << 60; HALF = (1 << 180); FULL = (1 << 181) - 1


def nearest(n, d):
    """the whole number nearest to n / d"""
    if d < 0: n, d = -n, -d
    return (2 * n + d) // (2 * d)


def product(a, b):
    a0, a1, a2, a3 = a; b0, b1, b2, b3 = b; p = a1 * b1; q = a2 * b2; r = a1 * b2 + a2 * b1; la = abs(a0) + abs(a1) + abs(a2); lb = abs(b0) + abs(b1) + abs(b2)
    return ((2 * a0 * b0 + p + q) >> 61, (a0 * b1 + a1 * b0) >> 60, (a0 * b2 + a2 * b0) >> 60, 3 - (-(abs(p) + abs(q) + 2 * abs(r)) >> 61) - (-(la * b3 + lb * a3 + a3 * b3) >> 60))


def square(a):
    a0, a1, a2, a3 = a; p = a1 * a1; q = a2 * a2; l = abs(a0) + abs(a1) + abs(a2)
    return ((2 * a0 * a0 + p + q) >> 61, (2 * a0 * a1) >> 60, (2 * a0 * a2) >> 60, 3 - (-(p + q + 4 * abs(a1 * a2)) >> 61) - (-(2 * l * a3 + a3 * a3) >> 60))


def size(a): return abs(a[0]) + abs(a[1]) + abs(a[2]) + a[3]


def quotient(a, b):
    """form of a / b, or None where b may vanish"""
    b0, b1, b2, b3 = b; low = abs(b0) - abs(b1) - abs(b2) - b3
    if low <= 0: return None
    a0, a1, a2, a3 = a; bb = b0 * b0; c = nearest(a0 << 60, b0); v = nearest((a1 * b0 - a0 * b1) << 60, bb); t = nearest((a2 * b0 - a0 * b2) << 60, bb); m = product((c, v, t, 0), b)
    return (c, v, t, -(-(size((m[0] - a0, m[1] - a1, m[2] - a2, m[3] + a3)) << 60) // low))


def modulus(a, b, step):
    """square root of a^2 + b^2 for two doubles, rounded to the nearest double, then moved by step units in the last place"""
    if a == 0 or b == 0: h = abs(a) + abs(b); return math.nextafter(h, math.inf if step > 0 else 0.0) if step else h
    k = 53 - min(math.frexp(a)[1], math.frexp(b)[1]); x = int(math.ldexp(a, k)); y = int(math.ldexp(b, k)); n = x * x + y * y
    e = max(0, 56 - (n.bit_length() >> 1)); n <<= 2 * e; r = math.isqrt(n); cut = r.bit_length() - 53; q = r >> cut; rest = r & ((1 << cut) - 1); half = 1 << (cut - 1)
    if rest > half or (rest == half and (r * r != n or q & 1)): q += 1
    return math.ldexp(q + step, cut - e - k)


def over(p, q, r, s):
    """(p + i q) / (r + i s) in double precision by Smith's formula (Algorithm 116, Communications of the ACM 5, 1962)"""
    if abs(r) >= abs(s): f = s / r; d = r + s * f; return (p + q * f) / d, (q - p * f) / d
    f = r / s; d = r * f + s; return (p * f + q) / d, (q * f - p) / d


def rounded(n):
    """n / 2^181, rounded to the nearest whole number (to the even one of two)"""
    q = n >> 181; r = n & FULL; return q + 1 if r > HALF or (r == HALF and q & 1) else q


def inverse_root(z, w, step):
    """(form of the real part, form of the imaginary part, lower bound of |z|, lower bound of the real part) of (z + i w)^(-1/2), or None"""
    a = square(z); b = square(w); low = a[0] + b[0] - abs(a[1] + b[1]) - abs(a[2] + b[2]) - a[3] - b[3]
    if low <= 0: return None
    zmin = math.isqrt(low << 60)
    if zmin <= 0: return None
    x = z[0] / S; y = w[0] / S; ax = abs(x) / 8.0; s = 2.0 * math.sqrt(ax + modulus(ax, abs(y) / 8.0, step)); d = abs(y) / (2.0 * s)      # the square root of x + i y
    if x >= 0: r, i = s, math.copysign(d, y)
    else: r, i = d, math.copysign(s, y)
    p, q = over(1.0, 0.0, r, i)
    if p <= 0: return None
    hp, hq = -0.5 * p, -0.5 * q; f, g = z[1] / S, w[1] / S; v = over(hp * f - hq * g, hp * g + hq * f, x, y); f, g = z[2] / S, w[2] / S; t = over(hp * f - hq * g, hp * g + hq * f, x, y)
    c = int(round(p * S)); e = int(round(q * S)); z0 = z[0]; w0 = w[0]; v0 = int(round(v[0] * S)); v1 = int(round(v[1] * S)); t0 = int(round(t[0] * S)); t1 = int(round(t[1] * S))
    for _ in range(3):      # d <- d (3 - d^2 z) / 2, each time rounded to units of 2^-60
        m = c * c - e * e; n = 2 * c * e; k = (3 << 180) - (m * z0 - n * w0); l = -(m * w0 + n * z0); c, e = rounded(c * k - e * l), rounded(c * l + e * k)
    dmin = c - abs(v0) - abs(t0)
    if dmin <= 0: return None
    zlow = z[0] - abs(z[1]) - abs(z[2]) - z[3]; zmax = size(z) + size(w); dlow = 0
    if zlow > 0:
        top = zlow << 180; dlow = math.isqrt(top) // max(1, zmax)
        while dlow > 0 and (dlow * zmax) ** 2 > top: dlow -= 1
    g = (c, v0, t0, 0); h = (e, v1, t1, 0); a = square(g); b = square(h); m = product(g, h); a = (a[0] - b[0], a[1] - b[1], a[2] - b[2], a[3] + b[3]); m = (2 * m[0], 2 * m[1], 2 * m[2], 2 * m[3])
    f = product(a, z); g = product(m, w); h = product(a, w); k = product(m, z); far = size((f[0] - g[0] - S, f[1] - g[1], f[2] - g[2], f[3] + g[3])) + size((h[0] + k[0], h[1] + k[1], h[2] + k[2], h[3] + k[3]))
    err = -(-(far << 120) // (zmin * (dmin + dlow)))
    return (c, v0, t0, err), (e, v1, t1, err), zmin, dlow


def steps(text):
    """the steps of the program P0 and the list of tests, read out of the text of a template file"""
    i = text.index('def P0 : List Op := ['); j = text.index(']', i + 25); ops = []
    for s in text[i + 21:j].split(',\n'): a = s.replace('(', '').replace(')', '').split(); ops.append((a[0][1:],) + tuple(int(x) for x in a[1:]))
    i = text.index('def test : Test := ') + 19; j = text.index('\n', i); return ops, [[(int(a), int(b)) for a, b in re.findall(r'\((\d+), \(?(-?\d+)\)?\)', c)] for c in re.findall(r'\[(\([^\[\]]*\))\]', text[i:j])]


def compiled(ops, tests):
    """one Python function for the whole program: run(xm, xh, xe, ym, yh, ye, iv, near) gives the number of steps done, the signs of the tested registers, the witnesses"""
    want = {r for t in tests for r, s in t}; L = ['def run(xm, xh, xe, ym, yh, ye, iv, near):', ' W = []; P = {}; q = 0']; zero = {}; full = set(); k = ni = 0; n = 0
    def v(i): return '(c%d, v%d, t%d, e%d)' % (i, i, i, i)
    def need(i):      # l = |c| + |v| + |t|
        if i not in full: full.add(i); L.append(' l%d = abs(c%d) + abs(v%d) + abs(t%d)' % (i, i, i, i))
        return 'l%d' % i
    for n, o in enumerate(ops):
        m = o[0]; new = [k]
        if m == 'cnst': L.append(' c%d = %d; v%d = t%d = e%d = 0' % (k, o[1], k, k, k)); zero[k] = o[1]
        elif m == 'vx': L.append(' c%d = xm; v%d = xh; t%d = 0; e%d = xe' % (k, k, k, k))
        elif m == 'vy': L.append(' c%d = ym; v%d = 0; t%d = yh; e%d = ye' % (k, k, k, k))
        elif m == 'ival': L.append(' c%d, e%d = iv[%d]; v%d = t%d = 0' % (k, k, ni, k, k)); ni += 1
        elif m in ('add', 'sub'):
            a, b = o[1:]; s = '+' if m == 'add' else '-'
            if b in zero: L.append(' c%d = c%d %s c%d; v%d = v%d; t%d = t%d; e%d = e%d' % (k, a, s, b, k, a, k, a, k, a))
            else: L.append(' c%d = c%d %s c%d; v%d = v%d %s v%d; t%d = t%d %s t%d; e%d = e%d + e%d' % (k, a, s, b, k, a, s, b, k, a, s, b, k, a, b))
        elif m == 'neg': a = o[1]; L.append(' c%d = -c%d; v%d = -v%d; t%d = -t%d; e%d = e%d' % (k, a, k, a, k, a, k, a))
        elif m == 'scl': f, a = o[1:]; L.append(' c%d = %d * c%d; v%d = %d * v%d; t%d = %d * t%d; e%d = %d * e%d' % (k, f, a, k, f, a, k, f, a, k, abs(f), a))
        elif m == 'mul':
            a, b = o[1:]
            if a in zero: a, b = b, a
            if b in zero: L.append(' c%d = (c%d * c%d) >> 60; v%d = (v%d * c%d) >> 60; t%d = (t%d * c%d) >> 60; e%d = 3 - (-(%d * e%d) >> 60)' % (k, a, b, k, a, b, k, a, b, k, abs(zero[b]), a))
            else:
                la, lb = need(a), need(b); d = dict(k=k, a=a, b=b)
                L.append(' p = v{a} * v{b}; r = t{a} * t{b}; c{k} = (2 * c{a} * c{b} + p + r) >> 61; v{k} = (c{a} * v{b} + v{a} * c{b}) >> 60; t{k} = (c{a} * t{b} + t{a} * c{b}) >> 60; e{k} = 3 - (-(abs(p) + abs(r) + 2 * abs(v{a} * t{b} + t{a} * v{b})) >> 61) - (-(l{a} * e{b} + l{b} * e{a} + e{a} * e{b}) >> 60)'.format(**d))
        elif m == 'sq':
            a = o[1]; need(a); d = dict(k=k, a=a)
            L.append(' p = v{a} * v{a}; r = t{a} * t{a}; c{k} = (2 * c{a} * c{a} + p + r) >> 61; v{k} = (2 * c{a} * v{a}) >> 60; t{k} = (2 * c{a} * t{a}) >> 60; e{k} = 3 - (-(p + r + 4 * abs(v{a} * t{a})) >> 61) - (-(2 * l{a} * e{a} + e{a} * e{a}) >> 60)'.format(**d))
        elif m == 'abs':
            a = o[1]; d = dict(k=k, a=a)
            L += [' r = abs(v{a}) + abs(t{a}) + e{a}'.format(**d), ' if c{a} - r >= 0: c{k} = c{a}; v{k} = v{a}; t{k} = t{a}; e{k} = e{a}'.format(**d), ' elif c{a} + r <= 0: c{k} = -c{a}; v{k} = -v{a}; t{k} = -t{a}; e{k} = e{a}'.format(**d),
                  ' else: r += abs(c{a}); c{k} = r // 2; v{k} = t{k} = 0; e{k} = (r + 1) // 2'.format(**d)]
        elif m == 'dvd': L += [' r = quotient(%s, %s)' % (v(o[1]), v(o[2])), ' if r is None: return %d, P, W' % n, ' c%d, v%d, t%d, e%d = r; W.append(r)' % (k, k, k, k)]
        elif m == 'cisq':
            a, b = o[1:]; new = [k, k + 1]
            L += [' if not (c%d > abs(v%d) + abs(t%d) + e%d or abs(c%d) > abs(v%d) + abs(t%d) + e%d): return %d, P, W' % (a, a, a, a, b, b, b, b, n),
                  ' r = inverse_root(%s, %s, near.get(q, 0) if near else 0); q += 1' % (v(a), v(b)), ' if r is None: return %d, P, W' % n, ' c%d, v%d, t%d, e%d = r[0]; c%d, v%d, t%d, e%d = r[1]; W += [r[0], r[1], (r[2], r[3], 0, 0)]' % ((k,) * 4 + (k + 1,) * 4)]
        else: raise ValueError('unknown step ' + m)
        for i in new:
            if i in want: L.append(' r = abs(v%d) + abs(t%d) + e%d; P[%d] = 1 if c%d > r else -1 if -c%d > r else 0' % (i, i, i, i, i, i))
        k += len(new)
    L.append(' return %d, P, W' % len(ops)); space = {'quotient': quotient, 'inverse_root': inverse_root}; exec(compile('\n'.join(L), 'P0', 'exec'), space); return space['run']


def leaf(run, tests, box, iv, near=None):
    """(number of steps, number of the first test that holds, witnesses) on the rectangle box, or None where no test holds"""
    xa, xb, ya, yb = box; n, P, W = run((xa + xb) // 2, (xb - xa + 1) // 2, (xa + xb) & 1, (ya + yb) // 2, (yb - ya + 1) // 2, (ya + yb) & 1, iv, near)
    for j, t in enumerate(tests):
        if t and all(r in P and (P[r] == s if s else P[r] != 0) for r, s in t): return n, j, W
    return None


def packed(n, j, W):
    """the one number that stands in the Lean text for a leaf"""
    z = [2 * x if x >= 0 else -2 * x - 1 for a in W for x in a]; w = max([x.bit_length() for x in z] + [1]); p = 0
    for x in reversed(z): p = p << w | x
    return n + (j << 12) + (w << 18) + (len(z) << 26) + (p << 36)
