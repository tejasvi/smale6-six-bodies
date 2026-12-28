"""elimination.py: computes the certificate of an interval of a, exactly and without a search.

Wanted are polynomials L_r with   sum over r of  L_r R_r  =  p^4 e^2   up to terms that are heavier at both ends of the interval,
for the ten chart rows R_r below (variables lam, xi, eta, A, B, S, T and the four small ones Vt, p, e, t; lam may be divided by).
A monomial has the weight  I + K x  with  I = deg p + deg Vt + 3 deg t,  K = deg e + deg t  and  x = (4a - 4) / (4 - 2a);  p^4 e^2 has the weight 4 + 2x.
Terms that are heavier at both ends are left out from the beginning, so finitely many monomials in the small variables remain, the light ones.

1. T, S, A, B, xi, eta are eliminated in turn; each time a row is  unit * (variable - value).  The unit is a power of lam plus terms with small variables, its inverse a
   finite series.
2. Four rows in lam and the small variables remain.  Their parts without small variables have the greatest common divisor lam^2 - lam + 1; a Bezout sum of the rows is a row W
   with this part, and division by W leaves  c0 + c1 lam.
3. There the question is a system of linear equations over Q; its solution, put back step by step, gives the L_r.
The choice of the columns that carry the solution is fixed by their order and one prime number; all the rest is determined.  So the result is always the same.

An element is a dictionary  light monomial -> (s, f),  which stands for  lam^-s f  with f a polynomial in the seven large variables (or, in steps 2 and 3, in lam alone).
A light monomial is written as one number, Vt + 64 p + 64^2 e + 64^3 t (the exponents), so a product adds the numbers.  Needs python-flint."""
from fractions import Fraction
try: import flint
except ImportError: raise SystemExit('the package python-flint is missing: pip install python-flint (README.md, "Needs")')

BIG = ['lam', 'xi', 'eta', 'A', 'B', 'S', 'T']; NAMES = BIG + ['Vt', 'p', 'e', 't']; I = {n: i for i, n in enumerate(NAMES)}
C = flint.fmpq_mpoly_ctx.get(BIG, 'degrevlex'); G = C.gens(); LAM = G[0]; ONE = C.from_dict({(0,) * 7: 1}); PRIME = 2147483629
x = flint.fmpq_poly([0, 1]); PHI = x * x - x + 1


def number(m): return m[0] | m[1] << 6 | m[2] << 12 | m[3] << 18


def exponents(g): return g & 63, g >> 6 & 63, g >> 12 & 63, g >> 18


def chart_rows(F1):
    """the ten rows and six factors in all eleven variables; F1 (table data/chain.json) is the row  (B4 + 2 B9 + e (B1 - B2) - al0 R0 - be0 RT / 3) / p"""
    R = flint.fmpq_mpoly_ctx.get(NAMES, 'degrevlex'); lam, xi, eta, A, B, S, T, Vt, p, e, t = R.gens()
    P = 1 + p; Q = 1 + lam * p; x1 = 1 + e * p * xi; x2 = 1 + e * p * eta; k1 = 2 * lam + lam * lam * p - e * xi; k2 = 2 + p + e * (eta * P * P - xi)
    den = 3 + 3 * p + p * p; dt = 3 + 3 * lam * p + lam * lam * p * p; m = xi - eta
    o = {'B5': m * k2 - P**2 * x1 * x2, 'B6': A**2 * xi * k1 - Q**2 * x1, 'B7': B**2 * eta * (k1 - k2) - P**2 * Q**2 * x2,
         'B4': A**3 * P**2 * x2 * k1 + B**3 * x1 * (k2 - k1) + Q**2 * (S + T) * k2 - e * p * Vt * Q**2 * k2 - e * p * t * P**2 * Q**2 * (1 + e * (xi * P - eta)),
         'B10': Q**5 * m * m - A**5 * xi * xi * x2 * (Q**5 + S * x1 * x1) + B**5 * S * eta * eta * x1 * x1 * x1 - p * t * Q**5 * x1 * x1 * x2,
         'F1': R.from_dict({tuple(y): flint.fmpq(n, d) for y, n, d in F1}), 'R0': 1 + S * x1 + T * x2, 'RT': T * x2 * den + lam * dt,
         'B1': A**3 * xi + T * m - x1 * (Vt - t), 'B2': B**3 * eta - S * m - x2 * (Vt - t * P**3),
         'k1': k1, 'k1-k2': k1 - k2, 'x2 den': x2 * den, '-lam dt': -lam * dt, 'A': A, 'B': B}
    return {k: list(zip(f.monoms(), f.coeffs())) for k, f in o.items()}


def bezout(f, g):
    """s, h with  s f = h  modulo g, h the monic greatest common divisor, by Euclid's steps"""
    F, H, a, b = f, g, flint.fmpq_poly([1]), flint.fmpq_poly([0])
    while H != 0: q, r = divmod(F, H); F, H = H, r; a, b = b, a - q * b
    c = F[F.degree()]; return a / c, F / c


def certificate(a1, a2, F1, say=lambda *a: None):
    """{row: L_r}, every L_r as an element"""
    ends = [(4 * Fraction(a) - 4) / (4 - 2 * Fraction(a)) for a in (a1, a2)]; top = int(4 + 2 * max(ends)) + 3; high = int(2 + 4 / min(ends)) + 3
    small = [(v, i, k, l) for v in range(top) for i in range(top) for k in range(high) for l in range(high) if any(v + i + 3 * l + (k + l) * y <= 4 + 2 * y for y in ends)]
    light = {number(m) for m in small}; order = [number(m) for m in sorted(small, key=lambda m: (sum(m), m))]      # a product comes after its factors

    def total(t, z=LAM):
        """the sum of  z^-s f  over the pairs (s, f)"""
        s = max(a for a, _ in t); u = [f if a == s else f * z**(s - a) for a, f in t]
        while len(u) > 1: u = [a + b for a, b in zip(u[::2], u[1::2])] + ([u[-1]] if len(u) % 2 else [])
        return s, u[0]

    def gather(todo, z=LAM):
        o = {}
        for g, t in todo.items():
            y = total(t, z)
            if y[1] != 0: o[g] = y
        return o

    def add(*t, z=LAM):
        todo = {}
        for a in t:
            for g, y in a.items(): todo.setdefault(g, []).append(y)
        return gather(todo, z)

    def mul(a, b, z=LAM):
        todo = {}; o = {}
        for g in a:
            for h in b:
                if g + h in light: todo.setdefault(g + h, []).append((g, h))
        for k, t in todo.items():
            y = total([(a[g][0] + b[h][0], a[g][1] * b[h][1]) for g, h in t], z)
            if y[1] != 0: o[k] = y
        return o

    def neg(a): return {g: (s, -f) for g, (s, f) in a.items()}

    def element(terms):
        d = {}
        for m, c in terms:
            g = number(m[7:])
            if g in light: d.setdefault(g, {})[tuple(m[:7])] = c
        return {g: (0, C.from_dict(f)) for g, f in d.items()}

    def inverse(u):
        """1/u for a unit: its part without small variables is one power of lam with a coefficient; the rest from the low degrees upwards"""
        s, f = u[0]; (m, c), = zip(f.monoms(), f.coeffs()); w = {0: (m[0] - s, ONE * (1 / c))}; q = mul(u, w); del q[0]; o = {}; todo = {0: [(0, ONE)]}
        for g in order:
            if g not in todo: continue
            y = total(todo.pop(g))
            if y[1] == 0: continue
            o[g] = y
            for h, (r, k) in q.items():
                if g + h in light: todo.setdefault(g + h, []).append((y[0] + r, -(y[1] * k)))
        return mul(o, w)

    def part(a, i):
        """a by the powers of the large variable i"""
        d = {}
        for g, (s, f) in a.items():
            z = {}
            for m, c in zip(f.monoms(), f.coeffs()): z.setdefault(m[i], {})[m[:i] + (0,) + m[i + 1:]] = c
            for k, v in z.items(): d.setdefault(k, {})[g] = (s, C.from_dict(v))
        return d

    def put(f, i, val):
        """f with val in the place of variable i, and D with  f = that + (variable - val) D"""
        P = part(f, i); d = max(P, default=0); s = D = h = {}; pw = [{0: (0, ONE)}]
        for k in range(d, -1, -1): s = add(mul(s, val), P.get(k, {}))
        for _ in range(d - 1): pw.append(mul(pw[-1], val))
        for j in range(d):
            h = add({g: (r, G[i] * k) for g, (r, k) in h.items()}, pw[j])
            if j + 1 in P: D = add(D, mul(P[j + 1], h))
        return s, D
    R = {k: element(f) for k, f in chart_rows(F1).items()}; one = {0: (0, ONE)}
    now = {k: (R[k], {k: one}) for k in ('B5', 'B6', 'B7', 'B4', 'B10', 'F1', 'R0', 'RT', 'B1', 'B2')}      # every row with its combination of the chart rows
    now['RA'] = (add(mul(R['k1'], R['B1']), neg(mul(R['A'], R['B6']))), {'B1': R['k1'], 'B6': neg(R['A'])})
    now['RB'] = (add(mul(R['k1-k2'], R['B2']), neg(mul(R['B'], R['B7']))), {'B2': R['k1-k2'], 'B7': neg(R['B'])})

    def eliminate(name, row, value):
        f0, c0 = now.pop(row); val, U = value(f0); u = neg(inverse(U)); i = I[name]
        for k in list(now):
            f, c = now[k]; s, D = put(f, i, val)
            if not D: continue
            D = mul(u, D); c = dict(c)
            for r, q in c0.items():
                c[r] = add(c.get(r, {}), mul(D, q))
                if not c[r]: del c[r]
            now[k] = (s, c)
        say(name, 'eliminated')

    def linear(name):
        def value(f): P = part(f, I[name]); return neg(mul(P.get(0, {}), inverse(P[1]))), P[1]
        return value

    def fixed(name):
        """the root of f near the root of its part without small variables, by repetition"""
        def value(f):
            i = I[name]; P = part({0: f[0]}, i); u = neg(inverse(P[1])); root = val = mul(P.get(0, {}), u); rest = {g: y for g, y in f.items() if g}
            while True:
                new = add(root, mul(put(rest, i, val)[0], u))
                if not add(new, neg(val)): break
                val = new
            z, D = put(f, i, val)
            if z: raise SystemExit('not a root')
            return val, D
        return value
    eliminate('T', 'RT', lambda f: (mul(R['-lam dt'], inverse(R['x2 den'])), R['x2 den']))
    eliminate('S', 'R0', linear('S')); eliminate('A', 'RA', linear('A')); eliminate('B', 'RB', linear('B')); del now['B1'], now['B2']
    eliminate('xi', 'B5', fixed('xi')); eliminate('eta', 'B6', fixed('eta')); names = ('F1', 'B7', 'B4', 'B10')

    def alone(a):
        """an element without the variables xi .. T, with polynomials in lam"""
        o = {}
        for g, (s, f) in a.items():
            d = {m[0]: c for m, c in zip(f.monoms(), f.coeffs())}
            if any(any(m[1:]) for m in f.monoms()): raise SystemExit('a variable is left')
            o[g] = (s, flint.fmpq_poly([d.get(j, 0) for j in range(max(d) + 1)]))
        return o
    rows = {k: alone(now[k][0]) for k in names}; one = {0: (0, flint.fmpq_poly([1]))}
    # the Bezout sum of the parts without small variables
    co = {}; g = None
    for k in names:
        if 0 not in rows[k]: continue
        s, q = rows[k][0]; j = 0
        while q[j] == 0: j += 1      # q = lam^j times a polynomial that does not vanish at 0
        q = flint.fmpq_poly(q.coeffs()[j:]); low = j - s
        if g is None: g = q; co = {k: (low, flint.fmpq_poly([1]))}
        else: c, h = bezout(g, q); co = {i: (n, v * c) for i, (n, v) in co.items()}; co[k] = (low, (h - c * g) // q); g = h
    if g != PHI: raise SystemExit('another greatest common divisor')
    W = add(*(mul({0: co[k]}, rows[k], x) for k in co), z=x); s, f = W.pop(0)
    if f != PHI * x**s: raise SystemExit('the Bezout sum is wrong')
    say('Bezout sum', len(W))

    def divide(F):
        """F = q W + c0 + c1 lam; from the low degrees upwards, every light monomial once"""
        todo = {g: [y] for g, y in F.items()}; q = {}; c0 = {}; c1 = {}
        for g in order:
            if g not in todo: continue
            s, r = total(todo.pop(g), x)
            if r == 0: continue
            if s < 0: r = r * x**-s; s = 0
            c = (r % PHI) * x**(-s % 6) % PHI; z, y = divmod(r - x**s * c, PHI)      # lam^6 = 1 modulo lam^2 - lam + 1
            if y != 0: raise SystemExit('the division does not come out')
            if c[0] != 0: c0[g] = c[0]
            if c[1] != 0: c1[g] = c[1]
            if z == 0: continue
            q[g] = (s, z)
            for h, (r, k) in W.items():
                if g + h in light: todo.setdefault(g + h, []).append((s + r, -(z * k)))
        return q, c0, c1

    def times(a, b):
        o = {}
        for g, c in a.items():
            for h, d in b.items():
                if g + h in light: o[g + h] = o.get(g + h, 0) + c * d
        return o
    # linear equations: which combinations of the four rows, with coefficients c0 + c1 lam, give p^4 e^2
    mons = [number(m) for m in sorted(small, key=lambda m: (m[1], m[0], m[2], m[3]))]; n = len(mons); at = {g: i for i, g in enumerate(mons)}; target = number((0, 4, 2, 0))
    _, r0, r1 = divide({0: (0, x * x)}); cols = []; what = []
    for k in names:
        _, c0, c1 = divide(rows[k]); d1 = times(c1, r1)
        for g, c in c0.items(): d1[g] = d1.get(g, 0) + c
        for a, (u, v) in enumerate(((c0, c1), (times(c1, r0), d1))):      # the row, and lam times the row
            for m in mons:
                col = {at[m + g]: c for g, c in u.items() if m + g in light and c != 0}; col.update((at[m + g] + n, c) for g, c in v.items() if m + g in light and c != 0)
                cols.append(col); what.append((k, m, a))
    say('equations', 2 * n, 'columns', len(cols))

    def pivots(vectors, height):
        """which of the vectors are independent of those before them, modulo the prime"""
        M = flint.nmod_mat(height, len(vectors), PRIME)
        for j, v in enumerate(vectors):
            for i, c in v.items(): M[i, j] = c
        M = M.rref(); M = M[0] if isinstance(M, tuple) else M; o = []; i = 0
        for j in range(len(vectors)):
            if i < height and M[i, j] != 0: o.append(j); i += 1
        return o
    vec = [{i: int(c.p) * pow(int(c.q), -1, PRIME) % PRIME for i, c in v.items()} for v in cols]; J = pivots(vec + [{at[target]: 1}], 2 * n)
    if J and J[-1] == len(cols): raise SystemExit('p^4 e^2 is no combination')
    turned = [{} for _ in range(2 * n)]
    for jj, j in enumerate(J):
        for i, c in vec[j].items(): turned[i][jj] = c
    K = pivots(turned, len(J)); M = flint.fmpq_mat(len(J), len(J)); z = flint.fmpq_mat(len(J), 1)
    for a, i in enumerate(K):
        for jj, j in enumerate(J):
            if i in cols[j]: M[a, jj] = cols[j][i]
        if i == at[target]: z[a, 0] = flint.fmpq(1)
    sol = M.solve(z); say('solved, rank', len(J)); c2 = {k: {} for k in names}
    for jj, j in enumerate(J):
        c = sol[jj, 0]
        if c != 0: k, m, a = what[j]; c2[k].setdefault(m, [0, 0])[a] = c
    c2 = {k: {m: (0, flint.fmpq_poly(v)) for m, v in d.items()} for k, d in c2.items()}
    E = add({target: one[0]}, *(neg(mul(c2[k], rows[k], x)) for k in names), z=x); q, c0, c1 = divide(E)
    if c0 or c1: raise SystemExit('the solution does not fit')
    # back to the ten chart rows
    L = {}
    for k in names:
        f = add(c2[k], mul(q, {0: co[k]}, x), z=x) if k in co else c2[k]; f = {g: (s, C.from_dict({(j,) + (0,) * 6: c for j, c in enumerate(y.coeffs()) if c != 0})) for g, (s, y) in f.items()}
        for r, y in now[k][1].items(): L.setdefault(r, []).append(mul(f, y))
        say('put back', k)
    return {r: add(*t) for r, t in L.items()}
