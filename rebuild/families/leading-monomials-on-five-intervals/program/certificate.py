"""certificate.py: takes the certificate of an interval from elimination.py and computes from it the cofactors in the sixteen variables of the Lean files.  Exact.

A certificate belongs to an interval of a and says:   sum over r of  L_r * R_r  =  p^4 e^2  +  terms of higher weight,
where the R_r are ten polynomials in the chart variables lam, xi, eta, A, B, S, T, Vt, p, e, t.  Every chart variable is a monomial (exponents may be negative)
in the sixteen variables of the Lean files (table CHART below).  The Lean files hold the same identity for the seventeen polynomials of data/rows.json; what is done here is
the change from the one form into the other, five linear steps (see change()).

A polynomial is a dictionary  number of the monomial -> coefficient.  The number of a monomial with the exponents x_0, .., x_15 is  sum of (x_j + 256) * 1024^j, as in the Lean
files, and above it stand its three weights; so a product with a monomial is one addition.  All coefficients of a certificate are kept as whole numbers over ONE common
denominator, the smallest one that serves for all steps; the smallest common denominator of the result comes out at the end."""
import json, os
from fractions import Fraction
from math import comb, gcd
import elimination

HERE = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data')
NAMES = ['cp', 'r13', 'r23', 'r12', 's', 't', 'z', 'u', 'p', 'q', 'X', 'Y', 'd', 'ga', 'gb', 'gc']      # p = r25 - 1 and q = r35 - 1 stand in the places of r25 and r35
PLACE = {n: i for i, n in enumerate(NAMES)}
CHART = [dict(q=1, p=-1), dict(X=1, p=1, r12=2), dict(Y=1, p=1, r12=2), dict(r13=1, r12=-1), dict(r23=1, r12=-1), dict(cp=1, s=1), dict(cp=1, t=1),
         dict(p=1, cp=1, u=-1, r12=-1), dict(p=1), dict(r12=-2, p=-2), dict(cp=1, p=1, r12=-1)]      # lam, xi, eta, A, B, S, T, Vt, p, e, t
W0 = (1, -1, -1, -1, -1, -1, -2, 2, 2, 2, 0, 0, 0, 2, 2, 2)      # half the weight at a = 0 ..
W1 = (0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, 1, 1, -1, -1, -1)      # .. and half of what a adds to it
VV = (1, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0)      # a third degree, for which every row has a lower bound
LOW, S0, S1, SV = 160, 220, 200, 180                       # places of the weights above the sixteen digits of ten bits
BIAS = 1 << 19                                                # added to every weight (a digit of twenty bits)


def step(x):
    """what the product with the monomial of exponents x adds to the number of a monomial"""
    return sum(v << (10 * j) for j, v in enumerate(x)) + (sum(a * b for a, b in zip(W0, x)) << S0) + (sum(a * b for a, b in zip(W1, x)) << S1) + (sum(a * b for a, b in zip(VV, x)) << SV)


ONE = sum(256 << (10 * j) for j in range(16)) + (BIAS << S0) + (BIAS << S1) + (BIAS << SV)      # the number of the monomial 1


def vector(**k):
    x = [0] * 16
    for n, v in k.items(): x[PLACE[n]] = v
    return x


CSTEP = [step(vector(**m)) for m in CHART]                    # the same for the eleven chart variables


def chart(*x): return sum(a * b for a, b in zip(x, CSTEP))


def add(a, b, c=1):
    """a += c b"""
    for k, v in b.items():
        s = a.get(k, 0) + v * c
        if s: a[k] = s
        else: a.pop(k, None)
    return a


def moved(a, d, c=1): return {k + d: v * c for k, v in a.items()}


def spread(terms):
    """a polynomial of data/rows.json with r25 = 1 + p and r35 = 1 + q: list of (exponents, coefficient)"""
    o = {}
    for x, c in terms:
        for j in range(x[8] + 1):
            for k in range(x[9] + 1):
                y = tuple(x[:8]) + (j, k) + tuple(x[10:]); o[y] = o.get(y, 0) + c * comb(x[8], j) * comb(x[9], k)
    return sorted((y, c) for y, c in o.items() if c)


def rows(): return {n: t for n, t in json.load(open(os.path.join(HERE, 'rows.json')))['rows']}


INTERVALS = {'V449TF': ('54/47', '16/13'), 'V449TD': ('16/13', '4/3'), 'V449TB': ('4/3', '10/7'), 'V449TA': ('10/7', '14/9'), 'V449TC': ('14/9', '5/3')}
# the chart rows as multiples of the rows of the Lean files: number in data/chain.json -> (chart row, monomial between them)
PARTNER = {0: ('R0', {}), 1: ('B1', dict(e=1, p=2, Vt=-1)), 2: ('B2', dict(e=1, p=2, Vt=-1)), 4: ('B4', dict(p=2, Vt=-1)), 5: ('B5', dict(e=1, p=2)), 6: ('B6', dict(e=1, p=2)),
           7: ('B7', dict(e=1, p=2)), 9: ('B9', dict(S=1, e=1, p=3, Vt=-1)), 10: ('B10', dict(e=2, p=2)), 'H': ('H', {})}


def ratio(c): f = Fraction(c); return f.numerator, f.denominator


def compute(tag, *say):
    """the certificate of an interval: (its small tables, {row: polynomial over the denominator D}, D)"""
    a1, a2 = INTERVALS[tag]; K = json.load(open(os.path.join(HERE, 'chain.json'))); H = {'interval': [*ratio(a1), *ratio(a2)], 'rows': [], 'relations': []}
    for k in ('F1', 'al0', 'be0'): H[k] = [(x, *ratio(c)) for x, c in K[k]]
    need = 3
    for _, _, d in H['al0'] + H['be0']: need = need // gcd(need, d) * d
    m = 1
    for name, s in K['levelD'].items():
        if s['R'] not in PARTNER: continue
        (x, c), = s['mono']; n, d = ratio(c); r, mono = PARTNER[s['R']]; x = list(x); m = m // gcd(m, n) * abs(n)
        for v, k in mono.items():
            for w, j in CHART[elimination.I[v]].items(): x[PLACE[w]] += k * j
        H['rows'].append((name, r, x, n, d)); H['relations'] += [(name, rel, [(y, int(c)) for y, c in terms]) for rel, terms in s['rel'].items()]
    P = elimination.certificate(a1, a2, H['F1'], *say); D = 1
    for d in P.values():
        for _, f in d.values():
            for c in f.coeffs():
                q = int(c.q)
                if D % q: D = D // gcd(D, q) * q
    D *= need * m; L = {}
    for r, d in P.items():
        o = L[r] = {}
        for g, (s, f) in d.items():
            base = ONE + chart(-s, 0, 0, 0, 0, 0, 0, *elimination.exponents(g))
            for x, c in zip(f.monoms(), f.coeffs()): o[base + sum(a * b for a, b in zip(x, CSTEP) if a)] = int(c.p) * (D // int(c.q))
        P[r] = None
    return H, L, D


def change(H, L, D):
    """{row of the Lean files: polynomial}: the cofactors over the same denominator D"""
    p, e = CSTEP[8], CSTEP[9]
    F = L.pop('F1', {}); E = {r: L.pop(r, {}) for r in ('B1', 'B2', 'B4', 'B5', 'B6', 'B7', 'B9', 'B10', 'R0', 'RT')}
    if L: raise SystemExit('unknown rows in a certificate: %s' % sorted(L))

    def times(a, t, c):
        """c times the small polynomial t (chart exponents, numerator, denominator) times a / p, over D"""
        o = {}
        for x, n, d in t:
            z = c[0] * n; w = c[1] * d; q = chart(*x) - p
            for k, v in a.items():
                v *= z; u, r = divmod(v, w)
                if r: raise SystemExit('the common denominator is too small')
                k += q; s = o.get(k, 0) + u
                if s: o[k] = s
                else: o.pop(k, None)
        return o
    # 1. p F1 = B4 + 2 B9 + e (B1 - B2) - al0 R0 - be0 RT / 3
    add(E['B1'], moved(F, e - p)); add(E['B2'], moved(F, e - p), -1); add(E['B4'], moved(F, -p)); add(E['B9'], moved(F, -p), 2)
    add(E['R0'], times(F, H['al0'], (-1, 1))); add(E['RT'], times(F, H['be0'], (-1, 3))); del F
    # 2. p RT = H - R0
    E['H'] = moved(E.pop('RT'), -p); add(E['R0'], E['H'], -1)
    # 3. every chart row is a monomial times a row of data/rows.json, up to multiples of the four relations rel1 .. rel4
    C = {}
    for name, r, x, mn, md in H['rows']:
        P = E.pop(r); o = {}; q = -step(x)
        for k, v in P.items():
            u, m = divmod(v * md, mn)
            if m: raise SystemExit('the common denominator is too small')
            o[k + q] = u
        C[name] = o
    if any(E.values()): raise SystemExit('rows left over: %s' % [r for r in E if E[r]])
    first = {n: C[n] for n in C}
    for name, rel, terms in H['relations']:
        if name not in first: continue
        o = C.get(rel, {})
        if rel in first and o is first[rel]: o = dict(o)
        C[rel] = o
        for y, c in spread(terms): add(o, moved(first[name], step(y)), -c)
    return {n: P for n, P in C.items() if P}
