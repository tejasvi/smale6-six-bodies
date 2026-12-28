"""low_a.py: the 72 solutions of the families V0, Up, Um, L1, L2 near the lower edge n1 = 0 of the end chart, in programs that are regular there (n2 takes the place of n1: nu = n1 / n2, ka = n3 / n2, nu + A2 + ka A3 = 0).
The solutions are counted by v; the letter n at the end of a name: s goes to 1 at the edge and the unknown carries the factor nu."""
from fractions import Fraction
import centre_roots
import end_kit as EK
mp = EK.mp; V = EK.V; _e = EK._e


def pdiv(A, B):
    """exact quotient A / B in Z[T, G] (power series in T, B0(G) of positive degree)."""
    A = {k: Fraction(c) for k, c in A.items()}; Bk = {}
    for (i, j), c in B.items(): Bk.setdefault(i, {})[j] = Fraction(c)
    d0 = max(Bk[0]); lead = Bk[0][d0]; Q = {}
    for i in range(0, max(a for a, _ in A) + 1):
        while True:
            js = [j for (a, j), c in A.items() if a == i and c != 0]
            if not js: break
            j = max(js); assert j >= d0, 'not divisible'
            q = A[(i, j)] / lead; Q[(i, j - d0)] = Q.get((i, j - d0), 0) + q
            for ib, row in Bk.items():
                for jb, c in row.items(): key = (i + ib, j - d0 + jb); A[key] = A.get(key, 0) - q * c
    assert all(c == 0 for c in A.values()), 'remainder'; assert all(c.denominator == 1 for c in Q.values() if c != 0); return {k: int(c) for k, c in Q.items() if c != 0}
PN1, PN2 = EK.PN1, EK.PN2
PN2c = EK.pmul(PN2, EK.pmul(PN2, PN2))
PXN = pdiv(EK.padd(EK.PRAD, PN2c, -1), PN1)
PXJ = pdiv(EK.PXI, PN1)
NAMES = ['t', 't2', 't3', 't4', 't6', 'a2', 'A2', 'eh', 'nu', 'ka', 'w1', 'w2', 'w3', 'A3', 'a3', 'iA2', 'vUp', 'vUm', 'om', 'om2', 'ma2', 'Psh', 'ep']
NB = len(NAMES) + 1; B = {n: V(i + 1) for i, n in enumerate(NAMES)}; y = V(0)


def tp(n):
    if n == 0: return _e(1)
    parts = []
    while n >= 6: parts.append(B['t6']); n -= 6
    for e, k in ((4, 't4'), (3, 't3'), (2, 't2'), (1, 't')):
        if n >= e: parts.append(B[k]); n -= e
    acc = parts[0]
    for q in parts[1:]: acc = acc * q
    return acc


def prog(name):
    t, t2, t3, t4, t6, a2, A2, eh, nu, ka, w1, w2, w3, A3, a3, iA2, vUp, vUm, om, om2, ma2, Psh, ep = (B[n] for n in NAMES)
    OMS = {1: om, 2: om2}; T13 = lambda v: -((1 - A3) * (A3 - v * v)); T23 = lambda s: -((A2 - A3) * (A3 - A2 * s * s)); st = []; refs = []; n = [NB]
    def step(kind, R, nm): st.append((kind, R)); refs.append(nm); n[0] += 1; return V(n[0] - 1)
    zero = name.endswith('n')                                    # classes with s -> 1: exact factor nu
    def K1of(s, v3m1, iq): return (A3 - A2 * s) * (t2 * ep - v3m1 * iq)       # D23 = nu K1
    fam = name[:2]
    if fam == 'V0':
        v = t3 * (nu * y) if zero else t3 * y
        s = step('cbrt', -((nu * v ** 3 + ka * A3) * iA2), 's'); U12 = step('rsqrt', eh * (A2 * s ** 2 - v ** 2), 'U12'); u13 = step('rsqrt', T13(v), 'u13'); u23 = step('rsqrt', T23(s), 'u23')
        D12 = A2 * A2 * s ** 2 - v ** 2; D13 = A3 * A3 - v ** 2
        if zero: iq = step('inv', s * s + s + 1, 'iq'); D23 = K1of(s, v ** 3 - 1, iq); d23 = (D23, 0, 1)
        else: D23 = A3 * A3 - A2 * A2 * s ** 2; d23 = (D23, 0, 0)
        F = a3 * s * y * D12 * U12 ** 3 - t3 * a2 * y * D13 * u13 ** 3 + s * D23 * u23 ** 3
        ve = (y, 3, 1 if zero else 0); q0 = dict(s=(s, 0, 0), v=ve, u12=(U12, -1, 0), u13=(u13, 0, 0), u23=(u23, 0, 0), D12=(D12, 0, 0), D13=(D13, 0, 0), D23=d23, N3h=(-(A2 * (v ** 3 - s ** 3)), 0, 0))
        comps = dict(s=s, U12=U12, u13=u13, u23=u23); vex = v
    elif fam in ('Up', 'Um'):
        vU = vUp if fam == 'Up' else vUm; v = vU + t2 * y
        s = step('cbrt', -((nu * v ** 3 + ka * A3) * iA2), 's'); U12 = step('rsqrt', eh * (A2 * s ** 2 - v ** 2), 'U12'); U13 = step('rsqrt', (1 - A3) * y * (2 * vU + t2 * y), 'U13'); u23 = step('rsqrt', T23(s), 'u23')
        D12 = A2 * A2 * s ** 2 - v ** 2; D13 = A3 * A3 - v ** 2; D23 = A3 * A3 - A2 * A2 * s ** 2; d23 = (D23, 0, 0)
        if zero: iq = step('inv', s * s + s + 1, 'iq'); d23 = (K1of(s, v ** 3 - 1, iq), 0, 1)
        F = a3 * s * v * D12 * U12 ** 3 - a2 * v * D13 * U13 ** 3 + t3 * s * D23 * u23 ** 3
        q0 = dict(s=(s, 0, 0), v=(v, 0, 0), u12=(U12, -1, 0), u13=(U13, -1, 0), u23=(u23, 0, 0), D12=(D12, 0, 0), D13=(D13, 0, 0), D23=d23, N3h=(-(A2 * (v ** 3 - s ** 3)), 0, 0))
        comps = dict(s=s, U12=U12, U13=U13, u23=u23); vex = v
    else:
        lam = 1 if fam == 'L1' else -1; mode = name[2:].rstrip('an') or 'gen'; m = {'gen': 6, 'd': 8, 'om': 10, 'op': 12}[mode]; f = 1 if zero else 0
        z = nu * y if zero else y; tm = tp(m); tm2 = tp(m - 2); x = tm * z; r = lam * A2 + x; wh = y * (2 * lam * A2 + x)         # r^2 - A2^2 = t^m nu^f wh
        ir = step('inv', nu * r ** 3 + A2, 'ir'); s = step('cbrt', -(ka * A3 * ir), 's'); v = r * s
        U12 = step('rsqrt', eh * s ** 2 * (A2 * eh - tm2 * (z * (2 * lam * A2 + x))), 'U12'); u13 = step('rsqrt', T13(v), 'u13'); u23 = step('rsqrt', T23(s), 'u23')
        if mode in ('om', 'op'):      # s -> 1 AND t -> 0: D23 = t^4 nu Kh
            iq = step('inv', A3 * A3 - A3 * A2 * s + A2 * A2 * s ** 2, 'iq')
            Kh = (A3 - A2 * s) * ir * iq * (A3 ** 3 * tp(m - 4) * z * (3 * A2 * A2 + 3 * A2 * x + x * x) + A2 * Psh); D13h = Kh - tp(m - 4) * wh * s ** 2; d23 = (Kh, 4, 1); d13 = (D13h, 4, 1)
        elif zero:
            iq = step('inv', s * s + s + 1, 'iq'); Kh = K1of(s, v ** 3 - 1, iq); D13h = Kh - tm * wh * s ** 2; d23 = (Kh, 0, 1); d13 = (D13h, 0, 1)
        else: Kh = A3 * A3 - A2 * A2 * s ** 2; D13h = A3 * A3 - v ** 2; d23 = (Kh, 0, 0); d13 = (D13h, 0, 0)
        Ph = -(a3 * s ** 3 * v ** 3 * wh * U12 ** 3)
        if mode in ('d', 'op'):
            iw = step('inv', T13(v) * T23(s) * (u13 + lam * u23), 'iw'); Nh = eh * A3 * (1 - A2 * s ** 2) - (1 - A3) * s ** 2 * tm2 * (z * (2 * lam * A2 + x)); dh = Nh * iw; qs = u13 ** 2 + lam * u13 * u23 + u23 ** 2
            e = 2 if mode == 'd' else 6
            H = Kh * ma2 * (1 + a2 + a2 ** 2) - lam * a2 * tm2 * z * Kh + (a2 ** 3 + lam * a2 * x) * tp(m - e) * wh * s ** 2
            F = Ph - a2 * v ** 3 * D13h * dh * qs + v ** 2 * s * H * u23 ** 3
        else: F = Ph - a2 * v ** 3 * D13h * u13 ** 3 + s * v ** 2 * Kh * u23 ** 3
        n3 = (-(A2 * (v ** 3 - s ** 3)), 0, 0)
        if lam == 1: n3 = (-(A2 * s ** 3 * (tm2 * (z * (3 * A2 * A2 + 3 * A2 * x + x * x)) - eh * (A2 * A2 + A2 + 1))), 2, 0)
        q0 = dict(s=(s, 0, 0), v=(v, 0, 0), u12=(U12, -2, 0), u13=(u13, 0, 0), u23=(u23, 0, 0), D12=(-(s ** 2 * wh), m, f), D13=d13, D23=d23, N3h=n3)
        comps = dict(s=s, U12=U12, u13=u13, u23=u23); vex = v
    rot = []
    for k in (1, 2):
        sk = OMS[k] * s; rot += [('rsqrt', eh * (A2 * sk ** 2 - vex ** 2)), ('rsqrt', T23(sk))]
    return dict(name=name, steps=st, F=F, rot=rot, q0=q0, comps=comps, refs=refs, vex=vex, zero=zero)


CLASSES = ['V0a', 'V0n', 'Upa', 'Uma', 'Upn', 'Umn', 'L1a', 'L1da', 'L1omn', 'L1opn', 'L2a', 'L2da', 'L2n', 'L2dn']
PROGS = {c: prog(c) for c in CLASSES}


def centre(tc, gc): r = centre_roots.solutions(tc, gc, 200); mp.mp.dps = 60; return centre_roots.as_numbers(r)


def classify(b, x):
    s, v = x['s'], x['v']; A2 = b['A2']; sM = mp.sqrt(b['A3'] / A2)
    d = {'S': abs(s), 'V0': abs(v), 'M': min(abs(s - sM), abs(s + sM)), 'Up': abs(v - b['vUp']), 'Um': abs(v - b['vUm']), 'L1': abs(v - A2 * s), 'L2': abs(v + A2 * s)}; k = min(d, key=lambda k: d[k])
    if k in ('S', 'M'): return k
    near1 = abs(s - 1) < .5; rho = mp.re(x['u13'] / x['u23'])
    if k in ('V0', 'Up', 'Um'): return k + ('n' if near1 else 'a')
    if k == 'L1': return ('L1op' if rho > 0 else 'L1om') + 'n' if near1 else ('L1d' if rho > 0 else 'L1') + 'a'
    return ('L2d' if rho < 0 else 'L2') + ('n' if near1 else 'a')


def start(c, b, x):
    t, nu, A2 = b['t'], b['nu'], b['A2']; s, v = x['s'], x['v']; pr = PROGS[c]; f = nu if pr['zero'] else 1
    if c[:2] == 'V0': y = v / t ** 3 / f; e12, e13 = t, 1
    elif c[0] == 'U': y = (v - b['vUp' if c[1] == 'p' else 'vUm']) / t ** 2; e12, e13 = t, t
    else: lam = 1 if c[1] == '1' else -1; m = {'': 6, 'd': 8, 'om': 10, 'op': 12}[c[2:].rstrip('an') if c[2:] not in ('a', 'n') else '']; y = (v / s - lam * A2) / t ** m / f; e12, e13 = t ** 2, 1
    ref = {'s': s, 'U12': e12 * x['u12'], 'u13': x['u13'], 'U13': e13 * x['u13'], 'u23': x['u23']}; return y, [ref.get(n, mp.mpc(0)) for n in pr['refs']]
