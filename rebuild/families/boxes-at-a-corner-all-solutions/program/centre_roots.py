"""centre_roots.py: the 120 solutions at one point of the end chart: s is a root of a polynomial of degree 120 (values on the unit circle, coefficients by a Fourier sum, roots by python-flint), v and the u's follow from it."""
import mpmath as mp
import flint


def base(u, v):
    R2 = u * u + v * v
    N1 = R2 * R2 - u
    N2 = R2 * (1 - u * R2)
    Qf = 1 - 2 * u * R2 + R2 ** 3
    N3 = mp.cbrt(u * v * v * Qf * Qf)          # PM: N3^3 = u v^2 Qf^2
    S = N1 + N2 + N3
    a2 = mp.mpc(u, v)
    A2 = a2 * a2
    A3 = -(N1 + N2 * A2) / N3
    a3 = -(N3 * a2) / (N1 * a2 + N2)
    return dict(N1=N1, N2=N2, N3=N3, w1=N1 / S, w2=N2 / S, w3=N3 / S, mu2=N2 / N1, mu3=N3 / N1,
                a2=a2, a3=a3, A2=A2, A3=A3, R2=R2, Qf=Qf)


def main_homog_val(A2, A3, mu2, mu3, s, v):
    s2 = s * s; v2 = v * v
    k1s = (A2 * s2 - v2) ** 3 * (A3 ** 3 * mu3 ** 2 * (1 - A2) ** 3)
    k2s = (A3 - v2) ** 3 * (A2 ** 3 * mu2 ** 2 * (1 - A3))
    k3s = (A3 - A2 * s2) ** 3 * (A2 - A3)
    E1s = ((1 - A3) * mu2) * (A3 * A3 - A2 * A2 * s2)
    E2s = ((-(1 - A3) * mu2 * A2 * A2) * v2 + (A3 * A2 * (1 + mu2 + mu3)) * (v2 - A3 * A3)) - (A3 * (1 - A3) * A2) * (A3 + mu3 * v2)
    E3s = (mu2 * mu3 * A3 * (A2 - A3) * (A3 - 1)) * (A2 * A2 * s2 - v2)
    Tb = (k1s * k3s) * ((mu2 * A2) ** 2 * (E2s * E2s))
    Ta = (k1s * k2s) * (E1s * E1s)
    Tc = (A3 * A3) * ((k2s * k3s) * (E3s * E3s))
    return (v2 * v2) * (Tb * Tb) - (2 * (s2 * v2)) * (Tb * (Ta + v2 * Tc)) + (s2 * s2) * ((Ta - v2 * Tc) ** 2)


def coefficients(b, n=256):
    A2, A3, mu2, mu3 = b['A2'], b['A3'], b['mu2'], b['mu3']; w1 = mp.exp(2j * mp.pi / 3); pts = [mp.exp(2j * mp.pi * k / n) for k in range(n)]; vals = []
    for sk in pts:
        v0 = mp.cbrt(-(mu2 * A2 * sk ** 3 + mu3 * A3))
        vals.append(main_homog_val(A2, A3, mu2, mu3, sk, v0) * main_homog_val(A2, A3, mu2, mu3, sk, w1 * v0) * main_homog_val(A2, A3, mu2, mu3, sk, w1 * w1 * v0))
    return [mp.fsum(vals[k] * pts[-j * k % n] for k in range(n)) / n for j in range(n)]


def ew_clean(a2, a3, s, v, u12, u13, u23):
    return (a3 * s * (v ** 3 * u12 ** 3 - a3 ** 3 * u23 ** 3) * (a2 ** 4 * s ** 2 - v ** 2)
            - a2 * (v ** 3 * u13 ** 3 - s ** 3 * a2 ** 3 * u23 ** 3) * (a3 ** 4 - v ** 2))


def Ts(b, s, v):
    A2, A3 = b['A2'], b['A3']
    T12 = (1 - A2) * (A2 * s * s - v * v)
    T13 = -(1 - A3) * (A3 - v * v)
    T23 = -(A2 - A3) * (A3 - A2 * s * s)
    return T12, T13, T23


def branch(b, s):
    """v, u12, u13, u23 at the root s: of the twelve choices the one that solves the equation"""
    W = mp.exp(2j * mp.pi / 3); vb = mp.cbrt(-(b['mu2'] * b['A2'] * s ** 3 + b['mu3'] * b['A3'])); cands = []
    for m in range(3):
        v = vb * W ** m; T12, T13, T23 = Ts(b, s, v); r12, r13, r23 = 1 / mp.sqrt(T12), 1 / mp.sqrt(T13), 1 / mp.sqrt(T23)
        for e12 in (1, -1):
            for e13 in (1, -1):
                u12, u13, u23 = e12 * r12, e13 * r13, r23; ew = ew_clean(b['a2'], b['a3'], s, v, u12, u13, u23)
                t1 = abs(b['a3'] * s * (v ** 3 * u12 ** 3 - b['a3'] ** 3 * u23 ** 3) * (b['a2'] ** 4 * s ** 2 - v ** 2)); t2 = abs(b['a2'] * (v ** 3 * u13 ** 3 - s ** 3 * b['a2'] ** 3 * u23 ** 3) * (b['a3'] ** 4 - v ** 2))
                cands.append((abs(ew) / (t1 + t2 + mp.mpf(10) ** (-mp.mp.dps + 5)), v, u12, u13, u23))
    return min(cands, key=lambda q: q[0])[1:]


def solutions(t, g, digits):
    """list of dict(s, v, u12, u13, u23), s with 40 digits, the others with 25; leaves mpmath at that many digits"""
    sig, c = mp.nstr(t * t, 40), mp.nstr(g * g, 40); mp.mp.dps = digits; sig, c = mp.mpf(sig), mp.mpf(c); b = base(1 - sig * sig, mp.sqrt(c) * sig); co = coefficients(b); big = max(abs(x) for x in co)
    deg = max(j for j in range(len(co)) if abs(co[j]) > mp.mpf(10) ** (-digits // 2) * big); prec = int(digits * 3.33) + 64; flint.ctx.prec = prec
    poly = flint.acb_poly([flint.acb(flint.arb(mp.nstr(z.real, digits)), flint.arb(mp.nstr(z.imag, digits))) for z in co[:deg + 1]]); out = []
    for r in poly.roots(tol=None, maxprec=8 * prec):
        s = mp.mpc(mp.mpf(r.real.mid().str(digits, radius=False)), mp.mpf(r.imag.mid().str(digits, radius=False))); v = branch(b, s)
        out.append([(mp.nstr(z.real, n), mp.nstr(z.imag, n)) for z, n in zip((s,) + v, (40, 25, 25, 25, 25))])
    return out


def as_numbers(rows): return [dict(zip(('s', 'v', 'u12', 'u13', 'u23'), (mp.mpc(mp.mpf(a), mp.mpf(b)) for a, b in r))) for r in rows]
