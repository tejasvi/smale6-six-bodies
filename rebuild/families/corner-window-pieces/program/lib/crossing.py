"""the equations of the crossing families and their limits at MU = 0"""
import sys, os, json, time
import sympy as sp
import mpmath as mp

mp.mp.dps = int(os.environ.get('DPS', '60'))
I = sp.I
LAB = os.environ.get('LAB', 'MM')
XBASE = os.environ.get('XBASE', 'W')
SG2 = [int(s) for s in os.environ.get('SG2', '1,-1').split(',')]
VSCT = os.environ.get('VSCT', '0') == '1'
VSCT_S2 = [int(s) for s in os.environ.get('VSCT_S2', '-1').split(',')]
ROOTS = [int(s) for s in os.environ.get('ROOTS', '1,2').split(',')]
KINDS = os.environ.get('KINDS', 'L,C').split(',')
D2, D3 = {'MM': (-1, -1), 'PM': (1, -1), 'MP': (-1, 1)}[LAB]
S3 = D3
mu, th, p3 = sp.symbols('mu th p3', positive=True)
nu = mu ** 3
m2 = nu ** 4
eps = th ** 3 * mu ** 12
tau = th * mu ** 4
m3 = 1 - eps - m2
tt = p3 * mu ** 6 if XBASE == 'W' else p3
T = sp.expand(tt ** 3)
tTp, tTm = T + I, T - I
Z2, Z3 = T + I * D2, T + I * D3
ah, b, Pv, Qv, V, Vt = sp.symbols('ah b Pv Qv V Vt')
r13, R23, r12, rd, Bv = sp.symbols('r13 R23 r12 rd Bv')
u2, u3 = nu ** 2 * ah, b
Atil = tTp + nu ** 6 * Z2 * ah + m3 * Z3 * b
Bh = eps ** 3 * ah ** 2 * b ** 2 + b ** 2 + m3 * ah ** 2
GDIV = (XBASE == 'W') or (S3 == 1)


def exact_div(expr, den, name):
    e = sp.expand(sp.expand(expr) / den)
    for term in sp.Add.make_args(e):
        pd = term.as_powers_dict()
        assert pd.get(mu, 0) >= 0 and pd.get(V, 0) >= 0, (name, term)
    return e


def div_T(expr, name):
    pe = sp.Poly(sp.expand(expr), p3)
    q, r = sp.div(pe, sp.Poly(T, p3))
    assert r.is_zero, ('div_T', name)
    return sp.expand(q.as_expr())


def vsc_of(s2):
    return VSCT and (s2 in VSCT_S2)


def finish(rows, s2):
    if not vsc_of(s2):
        return [sp.expand(r) for r in rows]
    sub = {V: T * Vt}
    out = [sp.expand(r.subs(sub)) for r in rows]
    out[-2] = div_T(out[-2], 'EG')
    return out


def EGrow(Gbr):
    num_ = sp.expand(-S3 * Z3 * Gbr + Atil)
    return exact_div(num_, nu ** 6, 'G') if GDIV else num_


def rows_L(s2):
    xt = s2 * nu ** 2 * ah * (1 + nu ** 10 * V * Pv)
    yt = S3 * b * (1 + nu ** 6 * V * Qv)
    e2 = eps ** 2
    R12 = exact_div((e2 * u2 ** 2 - 1) * (xt ** 2 - u2 ** 2) - V * nu ** 6 * u2 ** 2 * xt ** 2, nu ** 14 * V, 'R12')
    R13 = exact_div(r13 ** 2 * (e2 * u3 ** 2 - 1) * (yt ** 2 - u3 ** 2) - V * nu ** 6 * u3 ** 2 * yt ** 2, nu ** 6 * V, 'R13')
    R23r = exact_div(R23 ** 2 * (u3 ** 2 - u2 ** 2) * (u2 ** 2 * yt ** 2 - u3 ** 2 * xt ** 2) - nu ** 2 * V * u2 ** 2 * u3 ** 2 * xt ** 2 * yt ** 2,
                     nu ** 10 * V, 'R23')
    Gbr = 1 + s2 * m2 * nu ** 2 * ah * (1 + nu ** 10 * V * Pv) ** 3 + S3 * m3 * b * (1 + nu ** 6 * V * Qv) ** 3
    EG = EGrow(Gbr)
    Kc = (u3 ** 2 * yt ** 2 * (eps ** 3 * u2 ** 2 + m2) * (e2 * u2 ** 4 - xt ** 2) + m3 * r13 ** 3 * u2 ** 2 * xt ** 2 * (e2 * u3 ** 4 - yt ** 2)
          + e2 * m3 * nu ** 6 * R23 ** 3 * u2 ** 2 * (u2 ** 4 * yt ** 2 - u3 ** 4 * xt ** 2))
    EK = exact_div(Kc, nu ** 8, 'K')
    return finish([Atil, Bh, R12, R13, R23r, EG, EK], s2)


def rows_C(s2):
    xt = s2 * nu ** 2 * ah * (1 + nu ** 6 * V * Pv)
    yt = S3 * b * (1 + nu ** 6 * V * Qv)
    beta = nu ** 14 * V * Bv
    R12 = exact_div(r12 ** 2 * nu ** 4 * (tau ** 6 * u2 ** 2 - 1) * (xt ** 2 - u2 ** 2) - V * nu ** 6 * u2 ** 2 * xt ** 2, nu ** 14 * V, 'R12')
    R13 = exact_div((tau ** 6 * u3 ** 2 - 1) * (yt ** 2 - u3 ** 2) - V * nu ** 6 * u3 ** 2 * yt ** 2, nu ** 6 * V, 'R13')
    Bd = exact_div(u2 ** 2 * yt ** 2 - u3 ** 2 * xt ** 2 - tau ** 4 * beta, nu ** 10 * V, 'Bd')
    R23B = exact_div(rd ** 2 * nu ** 8 * Bv * (u3 ** 2 - u2 ** 2) - u2 ** 2 * u3 ** 2 * xt ** 2 * yt ** 2, nu ** 8, 'R23B')
    Gbr = 1 + s2 * m2 * nu ** 2 * ah * (1 + nu ** 6 * V * Pv) ** 3 + S3 * m3 * b * (1 + nu ** 6 * V * Qv) ** 3
    EG = EGrow(Gbr)
    Kc = ((r12 * nu ** 2) ** 3 * u3 ** 2 * yt ** 2 * (tau ** 9 * u2 ** 2 + m2) * (tau ** 6 * u2 ** 4 - xt ** 2)
          + m3 * u2 ** 2 * xt ** 2 * (tau ** 6 * u3 ** 4 - yt ** 2) + m3 * rd ** 3 * u2 ** 2 * (u2 ** 4 * yt ** 2 - u3 ** 4 * xt ** 2))
    EK = exact_div(Kc, nu ** 8, 'KB')
    return finish([Atil, Bh, R12, R13, Bd, R23B, EG, EK], s2)


BUILT = {}


def unknowns(kind, s2):
    vv = Vt if vsc_of(s2) else V
    return (ah, b, Pv, Qv, vv, r13, R23) if kind == 'L' else (ah, b, Pv, Qv, vv, r12, rd, Bv)


def get(kind, s2):
    key = (kind, s2)
    if key not in BUILT:
        rows = rows_L(s2) if kind == 'L' else rows_C(s2)
        Z = unknowns(kind, s2)
        for r in rows:
            fs = r.free_symbols - {mu, th, p3} - set(Z)
            assert not fs, (kind, s2, fs)
        J = sp.Matrix(rows).jacobian(sp.Matrix(Z))
        f = sp.lambdify((mu, th, p3) + Z, rows, modules='mpmath')
        fj = sp.lambdify((mu, th, p3) + Z, list(J), modules='mpmath')
        BUILT[key] = (f, fj, len(Z))
    return BUILT[key]


def seed(kind, s2, root, j, c, p3v):
    T0 = mp.mpf(p3v) ** 3 if XBASE == 'T' else mp.mpf(0)
    tTp0, Z2_0, Z3_0 = T0 + 1j, T0 + 1j * D2, T0 + 1j * D3
    b0 = -tTp0 / Z3_0
    ah0 = (-1j if root == 1 else 1j) * b0
    om = mp.exp(2j * mp.pi / 3)
    sgn = 1 if c == 0 else -1
    if kind == 'L':
        r = om ** j
        Q = -b0 ** 2 / (2 * r ** 2)
        P = -ah0 ** 2 / 2
        Rv = r * sgn
        rest = [r, Rv]
    else:
        Q = -b0 ** 2 / 2
        P = Q
        r12v = (ah0 / b0) * sgn
        rdv = -om ** j * mp.exp(-mp.mpf(2) / 3 * mp.log(b0))
        Bvv = ah0 ** 4 * b0 ** 2 / rdv ** 2
        rest = [r12v, rdv, Bvv]
    K0 = 2 * mp.mpf(p3v) ** 3 if (XBASE == 'W' and S3 == -1) else mp.mpf(0)
    if vsc_of(s2):
        assert D2 - s2 * S3 * D3 == 0, 'VSC T needs a vanishing i-part'
        Vv = (ah0 * (1 - s2 * S3)) / (3 * Z3_0 * b0 * Q)
    else:
        Vv = (K0 + ah0 * (Z2_0 - s2 * S3 * Z3_0)) / (3 * Z3_0 * b0 * Q)
    return [ah0, b0, P, Q, Vv] + rest


def newton(kind, s2, muv, thv, pv, z, itmax=60):
    f, fj, n = get(kind, s2)
    tol = mp.mpf(10) ** (-(mp.mp.dps - 12))
    z = [mp.mpc(x) for x in z]
    for it in range(itmax):
        F = mp.matrix(f(muv, thv, pv, *z))
        if mp.norm(F) < tol:
            return z
        Jl = fj(muv, thv, pv, *z)
        J = mp.matrix(n, n)
        for a in range(n):
            for k in range(n):
                J[a, k] = Jl[n * a + k]
        try:
            dz = mp.lu_solve(J, F)
        except ZeroDivisionError:
            return None
        z = [z[k] - dz[k] for k in range(n)]
        if max(abs(x) for x in z) > mp.mpf(10) ** 15:
            return None
    F = mp.matrix(f(muv, thv, pv, *z))
    return z if mp.norm(F) < mp.mpf(10) ** (-(mp.mp.dps // 2)) else None
