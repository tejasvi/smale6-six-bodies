"""the equations of these classes and Newton steps with many digits"""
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


def svn(kind, s2, muv, thv, pv, z):
    import numpy as np
    f, fj, n = get(kind, s2)
    Jl = fj(muv, thv, pv, *z)
    A = np.array([[complex(Jl[n * a + k]) for k in range(n)] for a in range(n)])
    rn = np.linalg.norm(A, axis=1)
    rn[rn == 0] = 1.0
    return float(np.linalg.svd(A / rn[:, None], compute_uv=False)[-1])


def t_of(muv, pv):
    return pv * muv ** 6 if XBASE == 'W' else pv


def tilde(kind, s2, muv, thv, pv, z):
    nuv = muv ** 3
    tauv = thv * muv ** 4
    tv = t_of(muv, pv)
    if kind == 'L':
        a_, b_, P_, Q_, V_, r_, R_ = z
        if vsc_of(s2):
            V_ = V_ * tv ** 3
        x = s2 * nuv ** 2 * a_ * (1 + nuv ** 10 * V_ * P_)
        y = S3 * b_ * (1 + nuv ** 6 * V_ * Q_)
        c12 = 1 / mp.sqrt(nuv ** 6 * V_)
        return (nuv ** 2 * a_, b_, x, y, c12, r_ * c12, nuv ** 2 * R_ * c12), V_
    a_, b_, P_, Q_, V_, r_, d_, B_ = z
    if vsc_of(s2):
        V_ = V_ * tv ** 3
    x = s2 * nuv ** 2 * a_ * (1 + nuv ** 6 * V_ * P_)
    y = S3 * b_ * (1 + nuv ** 6 * V_ * Q_)
    c13 = 1 / mp.sqrt(nuv ** 6 * V_)
    return (nuv ** 2 * a_, b_, x, y, nuv ** 2 * r_ * c13, c13, d_ * c13 / tauv ** 2), V_


def raw_res(u2v, u3v, x, y, c12, c13, c23, epsv, m2v, t):
    m3v = 1 - epsv - m2v
    t3 = t ** 3
    e2, e3 = epsv ** 2, epsv ** 3
    U2, U3, X2, Y2 = u2v ** 2, u3v ** 2, x ** 2, y ** 2
    rows = []
    rows.append([(t3 + 1j), m2v * (t3 + 1j * D2) * u2v, m3v * (t3 + 1j * D3) * u3v])
    rows.append([e3 * U2 * U3, m2v * U3, m3v * U2])
    rows.append([c12 ** 2 * (e2 * U2 - 1) * (X2 - U2), -U2 * X2])
    rows.append([c13 ** 2 * (e2 * U3 - 1) * (Y2 - U3), -U3 * Y2])
    rows.append([c23 ** 2 * (U3 - U2) * (U2 * Y2 - U3 * X2), -U2 * U3 * X2 * Y2])
    rows.append([U2 * U3, m2v * X2 * x * U3, m3v * Y2 * y * U2])
    P1 = U3 * (e3 * U2 + m2v)
    rows.append([c12 ** 3 * P1 * (e2 * U2 * U2 - X2) * Y2, m3v * c13 ** 3 * U2 * X2 * (e2 * U3 * U3 - Y2),
                 e2 * m3v * c23 ** 3 * U2 * (U2 * U2 * Y2 - U3 * U3 * X2)])
    return max(float(abs(sum(r)) / sum(abs(v) for v in r)) for r in rows)


def kills(u2v, u3v, x, y, c12, c13, c23, epsv, m2v, t):
    m3v = 1 - epsv - m2v
    e2 = epsv * epsv
    z0, z1, z2, z3, z4, z5 = u2v, u3v, x, y, c12, c13
    z0s, z1s, z2s, z3s = z0 * z0, z1 * z1, z2 * z2, z3 * z3
    z4c, z5c = z4 ** 3, z5 ** 3
    Pi = z0s * z1s * z2s * z3s
    a = 1 - e2 * epsv * z2s * z2
    C3 = c23 ** 3
    q23 = z0s * z0s * z3s - z1s * z1s * z2s
    L0n = -(epsv * z4c * z1s * z3s * z0s * (e2 * z0s * z0s - z2s)) - m3v * C3 * z0s * q23
    M5n = (a * (m2v * z4c * z0s * z1s * z3s * (z0s - z2s) + epsv * z4c * z1s * z3s * z0s * (e2 * z0s * z0s - z2s)
                + m3v * z5c * z0s * z1s * z2s * (z1s - z3s))
           + m3v * C3 * z0s * (z0s * z3s * (z0s - z2s) - z1s * z2s * (z1s - z3s) - e2 * epsv * z2s * z2 * q23)
           - (epsv * (z4c * z1s * z0s * (e2 * z0s - 1) + m2v * z4c * z1s * z2s * z2 * (e2 * z0s - 1)
                      + m3v * z5c * z2s * z2 * z0s * (e2 * z1s - 1))) * z2s * z3s)
    M5d = Pi * a
    num = 1 + e2 * (m2v * z0s * z2 + m3v * z1s * z3)
    M5 = M5n / M5d
    L0 = L0n / Pi
    nL = num * mp.conj(L0)
    tiny = mp.mpf(10) ** -300
    mg = {'T3re': float(abs(mp.im(nL)) / max(abs(num * L0), tiny)), 'T2': float(abs(mp.im(M5)) / max(abs(M5), tiny)),
          'S': float(-mp.re(M5 * nL) / max(abs(M5 * num * L0), tiny)),
          'T3ab': float(1 - abs(num) / (9 * e2 * abs(L0))) if L0 != 0 else -1.0}
    kap = 1 + (t + 1 / t) ** 3
    mg['KgtMM'] = float(1 - e2 * kap * abs(L0) / abs(num))
    mg['phi'] = float(mp.arg(M5 * nL))
    mg['best'] = max(mg['T3re'], mg['T2'], mg['S'], mg['T3ab'])
    mg['bestK'] = max(mg['best'], mg['KgtMM'])
    return mg


def classes():
    for kind in KINDS:
        for s2 in SG2:
            for j in range(3):
                for c in range(2):
                    yield kind, s2, j, c


def main():
    out, ML, TL, PL = sys.argv[1:5]
    ML = sorted(mp.mpf(s) for s in ML.split(','))
    TL = [mp.mpf(s) for s in TL.split(',')]
    PL = [mp.mpf(s) for s in PL.split(',')]
    step = mp.mpf(os.environ.get('MUSTEP', '0.05'))
    t0 = time.time()
    with open(out, 'w') as fo:
        for thv in TL:
            for pv in PL:
                for root in ROOTS:
                    for kind, s2, j, c in classes():
                        z, mprev = seed(kind, s2, root, j, c, pv), mp.mpf(0)
                        for muv in ML:
                            nst = max(1, int((muv - mprev) / step) + 1)
                            zz = z
                            for k in range(1, nst + 1):
                                zz = newton(kind, s2, mprev + (muv - mprev) * k / nst, thv, pv, zz)
                                if zz is None:
                                    break
                            rec = {'lab': LAB, 'base': XBASE, 'mu': float(muv), 'th': float(thv), 'p3': float(pv), 'root': root,
                                   'kind': kind, 's2': s2, 'j': j, 'c': c, 'vsc': 'T' if vsc_of(s2) else '1'}
                            if zz is None:
                                rec['fail'] = 1
                                fo.write(json.dumps(rec) + '\n')
                                break
                            z, mprev = zz, muv
                            tv = t_of(muv, pv)
                            rec.update({'t': float(tv), 'sv': svn(kind, s2, muv, thv, pv, z),
                                        'z': [[float(x.real), float(x.imag)] for x in z]})
                            with mp.workdps(int(os.environ.get('KDPS', '240'))):
                                zh = [mp.mpc(x) for x in z]
                                muh, thh, ph = mp.mpf(muv), mp.mpf(thv), mp.mpf(pv)
                                tl, Vfull = tilde(kind, s2, muh, thh, ph, zh)
                                epsv, m2v, th_t = thh ** 3 * muh ** 12, muh ** 12, t_of(muh, ph)
                                rec['res'] = raw_res(*tl, epsv, m2v, th_t)
                                rec['absV'] = float(abs(Vfull))
                                rec['absc12'] = float(abs(tl[4]))
                                rec['absc13'] = float(abs(tl[5]))
                                rec['kill'] = kills(*tl, epsv, m2v, th_t)
                            fo.write(json.dumps(rec) + '\n')
                        fo.flush()
            print('th %s done %.1f s' % (mp.nstr(thv, 4), time.time() - t0), flush=True)
    print('ALLDONE %.1f s' % (time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
