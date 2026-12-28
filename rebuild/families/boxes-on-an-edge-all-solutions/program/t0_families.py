"""t0_families.py XC HX TAUC HTAU SIGN: Case 1 near the edge t = 0 of the chart (x, t), t = 1/y; box |x - XC| <= HX, t = SIGN tau, |tau - TAUC| <= HTAU.
The 120 solutions form five families: FT (36), FU (36), C (12), B (12), D (24); BV and BVD are other charts for B and D.  For each family: the unknown z, the steps that give s, v and the u's from it, the equation F = 0, start values."""
import sys
import end_kit as EK
mp = EK.mp; TK = EK.TK; V = EK.V
P, K, Kd, ONE = EK.P, EK.K, EK.Kd, EK.ONE
add, sub, neg, cst, fx = EK.add, EK.sub, EK.neg, EK.cst, EK.fx
W3 = EK.W3
def cb_imNeg(a): return a is not None and a[2] + a[4] < a[3]

def rat(a):
    if "/" in a:
        p, q = a.split("/"); return mp.mpf(int(p)) / int(q)
    return mp.mpf(a)
XC, HX, TAUC, HTAU = (rat(a) for a in sys.argv[1:5]); SIGT = int(sys.argv[5])

# ---------------- the numbers that belong to the point (x, tau): mu2, mu3 / t^3, the weights 1/S, mu2/S, mu3h/S, and inverses ----------------
bx, btau, bii, bom, bom2 = V(0), V(1), V(2), V(3), V(4)
bt = btau if SIGT > 0 else -btau
biden, biS, bix, bimx, biDp, biDm = (V(i) for i in range(5, 11))
bt2 = bt * bt; bt3 = bt2 * bt; bx2 = bx * bx; bx3 = bx2 * bx
bmu2 = -(bx * (1 + bt3)) * biden
bmu3h = (1 + bx3) * biden
BASE_STEPS = [('inv', 1 - bx3 * bt3), ('inv', 1 + bmu2 + bt2 * bmu3h), ('inv', bx), ('inv', bmu2 * bx2),
              ('inv', bx2 * (bx2 * bx2 - bmu2)), ('inv', bx2 * (-(bx2 * bx2) - bmu2))]
NAMES = ['x', 'tau', 't', 'A2', 'mu2', 'mu3h', 'w1', 'w2', 'w3h', 'ix', 'imx', 'iDp', 'iDm', 'ii', 'om', 'om2']
BASE_EX = [bx, btau, bt, -bx2, bmu2, bmu3h, biS, bmu2 * biS, bmu3h * biS, bix, bimx, biDp, biDm, bii, bom, bom2]

def base_pt(x, tau):
    x = mp.mpf(x); tau = mp.mpf(tau)
    env = [x, tau, mp.mpc(0, 1), W3, W3 * W3]
    for kind, R in BASE_STEPS:
        env.append(1 / EK.ev_c(R.t, env))
    return {n: EK.ev_c(e.t, env) for n, e in zip(NAMES, BASE_EX)}


# ---------------- the families (variables: 0 = z, 1..len(NAMES) = the numbers above, then the steps) ----------------
IX = {n: i + 1 for i, n in enumerate(NAMES)}
B = {n: V(i) for n, i in IX.items()}
z = V(0); NB = len(NAMES) + 1
x, tau, t, A2, mu2, mu3h, w1, w2, w3h, ix, imx, iDp, iDm, ii, om, om2 = (B[n] for n in NAMES)
t2 = t * t; t3 = t2 * t; t4 = t2 * t2; x2 = x * x; x3 = x2 * x; x4 = x2 * x2
OMS = {1: om, 2: om2}
def sgn(e, s): return e if s > 0 else -e
def T12e(s, v): return -((1 - A2) * (A2 * s * s - v * v))
def T13e(v): return (1 + t2) * (1 + t2 * v * v)
def T23e(s): return -((1 + A2 * t2) * (1 + A2 * t2 * s * s))

def dprod(terms):
    """first-order part of a product: terms = [(a, ar, da)] with a - ar = t^2 da; returns sum_i da_i prod_{j<i} a_j prod_{j>i} ar_j (exact)."""
    out = None
    for i, (a, ar, da) in enumerate(terms):
        tm = da
        for j, (b, br, db) in enumerate(terms):
            if j < i: tm = tm * b
            elif j > i: tm = tm * br
        out = tm if out is None else out + tm
    return out

def prog(fam, cons):
    """steps, equation F, and sv(0) = s, v, u12, u13h, u23h, D12, D13, D23 as (expression, power of tau); rot and sv(1), sv(2): the same with v times a cube root of 1 (not needed for the texts)."""
    S = SIGT
    if fam == 'FT':
        eps = cons[0]
        steps = [('rsqrt', 1 - t2 * z)]
        r1 = V(NB); Z = sgn((1 - t2 * z) * r1 * ix, -eps)
        steps += [('cbrt', t3 * mu3h + mu2 * x2 * Z ** 3)]
        Vv = V(NB + 1)
        steps += [('rsqrt', (1 + x2) * (x2 * Z * Z + Vv * Vv)), ('rsqrt', (1 + t2) * (1 + Vv * Vv)), ('rsqrt', -((1 - x2 * t2) * z))]
        U12, u13, Y = V(NB + 2), V(NB + 3), V(NB + 4)
        F = Z * Vv * U12 ** 3 * (x4 * Z * Z - Vv * Vv) - x * t3 * Vv * u13 ** 3 * (1 - t2 * Vv * Vv) + Z * Y ** 3 * (1 - x4 * Z * Z * t2)
        nx = NB + 5; rot = []; rv = {}
        for k in (1, 2):
            Vk = OMS[k] * Vv
            rot += [('rsqrt', (1 + x2) * (x2 * Z * Z + Vk * Vk)), ('rsqrt', (1 + t2) * (1 + Vk * Vk))]
            rv[k] = (Vk, V(nx), V(nx + 1)); nx += 2
        def sv(k):
            Vk, Uk, uk = (Vv, U12, u13) if k == 0 else rv[k]
            return dict(s=(sgn(Z, S), -1), v=(sgn(Vk, S), -1), u12=(sgn(Uk, S), 1), u13h=(uk, 0), u23h=(sgn(Y, S), -1),
                        D12=(x4 * Z * Z - Vk * Vk, -2), D13=(1 - t2 * Vk * Vk, 0), D23=(1 - x4 * Z * Z * t2, 0))
        # test of first order for solutions near a real one: real point Zr = -eps / x, Vr (real cube root), U12r, u13r, Y3r; E3dRed = t^-12 E, E = Er + t^2 dE, Er real
        Zr = sgn(ix, -eps)
        fs = [("cbrt", t3 * mu3h + mu2 * x2 * Zr ** 3)]; Vr = V(nx)
        fs += [("rsqrt", (1 + x2) * (x2 * Zr * Zr + Vr * Vr)), ("rsqrt", (1 + t2) * (1 + Vr * Vr)), ("inv", (1 - t2 * z) * r1 + 1),
               ("inv", Vv * Vv + Vv * Vr + Vr * Vr), ("inv", U12 + V(nx + 1)), ("inv", u13 + V(nx + 2)), ("inv", Z * (1 - x4 * Z * Z * t2)),
               ("inv", Zr * (1 - x4 * Zr * Zr * t2))]
        U12r, u13r, iS1, iV, iU, iu, iDen, iDenr = (V(nx + i) for i in range(1, 9))
        dZ = sgn(ix * z * iS1, eps)
        dV = mu2 * x2 * dZ * (Z * Z + Z * Zr + Zr * Zr) * iV
        dU = -((1 + x2) * (x2 * dZ * (Z + Zr) + dV * (Vv + Vr))) * U12 * U12 * U12r * U12r * iU
        du = -((1 + t2) * dV * (Vv + Vr)) * u13 * u13 * u13r * u13r * iu
        Dz, Dzr, dDz = x4 * Z * Z - Vv * Vv, x4 * Zr * Zr - Vr * Vr, x4 * (Z + Zr) * dZ - (Vv + Vr) * dV
        Dt, Dtr, dDt = 1 - t2 * Vv * Vv, 1 - t2 * Vr * Vr, -(t2 * (Vv + Vr) * dV)
        Num = -(Z * Vv * U12 ** 3 * Dz) + x * t3 * Vv * u13 ** 3 * Dt
        Numr = -(Zr * Vr * U12r ** 3 * Dzr) + x * t3 * Vr * u13r ** 3 * Dtr
        dNum = -dprod([(Z, Zr, dZ), (Vv, Vr, dV), (U12, U12r, dU), (U12, U12r, dU), (U12, U12r, dU), (Dz, Dzr, dDz)]) \
            + x * t3 * dprod([(Vv, Vr, dV), (u13, u13r, du), (u13, u13r, du), (u13, u13r, du), (Dt, Dtr, dDt)])
        Dd, Ddr, dDd = 1 - x4 * t2 * Z * Z, 1 - x4 * t2 * Zr * Zr, -(x4 * t2 * (Z + Zr) * dZ)
        dDen = dprod([(Z, Zr, dZ), (Dd, Ddr, dDd)])
        Y3e, Y3r = Num * iDen, Numr * iDenr
        dY3 = (dNum * (Zr * Ddr) - Numr * dDen) * iDen * iDenr
        Ch, Chr = w1 * Z * Z + w2 * Vv * Vv + w3h * Z * Z * Vv * Vv, w1 * Zr * Zr + w2 * Vr * Vr + w3h * Zr * Zr * Vr * Vr
        dCh = w1 * (Z + Zr) * dZ + w2 * (Vv + Vr) * dV + w3h * (dZ * Vv + Zr * dV) * (Z * Vv + Zr * Vr)
        N3h, N3hr = x2 * (Vv ** 3 - Z ** 3), x2 * (Vr ** 3 - Zr ** 3)
        dN3h = x2 * (dV * (Vv * Vv + Vv * Vr + Vr * Vr) - dZ * (Z * Z + Z * Zr + Zr * Zr))
        c1, c2 = w2 * (1 + x2) * x3, w3h * (1 + x2) * x3
        Z1h = N3h * c1 * U12 ** 3 + c2 * Vv ** 3 * U12 ** 3 + w3h * (A2 * (1 + t2) * t3 * u13 ** 3 - (1 + A2 * t2) * x3 * Y3e)
        Z1hr = N3hr * c1 * U12r ** 3 + c2 * Vr ** 3 * U12r ** 3 + w3h * (A2 * (1 + t2) * t3 * u13r ** 3 - (1 + A2 * t2) * x3 * Y3r)
        U3 = [(U12, U12r, dU)] * 3
        dZ1h = c1 * dprod([(N3h, N3hr, dN3h)] + U3) + c2 * dprod([(Vv, Vr, dV)] * 3 + U3) \
            + w3h * (A2 * (1 + t2) * t3 * dprod([(u13, u13r, du)] * 3) - (1 + A2 * t2) * x3 * dY3)
        A_, Ar_ = Ch ** 3 * Z1h ** 2, Chr ** 3 * Z1hr ** 2
        dA_ = dprod([(Ch, Chr, dCh)] * 3 + [(Z1h, Z1hr, dZ1h)] * 2)
        foFT = dict(A=A_, Ar=Ar_, dA=dA_, N3h=N3h, N3hr=N3hr, dN3h=dN3h)
        return dict(steps=steps, F=F, rot=rot, sv=sv, fsteps=fs, foFT=foFT)
    if fam == 'FU':
        sg = cons[0]
        Vv = sgn(ii, sg) + t2 * z
        steps = [('cbrt', (Vv ** 3 - t3 * mu3h) * imx)]
        Z = V(NB)
        steps += [('rsqrt', (1 + x2) * (x2 * Z * Z + Vv * Vv)), ('rsqrt', (1 + t2) * (sgn(2 * ii, sg) * z + t2 * z * z)),
                  ('rsqrt', -((1 - x2 * t2) * (1 - x2 * Z * Z)))]
        U12, U13, u23 = V(NB + 1), V(NB + 2), V(NB + 3)
        F = Z * Vv * U12 ** 3 * (x4 * Z * Z - Vv * Vv) - x * Vv * U13 ** 3 * (1 - t2 * Vv * Vv) + t3 * Z * u23 ** 3 * (1 - x4 * Z * Z * t2)
        nx = NB + 4; rot = []; rv = {}
        for k in (1, 2):
            Vk = OMS[k] * Vv
            rot += [('rsqrt', (1 + x2) * (x2 * Z * Z + Vk * Vk)), ('rsqrt', (1 + t2) * (1 + Vk * Vk))]
            rv[k] = (Vk, V(nx), V(nx + 1)); nx += 2
        def sv(k):
            if k == 0:
                return dict(s=(sgn(Z, S), -1), v=(sgn(Vv, S), -1), u12=(sgn(U12, S), 1), u13h=(sgn(U13, S), -1), u23h=(u23, 0),
                            D12=(x4 * Z * Z - Vv * Vv, -2), D13=(1 - t2 * Vv * Vv, 0), D23=(1 - x4 * Z * Z * t2, 0))
            Vk, Uk, uk = rv[k]
            return dict(s=(sgn(Z, S), -1), v=(sgn(Vk, S), -1), u12=(sgn(Uk, S), 1), u13h=(uk, 0), u23h=(u23, 0),
                        D12=(x4 * Z * Z - Vk * Vk, -2), D13=(1 - t2 * Vk * Vk, 0), D23=(1 - x4 * Z * Z * t2, 0))
        return dict(steps=steps, F=F, rot=rot, sv=sv)
    if fam in ('C', 'B', 'D'):
        if fam == 'C':
            s = t3 * z
            steps = [('cbrt', mu3h - mu2 * A2 * s ** 3)]
            v = V(NB); base = NB + 1; pre = []
        elif fam == 'B':
            v = t3 * z
            steps = [('cbrt', (v ** 3 - mu3h) * imx)]
            s = V(NB); base = NB + 1
        else:
            e = cons[0]
            steps = [('cbrt', mu3h * (iDp if e > 0 else iDm))]
            sD = V(NB); vD = sgn(x2 * sD, e); s = sD + t3 * z
            steps += [('cbrt', mu3h - mu2 * A2 * s ** 3)]
            v = V(NB + 1)
            steps += [('inv', v * v + v * vD + vD * vD)]
            iw = V(NB + 2); base = NB + 3
            G = z * x2 * (sgn(1, e) - mu2 * (s * s + s * sD + sD * sD) * iw) * (sgn(x2 * s, e) + v)
            H = z * x2 * (sgn(1, e) - mu2 * (s * s + s * sD + sD * sD) * iw)
        steps += [('rsqrt', T12e(s, v)), ('rsqrt', T13e(v)), ('rsqrt', T23e(s))]
        if fam == "D":      # data of a test of first order: u12 at the D point, 1 / (s u12 + sD u12D)
            steps += [("rsqrt", T12e(sD, vD)), ("inv", s * V(base) + sD * V(base + 3))]
        u12, u13, u23 = V(base), V(base + 1), V(base + 2)
        if fam == 'C':
            F = z * v * u12 ** 3 * (x4 * s * s - v * v) - x * v * u13 ** 3 * (1 - t4 * v * v) + t3 * z * u23 ** 3 * (1 - x4 * s * s * t4)
        elif fam == 'B':
            F = s * z * u12 ** 3 * (x4 * s * s - v * v) - x * t3 * z * u13 ** 3 * (1 - t4 * v * v) + s * u23 ** 3 * (1 - x4 * s * s * t4)
        else:
            F = s * (v ** 3 * u12 ** 3 - t3 * u23 ** 3) * G - x * (v ** 3 * u13 ** 3 - s ** 3 * x3 * u23 ** 3) * (1 - t4 * v * v)
        nx = base + (5 if fam == "D" else 3); rot = []; rv = {}
        for k in (1, 2):
            vk = OMS[k] * v
            rot += [('rsqrt', T12e(s, vk)), ('rsqrt', T13e(vk))]
            rv[k] = (vk, V(nx), V(nx + 1)); nx += 2
        def sv(k):
            vk, a, b = (v, u12, u13) if k == 0 else rv[k]
            if fam == 'C':
                d = dict(s=(sgn(z, S), 3), v=(vk, 0))
            elif fam == 'B':
                d = dict(s=(s, 0), v=(sgn(OMS[k] * z, S) if k else sgn(z, S), 3))
            else:
                d = dict(s=(s, 0), v=(vk, 0))
            d.update(u12=(a, 0), u13h=(b, 0), u23h=(u23, 0), D13=(1 - t4 * vk * vk, 0), D23=(1 - x4 * s * s * t4, 0))
            d['D12'] = (sgn(G, S), 3) if (fam == 'D' and k == 0) else (x4 * s * s - vk * vk, 0)
            return d
        fo = None
        if fam == "D":
            u12D, iab = V(base + 3), V(base + 4)
            a_ = s * u12; b_ = sD * u12D
            D3 = 3 * sD * sD * z + 3 * sD * t3 * z * z + t3 * t3 * z ** 3
            fo = dict(N3=x2 * (mu3h - mu2 * A2 * s ** 3 - s ** 3), V3=mu2 * x2 * D3, P=a_ ** 3,
                      dP=G * b_ * b_ * (1 + x2) * u12 * u12 * iab * (a_ * a_ + a_ * b_ + b_ * b_),
                      rhoD=mu3h - mu2 * A2 * sD ** 3, b3=b_ ** 3, N31=x2 * (mu2 * x2 - 1) * D3,
                      Q5=A2 * (1 + t2) * v ** 3 * u13 ** 3 - (1 + A2 * t2) * x3 * s ** 3 * u23 ** 3, cx=(1 + x2) * x3)
        return dict(steps=steps, F=F, rot=rot, sv=sv, fo=fo)
    if fam == "BVD":      # D solutions in the v-chart (v = z, s from the cubic) : D12 = t^3 G and the data of the test of first order as for D
        e = cons[0]
        v = z
        steps = [("cbrt", (v ** 3 - mu3h) * imx)]
        s = V(NB)
        steps += [("rsqrt", T12e(s, v)), ("rsqrt", T13e(v)), ("rsqrt", T23e(s))]
        u12, u13, u23 = V(NB + 1), V(NB + 2), V(NB + 3)
        steps += [("cbrt", mu3h * (iDp if e > 0 else iDm))]
        sD = V(NB + 4); vD = sgn(x2 * sD, e)
        steps += [("inv", v * v + v * vD + vD * vD), ("inv", t3)]
        iw, it3 = V(NB + 5), V(NB + 6)
        zz = (s - sD) * it3
        G = zz * x2 * (sgn(1, e) - mu2 * (s * s + s * sD + sD * sD) * iw) * (sgn(x2 * s, e) + v)
        steps += [("rsqrt", T12e(sD, vD))]
        u12D = V(NB + 7)
        steps += [("inv", s * u12 + sD * u12D)]
        iab = V(NB + 8)
        F = s * (v ** 3 * u12 ** 3 - t3 * u23 ** 3) * (x4 * s * s - v * v) - x * t3 * (v ** 3 * u13 ** 3 - s ** 3 * x3 * u23 ** 3) * (1 - t4 * v * v)
        nx = NB + 9; rot = []; rv = {}
        for k in (1, 2):
            vk = OMS[k] * v
            rot += [("rsqrt", T12e(s, vk)), ("rsqrt", T13e(vk))]
            rv[k] = (vk, V(nx), V(nx + 1)); nx += 2
        def sv(k):
            vk, a, b = (v, u12, u13) if k == 0 else rv[k]
            d = dict(s=(s, 0), v=(vk, 0), u12=(a, 0), u13h=(b, 0), u23h=(u23, 0), D13=(1 - t4 * vk * vk, 0), D23=(1 - x4 * s * s * t4, 0))
            d["D12"] = (sgn(G, SIGT), 3) if k == 0 else (x4 * s * s - vk * vk, 0)
            return d
        a_ = s * u12; b_ = sD * u12D; D3 = zz * (s * s + s * sD + sD * sD)
        fo = dict(N3=x2 * (mu3h - mu2 * A2 * s ** 3 - s ** 3), V3=mu2 * x2 * D3, P=a_ ** 3,
                  dP=G * b_ * b_ * (1 + x2) * u12 * u12 * iab * (a_ * a_ + a_ * b_ + b_ * b_),
                  rhoD=mu3h - mu2 * A2 * sD ** 3, b3=b_ ** 3, N31=x2 * (mu2 * x2 - 1) * D3,
                  Q5=A2 * (1 + t2) * v ** 3 * u13 ** 3 - (1 + A2 * t2) * x3 * s ** 3 * u23 ** 3, cx=(1 + x2) * x3)
        return dict(steps=steps, F=F, rot=rot, sv=sv, fo=fo)
    if fam == "BV":      # another chart for B and D solutions: v = z itself, s from the cubic, F = the equation E of the chart
        v = z
        steps = [("cbrt", (v ** 3 - mu3h) * imx)]
        s = V(NB)
        steps += [("rsqrt", T12e(s, v)), ("rsqrt", T13e(v)), ("rsqrt", T23e(s))]
        u12, u13, u23 = V(NB + 1), V(NB + 2), V(NB + 3)
        F = s * (v ** 3 * u12 ** 3 - t3 * u23 ** 3) * (x4 * s * s - v * v) - x * t3 * (v ** 3 * u13 ** 3 - s ** 3 * x3 * u23 ** 3) * (1 - t4 * v * v)
        nx = NB + 4; rot = []; rv = {}
        for k in (1, 2):
            vk = OMS[k] * v
            rot += [("rsqrt", T12e(s, vk)), ("rsqrt", T13e(vk))]
            rv[k] = (vk, V(nx), V(nx + 1)); nx += 2
        def sv(k):
            vk, a, b = (v, u12, u13) if k == 0 else rv[k]
            return dict(s=(s, 0), v=(vk, 0), u12=(a, 0), u13h=(b, 0), u23h=(u23, 0), D12=(x4 * s * s - vk * vk, 0), D13=(1 - t4 * vk * vk, 0), D23=(1 - x4 * s * s * t4, 0))
        return dict(steps=steps, F=F, rot=rot, sv=sv)
    raise ValueError(fam)

# ---------------- values at a point, Newton's method, start values ----------------
def env_pt(b, zval): return [zval] + [b[n] for n in NAMES]
def resid_pt(pr, b, zval, refs):
    env = env_pt(b, zval); xs = EK.run_steps_pt(pr['steps'], env, refs)
    return EK.ev_c(pr['F'].t, env), xs
def newton(pr, b, zval, refs, it=100):
    for _ in range(it):
        Fv, xs = resid_pt(pr, b, zval, refs)
        hh = mp.mpf(10) ** -25 * max(1, abs(zval))
        F1, _ = resid_pt(pr, b, zval + hh, xs); F0, _ = resid_pt(pr, b, zval - hh, xs)
        dz = Fv / ((F1 - F0) / (2 * hh)); zval -= dz; refs = xs
        if abs(dz) < mp.mpf(10) ** -45 * max(1, abs(zval)): break
    return zval, refs
def seeds(b):
    """(family, sign, label, z0, steps) for the 120 solutions at the point b: formulas of leading order, the sign of u23h normalized"""
    xv, tv, m2, m3 = b['x'], b['t'], b['mu2'], b['mu3h']; out = []
    SG = (1, -1); I = mp.mpc(0, 1)
    for eps in SG:
        Z0 = -eps / xv
        for k in range(3):
            V0 = mp.cbrt(m2 * xv * xv * Z0 ** 3) * W3 ** k
            for s12 in SG:
                U0 = s12 / mp.sqrt((1 + xv * xv) * (xv * xv * Z0 * Z0 + V0 * V0))
                for s13 in SG:
                    u13 = s13 / mp.sqrt(1 + V0 * V0)
                    R = -V0 * U0 ** 3 * (xv ** 4 * Z0 * Z0 - V0 * V0)
                    for j in range(3):
                        Y = mp.cbrt(R) * W3 ** j
                        q = -1 / ((1 - xv * xv * tv * tv) * Y * Y)
                        out.append(('FT', (eps,), (eps, k, s12, s13, j), q, [1 / mp.sqrt(1 - tv * tv * q), V0, U0, u13, Y]))
    for sg in SG:
        V0 = sg * I
        for k in range(3):
            Z0 = mp.cbrt(V0 ** 3 / (m2 * xv * xv)) * W3 ** k
            for s12 in SG:
                U0 = s12 / mp.sqrt((1 + xv * xv) * (xv * xv * Z0 * Z0 + V0 * V0))
                R = Z0 * U0 ** 3 * (xv ** 4 * Z0 * Z0 + 1) / xv
                for j in range(3):
                    U13 = mp.cbrt(R) * W3 ** j
                    d = 1 / (2 * sg * I * U13 * U13)
                    for s23 in SG:
                        out.append(('FU', (sg,), (sg, k, s12, j, s23), d, [Z0, U0, U13, s23 / mp.sqrt(-(1 - xv * xv * Z0 * Z0))]))
    T23 = lambda s: -(1 - xv * xv * tv * tv) * (1 - xv * xv * tv * tv * s * s)
    T12 = lambda s, v: (1 + xv * xv) * (xv * xv * s * s + v * v)
    T13 = lambda v: (1 + tv * tv) * (1 + tv * tv * v * v)
    for k in range(3):
        v0 = mp.cbrt(m3) * W3 ** k; c0 = 1 / mp.sqrt(T23(0))
        for s12 in SG:
            a0 = s12 / mp.sqrt(T12(0, v0))
            for s13 in SG:
                b0 = s13 / mp.sqrt(T13(v0))
                out.append(('C', (), (k, s12, s13), -xv * b0 ** 3 / (v0 * v0 * a0 ** 3), [v0, a0, b0, c0]))
    for k in range(3):
        s0 = mp.cbrt(-m3 / (m2 * xv * xv)) * W3 ** k; c0 = 1 / mp.sqrt(T23(s0))
        for s12 in SG:
            a0 = s12 / mp.sqrt(T12(s0, 0))
            for s13 in SG:
                b0 = s13 / mp.sqrt(T13(0))
                out.append(('B', (), (k, s12, s13), -c0 ** 3 / (xv ** 4 * s0 * s0 * a0 ** 3), [s0, a0, b0, c0]))
    for e in SG:
        for k in range(3):
            sD = mp.cbrt(m3 / (xv * xv * (e * xv ** 4 - m2))) * W3 ** k; vD = e * xv * xv * sD; c0 = 1 / mp.sqrt(T23(sD))
            for s12 in SG:
                a0 = s12 / mp.sqrt(T12(sD, vD))
                for s13 in SG:
                    b0 = s13 / mp.sqrt(T13(vD))
                    out.append(('D', (e,), (e, k, s12, s13), mp.mpf(0), [sD, vD, 1 / (3 * vD * vD), a0, b0, c0, a0, mp.mpf(1)]))
    return out

def fs_refs0(pr, b, zval, xs, rx, class_refs):
    """centre values of the first-order steps: cbrt = the REAL cube root, rsqrt = the sign of the class value (refs), inv = 1/x."""
    env = env_pt(b, zval) + list(xs) + list(rx); out = []
    for j, (kind, R) in enumerate(pr.get("fsteps", [])):
        a = EK.ev_c(R.t, env)
        if kind == "cbrt":
            ar = mp.re(a); y = mp.sign(ar) * abs(ar) ** (mp.mpf(1) / 3)
        elif kind == "rsqrt":
            y = 1 / mp.sqrt(a); ref = class_refs.get(j)
            if ref is not None and abs(y - ref) > abs(-y - ref): y = -y
        else:
            y = 1 / a
        env.append(y); out.append(y)
    return out
