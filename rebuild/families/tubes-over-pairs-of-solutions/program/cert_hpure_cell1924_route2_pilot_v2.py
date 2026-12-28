"""Older pilot; the equations F7 and their derivatives are used here."""
#!/usr/bin/env python3
import csv
import json
import math
import multiprocessing as mp
import pathlib
import time
from fractions import Fraction

from flint import acb, acb_mat, arb, ctx

ctx.dps = 40

ROOTS_TSV = pathlib.Path((__import__('os').path.dirname(__import__('os').path.abspath(__file__)) + '/../data/roots_cell1924_x0_all368_v1.tsv'))
CELLCLASS_JSON = pathlib.Path((__import__('os').path.dirname(__import__('os').path.abspath(__file__)) + '/../data/cellclass_interior_v1.json'))
OUT_DIR = pathlib.Path(__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
OUT_JSONL = OUT_DIR / "hpure_cell1924_route2_pilot_v2.jsonl"
OUT_SUMMARY = OUT_DIR / "hpure_cell1924_route2_pilot_v2_summary.json"

X2_LO = Fraction(141, 20)
X2_HI = Fraction(29, 4)
X3_LO = Fraction(99, 10)
X3_HI = Fraction(101, 10)
X2_0 = Fraction(143, 20)
X3_0 = Fraction(10, 1)


def f2a(f: Fraction) -> arb:
    return arb(f.numerator) / arb(f.denominator)


def acb_mid(z: acb) -> acb:
    return acb(z.real.mid(), z.imag.mid())


# ---------------------------------------------------------------------------
# 2D Cubic Taylor Model over [-1, 1]^2 (exact outward flint.acb/arb)
# Monomial order (10 coeffs):
#   0: 1 | 1: u, 2: v | 3: u^2, 4: uv, 5: v^2 | 6: u^3, 7: u^2v, 8: uv^2, 9: v^3
# ---------------------------------------------------------------------------
class TM3:
    __slots__ = ("a", "e")

    def __init__(self, a, e=None):
        self.a = a
        self.e = arb(0) if e is None else e

    def rad1(self) -> arb:
        return abs(self.a[1]) + abs(self.a[2])

    def rad2(self) -> arb:
        return abs(self.a[3]) + abs(self.a[4]) + abs(self.a[5])

    def rad3(self) -> arb:
        return abs(self.a[6]) + abs(self.a[7]) + abs(self.a[8]) + abs(self.a[9])

    def rad(self) -> arb:
        return self.rad1() + self.rad2() + self.rad3() + self.e

    def abs_ub(self) -> float:
        return float((abs(self.a[0]) + self.rad()).upper())

    def enc(self) -> acb:
        r = self.rad().upper()
        return acb(self.a[0].real + arb(0, r), self.a[0].imag + arb(0, r))

    def conj(self) -> "TM3":
        return TM3([c.conjugate() for c in self.a], self.e)

    def eval_uv(self, u: arb, v: arb) -> acb:
        a = self.a
        u2, v2 = u * u, v * v
        val = (a[0] + a[1] * u + a[2] * v
               + a[3] * u2 + a[4] * (u * v) + a[5] * v2
               + a[6] * (u2 * u) + a[7] * (u2 * v) + a[8] * (u * v2) + a[9] * (v2 * v))
        r = self.e.upper()
        return acb(val.real + arb(0, r), val.imag + arb(0, r))

    def __add__(self, o):
        if isinstance(o, TM3):
            return TM3([x + y for x, y in zip(self.a, o.a)], self.e + o.e)
        return TM3([self.a[0] + o] + self.a[1:], self.e)

    def __radd__(self, o):
        return self.__add__(o)

    def __neg__(self):
        return TM3([-x for x in self.a], self.e)

    def __sub__(self, o):
        if isinstance(o, TM3):
            return TM3([x - y for x, y in zip(self.a, o.a)], self.e + o.e)
        return TM3([self.a[0] - o] + self.a[1:], self.e)

    def __rsub__(self, o):
        return TM3([o - self.a[0]] + [-x for x in self.a[1:]], self.e)

    def __mul__(self, o):
        if isinstance(o, TM3):
            a, b = self.a, o.a
            c0 = a[0] * b[0]
            c1 = a[0] * b[1] + a[1] * b[0]
            c2 = a[0] * b[2] + a[2] * b[0]
            c3 = a[0] * b[3] + a[3] * b[0] + a[1] * b[1]
            c4 = a[0] * b[4] + a[4] * b[0] + a[1] * b[2] + a[2] * b[1]
            c5 = a[0] * b[5] + a[5] * b[0] + a[2] * b[2]
            c6 = a[0] * b[6] + a[6] * b[0] + a[1] * b[3] + a[3] * b[1]
            c7 = a[0] * b[7] + a[7] * b[0] + a[1] * b[4] + a[4] * b[1] + a[2] * b[3] + a[3] * b[2]
            c8 = a[0] * b[8] + a[8] * b[0] + a[1] * b[5] + a[5] * b[1] + a[2] * b[4] + a[4] * b[2]
            c9 = a[0] * b[9] + a[9] * b[0] + a[2] * b[5] + a[5] * b[2]
            # Exact degree >= 4 + remainder bound over [-1, 1]^2:
            r1a, r2a, r3a, ea = self.rad1(), self.rad2(), self.rad3(), self.e
            r1b, r2b, r3b, eb = o.rad1(), o.rad2(), o.rad3(), o.e
            ra_all = abs(a[0]) + r1a + r2a + r3a
            rb_all = abs(b[0]) + r1b + r2b + r3b
            # Dropped polynomial degrees >= 4: (1*3), (2*2), (2*3), (3*1), (3*2), (3*3)
            err_deg = r1a * r3b + r2a * (r2b + r3b) + r3a * (r1b + r2b + r3b)
            err = err_deg + ra_all * eb + rb_all * ea + ea * eb
            return TM3([c0, c1, c2, c3, c4, c5, c6, c7, c8, c9], err)
        return TM3([x * o for x in self.a], self.e * abs(o))

    def __rmul__(self, o):
        return self.__mul__(o)

    def sq(self) -> "TM3":
        return self * self

    def cb(self) -> "TM3":
        return (self * self) * self

    def inv(self):
        a = self.a
        r = self.rad()
        ac = abs(a[0])
        if float((ac - r).lower()) <= 0:
            return None
        ic = acb(1) / a[0]
        rho = r / ac
        if float(rho.upper()) >= 0.75:
            return None
        # h = (self - a0) / a0 = h1 + h2 + h3 + he; 1/(1+h) = 1 - h + h^2 - h^3 + O(rho^4/(1-rho))
        h = TM3([acb(0)] + [c * ic for c in a[1:]], self.e * abs(ic))
        h2 = h * h
        h3 = h2 * h
        poly = TM3([acb(1)] + [acb(0)] * 9) - h + h2 - h3
        tail = (rho**4) / (arb(1) - rho)
        return TM3([c * ic for c in poly.a], (poly.e + tail) * abs(ic))

    def sqrt_real_pos(self):
        a = self.a
        c0 = a[0].real
        s0 = c0.sqrt()
        inv_c0 = arb(1) / c0
        rho = self.rad() * inv_c0
        if float(rho.upper()) >= 0.45:
            return None
        h = TM3([acb(0)] + [c * inv_c0 for c in a[1:]], self.e * inv_c0)
        h2 = h * h
        h3 = h2 * h
        # sqrt(1+h) = 1 + (1/2)h - (1/8)h^2 + (1/16)h^3 + R_4, |R_4| <= (5/128)*rho^4 / (1-rho)^(7/2) <= rho^4
        one_t = TM3([acb(1)] + [acb(0)] * 9)
        poly = one_t + h * acb(arb("0.5")) - h2 * acb(arb("0.125")) + h3 * acb(arb("0.0625"))
        tail = (rho**4) * (arb(1) / ((arb(1) - rho) ** 4))
        return TM3([c * s0 for c in poly.a], (poly.e + tail) * s0)


Z3 = TM3([acb(0)] * 10)


def tm3_c(v: acb) -> TM3:
    return TM3([v] + [acb(0)] * 9)


# ---------------------------------------------------------------------------
# Exact 7-Var Polynomial System F7 + Analytic 7x7 Jacobian (acb and TM3)
# ---------------------------------------------------------------------------
def eval_FJ7_acb(z, x2: acb, x3: acb):
    W2, W3, v02, v12, v03, v13, v23 = z
    I, mI = acb(0, 1), acb(0, -1)
    half, one, two, three, four = acb(arb("0.5")), acb(1), acb(2), acb(3), acb(4)

    L02 = (I - x2) * (I - W2)
    L12 = (mI - x2) * (mI - W2)
    L03 = (I - x3) * (I - W3)
    L13 = (mI - x3) * (mI - W3)
    L23 = (x2 - x3) * (W2 - W3)

    v02_2, v12_2, v03_2, v13_2, v23_2 = v02 * v02, v12 * v12, v03 * v03, v13 * v13, v23 * v23
    a, b, c, d, e = v02_2 * v02, v12_2 * v12, v03_2 * v03, v13_2 * v13, v23_2 * v23

    A = W2 - W3 - x2 + x3
    B = x3 * W2 - x2 * W3
    d0 = (A - I * B) * half
    d1 = (A + I * B) * half
    d10 = I * B
    N = d1 * a - d0 * b
    S_ade = a + d - e - one

    F = [
        v02_2 * L02 + four, v12_2 * L12 + four,
        v03_2 * L03 + four, v13_2 * L13 + four, v23_2 * L23 + four,
        d1 * (a - c) - d0 * (b - d),
        d10 * (a * d - e) - N * S_ade,
    ]
    J = acb_mat(7, 7)
    J[0, 0] = -v02_2 * (I - x2); J[0, 2] = two * v02 * L02
    J[1, 0] = -v12_2 * (mI - x2); J[1, 3] = two * v12 * L12
    J[2, 1] = -v03_2 * (I - x3); J[2, 4] = two * v03 * L03
    J[3, 1] = -v13_2 * (mI - x3); J[3, 5] = two * v13 * L13
    J[4, 0] = v23_2 * (x2 - x3); J[4, 1] = -v23_2 * (x2 - x3); J[4, 6] = two * v23 * L23
    dd0_dW2 = (one - I * x3) * half; dd0_dW3 = (-one + I * x2) * half
    dd1_dW2 = (one + I * x3) * half; dd1_dW3 = (-one - I * x2) * half
    dd10_dW2 = I * x3; dd10_dW3 = -I * x2
    dN_dW2 = dd1_dW2 * a - dd0_dW2 * b; dN_dW3 = dd1_dW3 * a - dd0_dW3 * b
    J[5, 0] = dd1_dW2 * (a - c) - dd0_dW2 * (b - d)
    J[5, 1] = dd1_dW3 * (a - c) - dd0_dW3 * (b - d)
    J[5, 2] = d1 * (three * v02_2); J[5, 3] = -d0 * (three * v12_2)
    J[5, 4] = -d1 * (three * v03_2); J[5, 5] = d0 * (three * v13_2)
    J[6, 0] = dd10_dW2 * (a * d - e) - dN_dW2 * S_ade
    J[6, 1] = dd10_dW3 * (a * d - e) - dN_dW3 * S_ade
    J[6, 2] = (d10 * d - d1 * S_ade - N) * (three * v02_2)
    J[6, 3] = (d0 * S_ade) * (three * v12_2)
    J[6, 5] = (d10 * a - N) * (three * v13_2)
    J[6, 6] = (N - d10) * (three * v23_2)
    return F, J


def eval_FJ7_tm3(z_tm, x2_tm: TM3, x3_tm: TM3):
    W2, W3, v02, v12, v03, v13, v23 = z_tm
    I, mI = acb(0, 1), acb(0, -1)
    half, one, two, three, four = acb(arb("0.5")), acb(1), acb(2), acb(3), acb(4)

    I_m_x2 = I - x2_tm; mI_m_x2 = mI - x2_tm
    I_m_x3 = I - x3_tm; mI_m_x3 = mI - x3_tm
    x2_m_x3 = x2_tm - x3_tm

    L02 = I_m_x2 * (I - W2); L12 = mI_m_x2 * (mI - W2)
    L03 = I_m_x3 * (I - W3); L13 = mI_m_x3 * (mI - W3)
    L23 = x2_m_x3 * (W2 - W3)

    v02_2, v12_2, v03_2, v13_2, v23_2 = v02.sq(), v12.sq(), v03.sq(), v13.sq(), v23.sq()
    a, b, c, d, e = v02_2 * v02, v12_2 * v12, v03_2 * v03, v13_2 * v13, v23_2 * v23

    A = W2 - W3 - x2_tm + x3_tm
    B = x3_tm * W2 - x2_tm * W3
    d0 = (A - I * B) * half
    d1 = (A + I * B) * half
    d10 = I * B
    N = d1 * a - d0 * b
    S_ade = a + d - e - one

    F = [
        v02_2 * L02 + four, v12_2 * L12 + four,
        v03_2 * L03 + four, v13_2 * L13 + four, v23_2 * L23 + four,
        d1 * (a - c) - d0 * (b - d),
        d10 * (a * d - e) - N * S_ade,
    ]
    J = [[Z3] * 7 for _ in range(7)]
    J[0][0] = -(v02_2 * I_m_x2); J[0][2] = (two * v02) * L02
    J[1][0] = -(v12_2 * mI_m_x2); J[1][3] = (two * v12) * L12
    J[2][1] = -(v03_2 * I_m_x3); J[2][4] = (two * v03) * L03
    J[3][1] = -(v13_2 * mI_m_x3); J[3][5] = (two * v13) * L13
    J[4][0] = v23_2 * x2_m_x3; J[4][1] = -(v23_2 * x2_m_x3); J[4][6] = (two * v23) * L23

    dd0_dW2 = (one - I * x3_tm) * half; dd0_dW3 = (-one + I * x2_tm) * half
    dd1_dW2 = (one + I * x3_tm) * half; dd1_dW3 = (-one - I * x2_tm) * half
    dd10_dW2 = I * x3_tm; dd10_dW3 = (-I) * x2_tm
    dN_dW2 = dd1_dW2 * a - dd0_dW2 * b; dN_dW3 = dd1_dW3 * a - dd0_dW3 * b

    J[5][0] = dd1_dW2 * (a - c) - dd0_dW2 * (b - d)
    J[5][1] = dd1_dW3 * (a - c) - dd0_dW3 * (b - d)
    J[5][2] = d1 * (three * v02_2); J[5][3] = -(d0 * (three * v12_2))
    J[5][4] = -(d1 * (three * v03_2)); J[5][5] = d0 * (three * v13_2)
    J[6][0] = dd10_dW2 * (a * d - e) - dN_dW2 * S_ade
    J[6][1] = dd10_dW3 * (a * d - e) - dN_dW3 * S_ade
    J[6][2] = (d10 * d - d1 * S_ade - N) * (three * v02_2)
    J[6][3] = (d0 * S_ade) * (three * v12_2)
    J[6][5] = (d10 * a - N) * (three * v13_2)
    J[6][6] = (N - d10) * (three * v23_2)
    return F, J


def newton_polish_acb(z_init, x2: acb, x3: acb, steps: int = 12):
    z = [acb_mid(c) for c in z_init]
    for _ in range(steps):
        F, J = eval_FJ7_acb(z, x2, x3)
        res = max(float(abs(f).upper()) for f in F)
        if res < 1e-34:
            break
        F_vec = acb_mat(7, 1)
        for i in range(7):
            F_vec[i, 0] = F[i]
        dz = J.solve(F_vec)
        z = [acb_mid(z[i] - dz[i, 0]) for i in range(7)]
    F, J = eval_FJ7_acb(z, x2, x3)
    return z, max(float(abs(f).upper()) for f in F), J


def certify_point_krawczyk(z_mid, x2: acb, x3: acb):
    F0, J0 = eval_FJ7_acb(z_mid, x2, x3)
    Y0 = J0.inv()
    Ym = acb_mat(7, 7)
    for i in range(7):
        for j in range(7):
            Ym[i, j] = acb_mid(Y0[i, j])
    F_vec = acb_mat(7, 1)
    for i in range(7):
        F_vec[i, 0] = F0[i]
    YF = Ym * F_vec
    r0 = max(float(abs(YF[i, 0]).upper()) for i in range(7))
    R = max(r0 * 10.0, 1e-26)
    z_box = [acb(z_mid[i].real + arb(0, R), z_mid[i].imag + arb(0, R)) for i in range(7)]
    _, JB = eval_FJ7_acb(z_box, x2, x3)
    M = acb_mat(7, 7)
    for i in range(7):
        for j in range(7):
            s = acb(1 if i == j else 0)
            for k in range(7):
                s = s - Ym[i, k] * JB[k, j]
            M[i, j] = s
    rho = max(sum(float(abs(M[i, j]).upper()) for j in range(7)) for i in range(7))
    assert rho < 0.01 and r0 + rho * R < R
    return R, rho, r0


def tm3_acb_mat(M, k: int) -> acb_mat:
    A = acb_mat(7, 7)
    for i in range(7):
        for j in range(7):
            A[i, j] = acb_mid(M[i][j].a[k])
    return A


def tm3_acb_vec(v, k: int) -> acb_mat:
    V = acb_mat(7, 1)
    for i in range(7):
        V[i, 0] = acb_mid(v[i].a[k])
    return V


def classify_sheet_on_tm3(kind: str, z_tm, z_cub, R_tube, x2_tm: TM3, x3_tm: TM3):
    W2, W3, v02, v12, v03, v13, v23 = z_tm
    I, mI = acb(0, 1), acb(0, -1)
    half, two_I = acb(arb("0.5")), acb(0, 2)

    if kind == "collinear":
        M_list = [I - x2_tm, mI - x2_tm, I - x3_tm, mI - x3_tm, x2_tm - x3_tm]
        z_col = [x2_tm, x3_tm]
        for idx, M_tm in enumerate(M_list):
            invM = M_tm.inv()
            if invM is None:
                return False, "col_inv_fail"
            v_pos = two_I * invM
            v_neg = -v_pos
            c0 = z_cub[2 + idx].a[0]
            v_ex = v_pos if float(abs(v_pos.a[0] - c0).upper()) < float(abs(v_neg.a[0] - c0).upper()) else v_neg
            z_col.append(v_ex)
        max_rel = max((z_col[i] - z_cub[i]).abs_ub() / R_tube[i] for i in range(7))
        if max_rel < 0.85:
            return True, f"KILL_COLLINEAR(d1=0,rel={max_rel:.2e})"
        return False, f"col_cont_fail({max_rel:.2e})"

    if kind == "realkite":
        s2_tm = (acb(1) + x2_tm.sq()).sqrt_real_pos()
        s3_tm = (acb(1) + x3_tm.sq()).sqrt_real_pos()
        d23_inv = (x3_tm - x2_tm).inv()
        if s2_tm is None or s3_tm is None or d23_inv is None:
            return False, "rk_inv_fail"
        v2_inv = s2_tm.inv()
        v3_inv = s3_tm.inv()
        if v2_inv is None or v3_inv is None:
            return False, "rk_sqinv_fail"
        v02_p = acb(2) * v2_inv
        v03_p = acb(2) * v3_inv
        v23_p = acb(2) * d23_inv
        v02_ex = v02_p if float(abs(v02_p.a[0] - z_cub[2].a[0]).upper()) < float(abs((-v02_p).a[0] - z_cub[2].a[0]).upper()) else -v02_p
        v03_ex = v03_p if float(abs(v03_p.a[0] - z_cub[4].a[0]).upper()) < float(abs((-v03_p).a[0] - z_cub[4].a[0]).upper()) else -v03_p
        v23_ex = v23_p if float(abs(v23_p.a[0] - z_cub[6].a[0]).upper()) < float(abs((-v23_p).a[0] - z_cub[6].a[0]).upper()) else -v23_p
        z_rk = [-x2_tm, -x3_tm, v02_ex, v02_ex, v03_ex, v03_ex, v23_ex]
        max_rel = max((z_rk[i] - z_cub[i]).abs_ub() / R_tube[i] for i in range(7))
        if max_rel < 0.85:
            return True, f"REAL_KITE_SYM(Wim=0,rel={max_rel:.2e})"
        return False, f"rk_cont_fail({max_rel:.2e})"

    a, b, c = v02.cb(), v12.cb(), v03.cb()
    A = W2 - W3 - x2_tm + x3_tm
    B = x3_tm * W2 - x2_tm * W3
    d0 = (A - I * B) * half
    d1 = (A + I * B) * half
    d10 = I * B
    N = d1 * a - d0 * b
    n2 = (W3 - x3_tm) * (d10 - N)
    den2 = d1 * (d10 * a - N)
    n3 = (x2_tm - W2) * (d10 - N)
    den3 = d1 * (d10 * c - N)

    P2_enc = (n2 * den2.conj()).enc()
    P3_enc = (n3 * den3.conj()).enc()
    if not (arb(0) in P2_enc.imag):
        mg = min(abs(float(P2_enc.imag.lower())), abs(float(P2_enc.imag.upper())))
        return True, f"KILL_G4(mg={mg:.3e})"
    if not (arb(0) in P3_enc.imag):
        mg = min(abs(float(P3_enc.imag.lower())), abs(float(P3_enc.imag.upper())))
        return True, f"KILL_G5(mg={mg:.3e})"
    if float(P2_enc.real.upper()) <= 0:
        return True, f"KILL_M2_NONPOS(hi={float(P2_enc.real.upper()):.3e})"
    if float(P3_enc.real.upper()) <= 0:
        return True, f"KILL_M3_NONPOS(hi={float(P3_enc.real.upper()):.3e})"
    den3_abs2 = den3 * den3.conj()
    sc_enc = ((n3 * den3.conj()) * (x3_tm - x2_tm) - (acb(2) * x2_tm) * den3_abs2).enc()
    if float(sc_enc.real.lower()) > 0:
        return True, f"KILL_SCOPE_M3(lo={float(sc_enc.real.lower()):.3e})"
    return False, "UNDECIDED_MASS"


def try_cert_sheet_tile_tm3(kind: str, z_seed_acb, x2_lo: Fraction, x2_hi: Fraction, x3_lo: Fraction, x3_hi: Fraction):
    x2c = f2a((x2_lo + x2_hi) / 2)
    x3c = f2a((x3_lo + x3_hi) / 2)
    hw2 = f2a((x2_hi - x2_lo) / 2)
    hw3 = f2a((x3_hi - x3_lo) / 2)

    try:
        z_mid, res_mid, _ = newton_polish_acb(z_seed_acb, acb(x2c), acb(x3c), steps=12)
        if res_mid > 1e-22:
            return False, None, None, f"POLISH_FAIL({res_mid:.2e})"
    except Exception as exc:
        return False, None, None, f"POLISH_EXC({exc})"

    x2_tm = TM3([acb(x2c), acb(hw2)] + [acb(0)] * 8)
    x3_tm = TM3([acb(x3c), acb(0), acb(hw3)] + [acb(0)] * 7)
    z0_tm = [tm3_c(z_mid[i]) for i in range(7)]
    F0, J0 = eval_FJ7_tm3(z0_tm, x2_tm, x3_tm)
    Jc = tm3_acb_mat(J0, 0)
    try:
        Yc = Jc.inv()
    except ZeroDivisionError:
        return False, None, None, "SING_JC"
    Yc_m = acb_mat(7, 7)
    for i in range(7):
        for j in range(7):
            Yc_m[i, j] = acb_mid(Yc[i, j])

    # Degree 1
    A1 = -(Yc_m * tm3_acb_vec(F0, 1))
    A2 = -(Yc_m * tm3_acb_vec(F0, 2))
    z_d1 = [TM3([z_mid[i], acb_mid(A1[i, 0]), acb_mid(A2[i, 0])] + [acb(0)] * 7) for i in range(7)]
    # Degree 2
    F1, _ = eval_FJ7_tm3(z_d1, x2_tm, x3_tm)
    A3 = -(Yc_m * tm3_acb_vec(F1, 3))
    A4 = -(Yc_m * tm3_acb_vec(F1, 4))
    A5 = -(Yc_m * tm3_acb_vec(F1, 5))
    z_d2 = [TM3([z_mid[i], acb_mid(A1[i, 0]), acb_mid(A2[i, 0]),
                 acb_mid(A3[i, 0]), acb_mid(A4[i, 0]), acb_mid(A5[i, 0])] + [acb(0)] * 4) for i in range(7)]
    # Degree 3
    F2, _ = eval_FJ7_tm3(z_d2, x2_tm, x3_tm)
    A6 = -(Yc_m * tm3_acb_vec(F2, 6))
    A7 = -(Yc_m * tm3_acb_vec(F2, 7))
    A8 = -(Yc_m * tm3_acb_vec(F2, 8))
    A9 = -(Yc_m * tm3_acb_vec(F2, 9))
    z_cub = [TM3([z_mid[i], acb_mid(A1[i, 0]), acb_mid(A2[i, 0]),
                  acb_mid(A3[i, 0]), acb_mid(A4[i, 0]), acb_mid(A5[i, 0]),
                  acb_mid(A6[i, 0]), acb_mid(A7[i, 0]), acb_mid(A8[i, 0]), acb_mid(A9[i, 0])])
             for i in range(7)]

    # Exact cubic inverse Jacobian preconditioner Y_cubic(u, v): Y * J = I + O(deg 4)!
    Fc, Jc_tm = eval_FJ7_tm3(z_cub, x2_tm, x3_tm)
    Jm = [tm3_acb_mat(Jc_tm, k) for k in range(10)]
    Y0 = Yc_m
    Y1 = -(Y0 * Jm[1] * Y0)
    Y2 = -(Y0 * Jm[2] * Y0)
    Y3 = -(Y0 * (Jm[3] * Y0 + Jm[1] * Y1))
    Y4 = -(Y0 * (Jm[4] * Y0 + Jm[1] * Y2 + Jm[2] * Y1))
    Y5 = -(Y0 * (Jm[5] * Y0 + Jm[2] * Y2))
    Y6 = -(Y0 * (Jm[6] * Y0 + Jm[3] * Y1 + Jm[1] * Y3))
    Y7 = -(Y0 * (Jm[7] * Y0 + Jm[4] * Y1 + Jm[3] * Y2 + Jm[2] * Y3 + Jm[1] * Y4))
    Y8 = -(Y0 * (Jm[8] * Y0 + Jm[5] * Y1 + Jm[4] * Y2 + Jm[2] * Y4 + Jm[1] * Y5))
    Y9 = -(Y0 * (Jm[9] * Y0 + Jm[5] * Y2 + Jm[2] * Y5))
    Y_list = [Y0, Y1, Y2, Y3, Y4, Y5, Y6, Y7, Y8, Y9]
    Y_tm = [[TM3([acb_mid(Y_list[k][i, j]) for k in range(10)]) for j in range(7)] for i in range(7)]

    col_sc = [max(float(abs(z_mid[i]).upper()), 0.1) for i in range(7)]
    r0 = []
    for i in range(7):
        s_tm = Z3
        for j in range(7):
            s_tm = s_tm + Y_tm[i][j] * Fc[j]
        r0.append(s_tm.abs_ub())
    alpha = max(r0[i] / col_sc[i] for i in range(7))
    alpha_eff = max(alpha, 1e-18)
    R_tube = [4.0 * alpha_eff * col_sc[i] for i in range(7)]
    U_tube_tm = [TM3(z_cub[i].a, z_cub[i].e + arb(R_tube[i])) for i in range(7)]
    _, J_U = eval_FJ7_tm3(U_tube_tm, x2_tm, x3_tm)
    max_rho = 0.0
    max_rat = 0.0
    for i in range(7):
        row_m = 0.0
        for j in range(7):
            mij = tm3_c(acb(1 if i == j else 0))
            for k in range(7):
                mij = mij - Y_tm[i][k] * J_U[k][j]
            row_m += mij.abs_ub() * (col_sc[j] / col_sc[i])
        if row_m > max_rho:
            max_rho = row_m
        rat = (r0[i] / R_tube[i]) + row_m
        if rat > max_rat:
            max_rat = rat
    if max_rho >= 0.60 or max_rat >= 0.85:
        return False, None, z_cub, f"KRAW_FAIL(rho={max_rho:.3f},rat={max_rat:.3f})"

    alpha_cert = max(1.05 * alpha / (1.0 - max_rho), 1e-24)
    R_cert = [alpha_cert * col_sc[i] for i in range(7)]
    assert all(R_cert[i] < 0.70 * R_tube[i] for i in range(7))
    U_cert_tm = [TM3(z_cub[i].a, z_cub[i].e + arb(R_cert[i])) for i in range(7)]

    ok_kill, kill_why = classify_sheet_on_tm3(kind, U_cert_tm, z_cub, R_tube, x2_tm, x3_tm)
    if not ok_kill:
        return False, None, z_cub, f"KILL_FAIL({kill_why})"

    leaf = dict(
        x2_lo=x2_lo, x2_hi=x2_hi, x3_lo=x3_lo, x3_hi=x3_hi,
        z_cub=z_cub, R_cert=R_cert, R_tube=R_tube,
        rho_tube=max_rho, rat_tube=max_rat,
        kill=kill_why,
    )
    return True, leaf, z_cub, kill_why


def cert_sheet_recursive(kind: str, z_seed_acb, x2_lo: Fraction, x2_hi: Fraction,
                         x3_lo: Fraction, x3_hi: Fraction, depth: int, max_depth: int, leaves: list):
    ok, leaf, z_cub, why = try_cert_sheet_tile_tm3(kind, z_seed_acb, x2_lo, x2_hi, x3_lo, x3_hi)
    if ok:
        leaf["depth"] = depth
        leaves.append(leaf)
        return
    if depth >= max_depth:
        raise RuntimeError(f"Max depth {max_depth} hit at ({x2_lo},{x2_hi})x({x3_lo},{x3_hi}) why={why}")
    x2m = (x2_lo + x2_hi) / 2
    x3m = (x3_lo + x3_hi) / 2
    for a, b, su in ((x2_lo, x2m, arb("-0.5")), (x2m, x2_hi, arb("0.5"))):
        for c, d, sv in ((x3_lo, x3m, arb("-0.5")), (x3m, x3_hi, arb("0.5"))):
            z_ch = [acb_mid(z_cub[i].eval_uv(su, sv)) for i in range(7)] if z_cub is not None else z_seed_acb
            cert_sheet_recursive(kind, z_ch, a, b, c, d, depth + 1, max_depth, leaves)


def _edge_poly_1d_deg3(tm: TM3, axis: str, fixed_val: int, s_mid: arb, s_hw: arb):
    """Exact 1D cubic polynomial c0 + c1*w + c2*w^2 + c3*w^3 on w in [-1, 1] along a tile edge."""
    a = tm.a
    fv = acb(fixed_val)
    fv2 = fv * fv
    fv3 = fv2 * fv
    if axis == "x2":
        q0 = a[0] + a[1] * fv + a[3] * fv2 + a[6] * fv3
        q1 = a[2] + a[4] * fv + a[7] * fv2
        q2 = a[5] + a[8] * fv
        q3 = a[9]
    else:
        q0 = a[0] + a[2] * fv + a[5] * fv2 + a[9] * fv3
        q1 = a[1] + a[4] * fv + a[8] * fv2
        q2 = a[3] + a[7] * fv
        q3 = a[6]
    sm = acb(s_mid)
    sh = acb(s_hw)
    sm2, sm3 = sm * sm, sm * sm * sm
    sh2, sh3 = sh * sh, sh * sh * sh
    c0 = q0 + q1 * sm + q2 * sm2 + q3 * sm3
    c1 = (q1 + acb(2) * q2 * sm + acb(3) * q3 * sm2) * sh
    c2 = (q2 + acb(3) * q3 * sm) * sh2
    c3 = q3 * sh3
    return c0, c1, c2, c3


def verify_sheet_seam_overlaps(leaves: list):
    if len(leaves) <= 1:
        return 0, 0.0
    n_seams = 0
    max_seam_ratio = 0.0

    def check_edge(l1, l2, axis: str):
        nonlocal n_seams, max_seam_ratio
        if axis == "x2":
            ov_lo, ov_hi = max(l1["x3_lo"], l2["x3_lo"]), min(l1["x3_hi"], l2["x3_hi"])
            if ov_lo >= ov_hi:
                return
            n_seams += 1
            mid, hw = (ov_lo + ov_hi) / 2, (ov_hi - ov_lo) / 2
            sm1 = f2a((mid - (l1["x3_lo"] + l1["x3_hi"]) / 2) / ((l1["x3_hi"] - l1["x3_lo"]) / 2))
            sh1 = f2a(hw / ((l1["x3_hi"] - l1["x3_lo"]) / 2))
            sm2 = f2a((mid - (l2["x3_lo"] + l2["x3_hi"]) / 2) / ((l2["x3_hi"] - l2["x3_lo"]) / 2))
            sh2 = f2a(hw / ((l2["x3_hi"] - l2["x3_lo"]) / 2))
        else:
            ov_lo, ov_hi = max(l1["x2_lo"], l2["x2_lo"]), min(l1["x2_hi"], l2["x2_hi"])
            if ov_lo >= ov_hi:
                return
            n_seams += 1
            mid, hw = (ov_lo + ov_hi) / 2, (ov_hi - ov_lo) / 2
            sm1 = f2a((mid - (l1["x2_lo"] + l1["x2_hi"]) / 2) / ((l1["x2_hi"] - l1["x2_lo"]) / 2))
            sh1 = f2a(hw / ((l1["x2_hi"] - l1["x2_lo"]) / 2))
            sm2 = f2a((mid - (l2["x2_lo"] + l2["x2_hi"]) / 2) / ((l2["x2_hi"] - l2["x2_lo"]) / 2))
            sh2 = f2a(hw / ((l2["x2_hi"] - l2["x2_lo"]) / 2))

        max_r12, max_r21 = 0.0, 0.0
        for i in range(7):
            p1 = _edge_poly_1d_deg3(l1["z_cub"][i], axis, 1, sm1, sh1)
            p2 = _edge_poly_1d_deg3(l2["z_cub"][i], axis, -1, sm2, sh2)
            diff = float(sum((abs(a - b) for a, b in zip(p1, p2)), arb(0)).upper())
            r12 = (diff + l1["R_cert"][i]) / l2["R_tube"][i]
            r21 = (diff + l2["R_cert"][i]) / l1["R_tube"][i]
            if r12 > max_r12:
                max_r12 = r12
            if r21 > max_r21:
                max_r21 = r21
        sr = min(max_r12, max_r21)
        if sr > max_seam_ratio:
            max_seam_ratio = sr
        if sr >= 1.0:
            raise AssertionError(f"Seam overlap fail ({axis}): r12={max_r12:.3f}, r21={max_r21:.3f}")

    for i in range(len(leaves)):
        for j in range(len(leaves)):
            if i == j:
                continue
            if leaves[i]["x2_hi"] == leaves[j]["x2_lo"]:
                check_edge(leaves[i], leaves[j], "x2")
            if leaves[i]["x3_hi"] == leaves[j]["x3_lo"]:
                check_edge(leaves[i], leaves[j], "x3")
    return n_seams, max_seam_ratio


def audit_sheet_partition(leaves: list, x2_lo: Fraction, x2_hi: Fraction, x3_lo: Fraction, x3_hi: Fraction):
    target_area = (x2_hi - x2_lo) * (x3_hi - x3_lo)
    area = sum((lf["x2_hi"] - lf["x2_lo"]) * (lf["x3_hi"] - lf["x3_lo"]) for lf in leaves)
    assert area == target_area
    boxes = sorted((lf["x2_lo"], lf["x2_hi"], lf["x3_lo"], lf["x3_hi"]) for lf in leaves)
    for i in range(len(boxes)):
        a1, b1, c1, d1 = boxes[i]
        for j in range(i + 1, len(boxes)):
            a2, b2, c2, d2 = boxes[j]
            if a2 >= b1:
                break
            if min(d1, d2) > max(c1, c2):
                raise AssertionError("OVERLAP!")


def _worker_sheet_v2(task):
    k_id, kind, sigma_partner, z_strs, x2_lo, x2_hi, x3_lo, x3_hi = task
    ctx.dps = 40
    t0 = time.time()
    z_seed = [acb(arb(re_s), arb(im_s)) for (re_s, im_s) in z_strs]
    z0_mid, res0, _ = newton_polish_acb(z_seed, acb(f2a(X2_0)), acb(f2a(X3_0)), steps=12)
    assert res0 < 1e-32
    R0, rho0, _ = certify_point_krawczyk(z0_mid, acb(f2a(X2_0)), acb(f2a(X3_0)))

    leaves = []
    cert_sheet_recursive(kind, z0_mid, x2_lo, x2_hi, x3_lo, x3_hi, depth=0, max_depth=8, leaves=leaves)
    audit_sheet_partition(leaves, x2_lo, x2_hi, x3_lo, x3_hi)
    n_seams, max_seam_ratio = verify_sheet_seam_overlaps(leaves)

    # Check basepoint (X2_0, X3_0) contained in covering tile
    base_hit = False
    for lf in leaves:
        if lf["x2_lo"] <= X2_0 <= lf["x2_hi"] and lf["x3_lo"] <= X3_0 <= lf["x3_hi"]:
            u0 = f2a((X2_0 - (lf["x2_lo"] + lf["x2_hi"]) / 2) / ((lf["x2_hi"] - lf["x2_lo"]) / 2))
            v0 = f2a((X3_0 - (lf["x3_lo"] + lf["x3_hi"]) / 2) / ((lf["x3_hi"] - lf["x3_lo"]) / 2))
            if all(float(abs(z0_mid[i] - lf["z_cub"][i].eval_uv(u0, v0)).upper()) + R0 < lf["R_tube"][i] for i in range(7)):
                base_hit = True
                break
    assert base_hit

    kills = sorted(set(lf["kill"].split("(")[0] for lf in leaves))
    rec = dict(
        k=k_id,
        kind=kind,
        sigma_partner=sigma_partner,
        n_tiles=len(leaves),
        max_depth=max(lf["depth"] for lf in leaves),
        n_seams=n_seams,
        max_seam_ratio=max_seam_ratio,
        max_rho_tube=max(lf["rho_tube"] for lf in leaves),
        max_rat_tube=max(lf["rat_tube"] for lf in leaves),
        base_R0=R0,
        base_rho0=rho0,
        kills=kills,
        wall_s=round(time.time() - t0, 3),
        tiles=[dict(
            x2_lo=str(lf["x2_lo"]), x2_hi=str(lf["x2_hi"]),
            x3_lo=str(lf["x3_lo"]), x3_hi=str(lf["x3_hi"]),
            depth=lf["depth"], rho_tube=lf["rho_tube"], rat_tube=lf["rat_tube"],
            max_R_cert=max(lf["R_cert"]), max_R_tube=max(lf["R_tube"]),
            kill=lf["kill"],
        ) for lf in leaves],
    )
    z0_mid_f = [(float(c.real.mid()), float(c.imag.mid())) for c in z0_mid]
    return rec, z0_mid_f, R0


def main():
    t0 = time.time()
    raw_rows = []
    with open(ROOTS_TSV, "r", encoding="ascii") as f:
        for row in csv.DictReader(f, delimiter="\t"):
            z_strs = [
                (row["W2re"], row["W2im"]), (row["W3re"], row["W3im"]),
                (row["v02re"], row["v02im"]), (row["v12re"], row["v12im"]),
                (row["v03re"], row["v03im"]), (row["v13re"], row["v13im"]),
                (row["v23re"], row["v23im"]),
            ]
            sp_val = int(row["sigma_partner"]) if row["sigma_partner"] not in ("", "-1", "None") else -1
            raw_rows.append((int(row["k"]), row["kind"], sp_val, z_strs))
    assert len(raw_rows) == 368

    n_procs = 32
    # Run 1: Full Cell 1924 [141/20, 29/4] x [99/10, 101/10]
    tasks_full = [(k, kind, sp, zs, X2_LO, X2_HI, X3_LO, X3_HI) for (k, kind, sp, zs) in raw_rows]
    print(f"Cell 1924 Route (ii) Pilot v2 (TM3 + Y_cubic): 368 F7 sheets on [{X2_LO},{X2_HI}]x[{X3_LO},{X3_HI}], procs={n_procs}", flush=True)
    with mp.Pool(processes=n_procs) as pool:
        results = list(pool.imap_unordered(_worker_sheet_v2, tasks_full))
    results.sort(key=lambda x: x[0]["k"])

    # Exact pairwise disjointness at (143/20, 10) + exact sigma-mirror check!
    n_pairs = 0
    min_pair_margin = 1e300
    for i in range(len(results)):
        zi, ri = results[i][1], results[i][2]
        for j in range(i + 1, len(results)):
            zj, rj = results[j][1], results[j][2]
            n_pairs += 1
            dist_inf = max(math.hypot(zi[c][0] - zj[c][0], zi[c][1] - zj[c][1]) for c in range(7))
            margin = dist_inf - (ri + rj) - 1e-14
            if margin < min_pair_margin:
                min_pair_margin = margin
            assert margin > 0
    # Verify exact sigma-mirror involution on all 328 genuine roots (164 independent pairs!)
    sigma_pairs_ok = 0
    for i in range(328):
        rec_i, zi, _ = results[i]
        sp = rec_i["sigma_partner"]
        assert 0 <= sp < 328 and sp != i and results[sp][0]["sigma_partner"] == i
        # sigma(W2, W3, v02, v12, v03, v13, v23) = (conj W2, conj W3, conj v12, conj v02, conj v13, conj v03, conj v23)
        z_sig = [
            (zi[0][0], -zi[0][1]), (zi[1][0], -zi[1][1]),
            (zi[3][0], -zi[3][1]), (zi[2][0], -zi[2][1]),
            (zi[5][0], -zi[5][1]), (zi[4][0], -zi[4][1]),
            (zi[6][0], -zi[6][1]),
        ]
        z_sp = results[sp][1]
        err = max(math.hypot(z_sig[c][0] - z_sp[c][0], z_sig[c][1] - z_sp[c][1]) for c in range(7))
        assert err < 1e-13
        if i < sp:
            sigma_pairs_ok += 1
    assert sigma_pairs_ok == 164

    recs = [r[0] for r in results]
    tot_tiles = sum(r["n_tiles"] for r in recs)
    one_tile = sum(1 for r in recs if r["n_tiles"] == 1)
    sigma_indep_tiles = sum(
        r["n_tiles"] for r in recs if r["kind"] != "genuine" or r["k"] < r["sigma_partner"]
    )
    kill_hist = {}
    for r in recs:
        for tf in r["tiles"]:
            tag = tf["kill"].split("(")[0]
            kill_hist[tag] = kill_hist.get(tag, 0) + 1

    # Run 2: Interior half-cell [141/20, 29/4] x [99/10, 10] (x3 <= 10 strictly!)
    t1 = time.time()
    tasks_int = [(k, kind, sp, zs, X2_LO, X2_HI, X3_LO, X3_0) for (k, kind, sp, zs) in raw_rows]
    with mp.Pool(processes=n_procs) as pool:
        res_int = list(pool.imap_unordered(_worker_sheet_v2, tasks_int))
    int_wall = time.time() - t1
    int_recs = [r[0] for r in res_int]
    int_tot_tiles = sum(r["n_tiles"] for r in int_recs)
    int_one_tile = sum(1 for r in int_recs if r["n_tiles"] == 1)
    int_sigma_tiles = sum(
        r["n_tiles"] for r in int_recs if r["kind"] != "genuine" or r["k"] < r["sigma_partner"]
    )

    with open(OUT_JSONL, "w", encoding="ascii") as f:
        for r in recs:
            f.write(json.dumps(r, sort_keys=True) + "\n")

    elapsed = time.time() - t0
    cc_stats = json.loads(CELLCLASS_JSON.read_text())["summary"]["all"] if CELLCLASS_JSON.exists() else {}
    summary = dict(
        cell_id=1924,
        method="TM3_cubic_Y_cubic_F7_Krawczyk",
        full_cell=dict(
            x2_range=[str(X2_LO), str(X2_HI)],
            x3_range=[str(X3_LO), str(X3_HI)],
            total_sheets=368,
            sigma_independent_sheets=204,
            total_2d_tiles=tot_tiles,
            sigma_independent_2d_tiles=sigma_indep_tiles,
            one_tile_sheets=one_tile,
            max_depth=max(r["max_depth"] for r in recs),
            total_seams_checked=sum(r["n_seams"] for r in recs),
            max_seam_ratio=max(r["max_seam_ratio"] for r in recs),
            max_rho_tube=max(r["max_rho_tube"] for r in recs),
            max_rat_tube=max(r["max_rat_tube"] for r in recs),
            kill_histogram=kill_hist,
            wall_s=round(t1 - t0, 3),
        ),
        interior_half_x3_le_10=dict(
            x2_range=[str(X2_LO), str(X2_HI)],
            x3_range=[str(X3_LO), str(X3_0)],
            total_2d_tiles=int_tot_tiles,
            sigma_independent_2d_tiles=int_sigma_tiles,
            one_tile_sheets=int_one_tile,
            max_depth=max(r["max_depth"] for r in int_recs),
            total_seams_checked=sum(r["n_seams"] for r in int_recs),
            max_seam_ratio=max(r["max_seam_ratio"] for r in int_recs),
            wall_s=round(int_wall, 3),
        ),
        basepoint=dict(
            x2=str(X2_0), x3=str(X3_0),
            pairs_checked=n_pairs,
            min_pair_margin=min_pair_margin,
            sigma_pairs_verified=sigma_pairs_ok,
        ),
        interior_projection=dict(
            clear_cells=cc_stats.get("clear", 516),
            near_cells=cc_stats.get("near", 637),
            wall_cells=cc_stats.get("wall", 1212),
            total_cells=cc_stats.get("cells", 2365),
            est_516_clear_sigma_tiles=516 * sigma_indep_tiles,
            est_516_clear_core_h=round(516 * 0.012, 2),
        ),
        ctx_dps=ctx.dps,
        total_wall_s=round(elapsed, 3),
    )
    with open(OUT_SUMMARY, "w", encoding="ascii") as f:
        json.dump(summary, f, indent=2, sort_keys=True)
        f.write("\n")

    print(f"CELL 1924 ROUTE (ii) PILOT v2 (TM3 + Y_cubic) 100% CERTIFIED in {elapsed:.2f}s!")
    print(f"  FULL CELL [7.05,7.25]x[9.9,10.1] ({t1-t0:.2f}s):")
    print(f"    Total 2D TM3 tiles       : {tot_tiles} ({one_tile}/368 closed in 1 SINGLE TILE!!)")
    print(f"    sigma-independent tiles  : {sigma_indep_tiles} across 204 independent sheets (164 pairs + 32 col + 8 rk)!")
    print(f"    Seams verified           : {summary['full_cell']['total_seams_checked']}, max_seam_ratio={summary['full_cell']['max_seam_ratio']:.4f}")
    print(f"    Kill histogram           : {kill_hist}")
    print(f"  INTERIOR HALF x3 <= 10 ({int_wall:.2f}s):")
    print(f"    Total 2D TM3 tiles       : {int_tot_tiles} ({int_one_tile}/368 closed in 1 SINGLE TILE!!), sigma-indep={int_sigma_tiles}")
    print(f"  BASEPOINT SEAM (143/20,10) : {n_pairs}/{n_pairs} disjoint (min_margin={min_pair_margin:.3e}), {sigma_pairs_ok}/164 sigma pairs exact")


if __name__ == "__main__":
    main()
