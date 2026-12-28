"""route D: the defect divided by m1 with the tail mass MTx = m1 mu, mu = - N2 nu / (D1 LL). Outputs X = - Nd' W, Y = Wd W, C23 with W = D1^4 LL^3 C23^3: Re (X conj Y) < 0 is the exclusion. Unknowns U2 V3 xi eta a b h r (= 1/3)"""
import importlib.util as _u
import os
_s = _u.spec_from_file_location('nz_w0S_v1', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'nz_w0S_v1.py'))
_S = _u.module_from_spec(_s)
_s.loader.exec_module(_S)
NX = 8


def nz(x, p):
    q = _S.base(x, p)
    m1, m2, m3, X, Y, X3, C23, D1, N2, LL, nu = (q[k] for k in ('m1', 'm2', 'm3', 'X', 'Y', 'X3', 'C23', 'D1', 'N2', 'LL', 'nu'))
    P = m2 * m3
    M0 = -(N2 * nu)
    ma = D1 * LL
    E0 = (m3 * (X * q['b']) + m2 * (Y * q['a'])) * D1 - N2 * ((m3 * X + m2 * Y) + q['es2'])
    K3 = (C23 * C23) * C23
    O0 = ((K3 - X3 * q['b3']) * (q['pa'] - 1)) * D1 - N2 * X3
    A0 = ma * (1 - m1) + M0
    mA, mE = m1 * A0, m1 * E0
    c = C23 * D1
    F1, F2 = P * ma + mA, P * c + mE
    P3 = 3 * P
    PP = P3 * P
    tA = A0 * ((PP * ma + P3 * mA) * ma + mA * mA)
    tE = E0 * ((PP * c + P3 * mE) * c + mE * mE)
    L2 = LL * LL
    L3 = L2 * LL
    Xd = (((tA * K3) * D1 - (tE * D1) * L3) + O0 * ((F1 * F1) * F1)) - (M0 * ((F2 * F2) * F2)) * L2
    Yd = ((D1 * K3 + m1 * O0) * ((D1 * D1) * D1)) * L3
    return [-Xd, Yd, C23]
