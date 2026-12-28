"""nz_w0E_v1"""


import importlib.util as _u
import os
_s = _u.spec_from_file_location('nz_w0S_v1', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'nz_w0S_v1.py'))
_S = _u.module_from_spec(_s)
_s.loader.exec_module(_S)
NX = 8
SG = int(os.environ.get('NZ_SG', '1'))


def tT(x, p):
    """T = t^3 and kTn = T + (t^2 + 1)^3 (NECK1.LN2.cT, ckTn)"""
    e, s, v, r = p[0], p[1], p[2], x[7]
    v2 = v * v
    Cc = ((1 - v2) * (256 - 55 * v2)) * (1.0 / 256)
    e2, s2 = e * e, s * s
    G = (e2 * e) * (s2 * s)
    t = 1 - G * (4 * (r * Cc))
    t2 = t * t
    T = t2 * t
    u = t2 + 1
    return T, T + (u * u) * u


def nz(x, p):
    q = _S.base(x, p)
    m1, m2, m3, X, Y, X3, C23, D1, N2 = (q[k] for k in ('m1', 'm2', 'm3', 'X', 'Y', 'X3', 'C23', 'D1', 'N2'))
    T, kT = tT(x, p)
    P = m2 * m3
    M0 = -(kT * N2) if SG > 0 else kT * N2
    ma = D1 * T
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
    L2 = T * T
    L3 = L2 * T
    Xd = (((tA * K3) * D1 - (tE * D1) * L3) + O0 * ((F1 * F1) * F1)) - (M0 * ((F2 * F2) * F2)) * L2
    Yd = ((D1 * K3 + m1 * O0) * ((D1 * D1) * D1)) * L3
    return [-Xd, Yd, C23]
