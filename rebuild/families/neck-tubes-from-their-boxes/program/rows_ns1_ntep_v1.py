"""rows_ns1_ntep_v1.py: PK2 ROWS of the NT septic chart on the
e-pins (NTep).  Parameters p = (e, s, v) with s = s_NT; unknowns x = (U2, V3, X, Yp, P12, P13, C23, Wi, Pu, Qu).  Rows: the U rows Q', B'
program prog_F_ne('NTep')), and 3 Pu + 4 S(v) = 0, 3 Qu - 4 C(v) = 0: the base trace (ln_ptm_ne_v1.base_trace_e) divides by 3, PK2 rows
take dyadic constants only, so Pv = Pu and Qv = Qu are unknowns.  Plain + - * with int / dyadic constants (shr(k) = times 2^-k)."""
import sys

import os
KIT = os.path.dirname(os.path.dirname(os.path.abspath(__file__))) + '/ptmkit'
if KIT not in sys.path:
    sys.path.insert(0, KIT)
import fam_ne_v1 as FE  # noqa: E402

NX = 10


def base(e, s, v, Pu, Qu):
    v2 = v * v
    v4 = v2 * v2
    S = (v * (402 - 165 * v2 + 19 * v4)) * (1.0 / 256)
    C = ((1 - v2) * (256 - 55 * v2)) * (1.0 / 256)
    Pv, Qv = Pu, Qu
    e2 = e * e
    e3 = e2 * e
    s2 = s * s
    s4 = s2 * s2
    s8 = s4 * s4
    S12 = s8 * s4
    G = (e3 * e2) * S12
    m1 = e * G
    dl = -(G * Pv)
    sh = (1 - m1) * 0.5
    hdl = dl * 0.5
    m2 = sh + hdl
    m3 = sh - hdl
    G2 = G * G
    tau3 = 3 * (G * (Qv * Qv)) - 3 * Qv - G2 * (Qv * (Qv * Qv))
    Tt = 1 + G * tau3
    iu = 1j
    Tp = Tt + iu
    Tm = Tt - iu
    sh2 = sh * sh
    dl2 = dl * dl
    Fn_re = (2 * (sh2 * sh) + (3 * (sh * dl2)) * 0.5) * (tau3 * (Tt + 1))
    Fn_im = 2 * (Tt * (Pv * (3 * sh2 + dl2 * 0.25)))
    Fn = Fn_re + Fn_im * iu
    return dict(S=S, C=C, Pv=Pv, Qv=Qv, e3=e3, S12=S12, G=G, m2=m2, m3=m3, tau3=tau3, Tt=Tt, Tp=Tp, Tm=Tm, Fn=Fn, iu=iu)


def rows(x, p):
    e, s, v = p[0], p[1], p[2]
    U2, V3, X, Yp, P12, P13, C23, Wi, Pu, Qu = [x[j] for j in range(NX)]
    b = base(e, s, v, Pu, Qu)
    G, m2, m3, Tp, Tm, iu = b['G'], b['m2'], b['m3'], b['Tp'], b['Tm'], b['iu']
    k0 = (m2 * G) * (Tp * Tp)
    k1 = 2 * ((m2 * m2) * (Tm * Tp))
    k3 = m2 * Tm
    k4 = G * Tp
    U2s = U2 * U2
    inner = U2 * k3 + k4
    Q = U2s * b['Fn'] + U2 * k1 + k0 + (U2s * (inner * inner)) * b['e3']
    w = b['tau3'] * (m2 + m3 * iu) - b['Pv'] * (1 - iu)
    Brow = m3 * Tp * V3 + Tp + U2 * w
    Fr = FE.rows_NTep(dict(e=e, S12=b['S12'], m3=m3, P=b['Pv'], U2=U2, V3=V3, X=X, Yp=Yp, P12=P12, P13=P13, C23=C23, Wi=Wi, iu=iu))
    return [Q, Brow] + list(Fr) + [3 * Pu + 4 * b['S'], 3 * Qu - 4 * b['C']]
