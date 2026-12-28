#!/usr/bin/env python3
"""ts_tails_lib_v1.py:
hv_tail3 / hv_fm3 (real atom |N|^6 - Re(Anum conj N3) > 0) and hv_tail4 / hv_fm4 (Qi = Anum (1/N)^3, Re(Qi - 1) < 0)."""
import sys
import ts_pilot_v1 as TP  # noqa: E402
HM = TP.HM
V, M, S_ = HM.V, HM.M, HM.S
TAIL2 = TP.hv_tail2
ONE = ['cstq', TP.SC, 0]


def hv_tail3(sg, s, ep, L=HM.LAY, n0=HM.NT):
    st = TAIL2(sg, s, ep, L, n0)[:29]
    n = lambda j: V(n0 + j)  # noqa: E731
    st.append(('ce', M(n(28), ['conj', n(27)]), 'P'))
    st.append(('ce', M(n(25), ['conj', n(25)]), 'M2'))
    st.append(('ce', M(M(n(30), n(30)), n(30)), 'M6'))
    st.append(('ce', S_(n(31), n(29)), 'Wt'))
    return st


def hv_fm3(n0=HM.NT):
    e, p, w = n0 + 19, n0 + 29, n0 + 32
    return [[4 * e], [4 * e + 1], [4 * e + 2], [4 * e + 3], [4 * p + 2], [4 * p + 3], [4 * w]]


def hv_tail4(sg, s, ep, L=HM.LAY, n0=HM.NT):
    st = TAIL2(sg, s, ep, L, n0)[:27]
    n = lambda j: V(n0 + j)  # noqa: E731
    nu = V(L['nu'])
    st.append(('rcp', n0 + 25, 'iN'))
    st.append(('ce', M(M(n(27), n(27)), n(27)), 'iN3'))
    st.append(('ce', M(M(M(M(M(n(15), n(15)), nu), n(16)), n(26)), M(M(n(22), n(22)), n(22))), 'Anum'))
    st.append(('ce', M(n(29), n(28)), 'Qi'))
    st.append(('ce', S_(n(30), ONE), 'Qi1'))
    return st


def hv_fm4(n0=HM.NT):
    e, q, q1 = n0 + 19, n0 + 30, n0 + 31
    return [[4 * e], [4 * e + 1], [4 * e + 2], [4 * e + 3], [4 * q + 2], [4 * q + 3], [4 * q1 + 1]]
