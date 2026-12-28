"""pk2_seeds_nt_v1.py:"""
import sys
import numpy as np
import rows_ns1_ntep_v1 as RW


def seeds0(sc, vc):
    """the 14 NTep corner roots at (0, sc, vc) as full unknown vectors (U2, V3, X, Yp, P12, P13, C23, Wi, Pu, Qu)"""
    b0 = RW.base(0.0, sc, vc, 0.0, 0.0)
    S, C = b0['S'], b0['C']
    Pu, Qu = -4.0 / 3.0 * S, 4.0 / 3.0 * C
    b = RW.base(0.0, sc, vc, Pu, Qu)
    F0 = 1j * C - S
    u2 = 1j / (2 * F0)
    m3v = complex(b['m3'])
    S12 = sc ** 12
    out = []
    for c23s in (1, -1):
        c = 1 + c23s / 4.0
        co = [3, 0, 0, 0, -3 * u2 ** 8, -(S12 * u2 ** 4 / m3v), 0, c * S12 * u2 ** 8 / (3 * m3v)]
        roots = np.roots(co)
        pick = sorted(roots, key=lambda z: np.mod(np.angle(z / u2 ** 2), 2 * np.pi))
        for kk, Xv in enumerate(pick):
            C23v = c23s * Xv / 2
            P12v = Xv * (Xv ** 2 + u2 ** 4) / (2 * u2 ** 2)
            Ypv = S12 * u2 ** 2 / (3 * m3v * Xv ** 2)
            Wiv = 2 * m3v * C23v ** 3
            w = b['tau3'] * (b['m2'] + b['m3'] * 1j) - Pu * (1 - 1j)
            V3 = -(b['Tp'] + u2 * w) / (b['m3'] * b['Tp'])
            nm = 'c%s_%d' % ('+' if c23s > 0 else '-', kk)
            out.append((nm, np.array([u2, V3, Xv, Ypv, P12v, -P12v, C23v, Wiv, Pu, Qu], dtype=complex), abs(Xv / u2 ** 2)))
    return out
