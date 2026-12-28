import math
import os
import sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mmz_specw_v1 as S
from ptm_dsl_v1 import B as Builder
from ptm_pp_gen_v1 import newton
R, PA, G, A = (S.R, S.PA, S.G, S.A)

def cst(a, b=0):
    return (a, b, abs(a) + abs(b), 0)
_CELL = [None]

def masses(X0, X1, t=1.0):
    c = _CELL[0]
    return ((c[0] + t * (c[2] * X0 + c[3] * X1)) / S.Q30, (c[1] + t * (c[4] * X0 + c[5] * X1)) / S.Q30)

def sval(X0, X1, X2, t=1.0, u=1.0):
    c = _CELL[0]
    return (complex(c[6], c[7]) + t * (complex(c[8], c[9]) * X0 + complex(c[10], c[11]) * X1) + u * c[12] * X2) / S.Q30

def basev(sm, ss, T):
    assert sm == 1 and ss == 1
    m1, m2 = masses(T[0], T[1])
    return [np.asarray(v, dtype=complex) for v in S.relabel([m1, m2, 1 - m1 - m2])] + [np.asarray(sval(T[0], T[1], T[2]), dtype=complex)]

def pins_of(ly):
    """the exact pins as MmF3W.pinsG"""
    c, Q = (_CELL[0], S.Q30)
    vsh = [ly.s * ly.D ** i for i in range(3)]
    cst_ = lambda a, b=0: (a, b, abs(a) + abs(b), 0)
    mon = lambda i, a, b=0: (a * (1 << vsh[i]), b * (1 << vsh[i]), abs(a) + abs(b), 0)
    lin = lambda k, a, b: R.cm_add(R.cm_add(cst_(k * Q), mon(0, a * Q)), mon(1, b * Q))
    pm = [lin(c[0], c[2], c[3]), lin(c[1], c[4], c[5]), lin(Q - c[0] - c[1], -(c[2] + c[4]), -(c[3] + c[5]))]
    ps = R.cm_add(R.cm_add(R.cm_add(cst_(c[6] * Q, c[7] * Q), mon(0, c[8] * Q, c[9] * Q)), mon(1, c[10] * Q, c[11] * Q)), mon(2, c[12] * Q))
    return list(S.relabel(pm)) + [ps]
S.basev, S.pins_of = (basev, pins_of)

def setcell(c):
    """c = (m1c, m2c, h, sr, si, rq, g1r, g1i, g2r, g2i): the certificate tile MmSpec.W.CTz"""
    if _CELL[0] == c:
        return
    _CELL[0] = c
    S.M1Q, S.M2Q, A.h, A.sre, A.sim = (c[0], c[1], 5368709, c[6], c[7])
    A.g1r = A.g1i = A.g2r = A.g2i = 0
    A.rho2 = 0.0001
    S.setup()
    G['rq'] = c[12]
    G['pins'] = pins_of(G['ly'])
    G['sup'] = sum((abs(v) for v in c[6:13]))
    G['r3q'] = -(-G['sup'] ** 3 >> 30)
    G['mono'] = S.mono(G['ly'])
    _CELL[0] = c

def bas(m1, m2, s):
    m1, m2, s = np.broadcast_arrays(np.asarray(m1, dtype=complex), np.asarray(m2, dtype=complex), np.asarray(s, dtype=complex))
    return [np.asarray(v, dtype=complex) for v in S.relabel([m1, m2, 1 - m1 - m2])] + [s]

def go(sysm, z, f, n, depth=7):
    for k in range(n):
        z, ok = S.step(sysm, z, f, k / n, (k + 1) / n, depth)
        if not ok:
            return (z, False)
    return (z, True)
START = {}

def mytrack(sysm, z0):
    """from START = (values, (m1, m2, s)) to the torus of the present cell"""
    z, P = (START['z'], START['P'])
    T, N = (G['T'], G['N'])
    one = np.ones(1, dtype=complex)
    c1, c2, sc = (S.M1Q / S.Q30, S.M2Q / S.Q30, complex(A.sre, A.sim) / S.Q30)
    z = [np.full(1, v, dtype=complex) for v in z]
    z, ok = go(sysm, z, lambda t: bas(one * (P[0] + t * (c1 - P[0])), one * (P[1] + t * (c2 - P[1])), one * (P[2] + t * (sc - P[2]))), 4)
    if not ok:
        return (None, 'to the centre')
    START['zc'] = [complex(v[0]) for v in z]
    T2 = tuple((t[::N] for t in T))
    z = [np.repeat(v, N * N) for v in z]
    z, ok = go(sysm, z, lambda t: bas(*masses(T2[0], T2[1], t), sval(T2[0], T2[1], 0.0, t, 0.0)), 6, 6)
    if not ok:
        return (None, 'masses')
    z = [np.repeat(v, N) for v in z]
    z, ok = go(sysm, z, lambda t: bas(*masses(T[0], T[1]), sval(T[0], T[1], T[2], 1.0, t)), 8, 6)
    if not ok:
        return (None, 'disc')
    z, err = newton(sysm, z, S.basev(1, 1, T), iters=2)
    return (z, '') if np.isfinite(err) and err < 1e-09 else (None, 'polish')
S.track = mytrack
