import os as os_
ROOT_ = os_.path.abspath(__file__)
for _ in range(3):
    ROOT_ = os_.path.dirname(ROOT_)
import sys
import os
import json
import time
from fractions import Fraction as Fr
sys.dont_write_bytecode = True
sys.path.insert(0, ROOT_ + '/program/tree')
sys.path.insert(0, ROOT_ + '/program/roots')
import numpy as np
import npa_kt4_core_v1 as C4
import npamh_emit_v5 as E5
import npamh_emit_b2_v1 as EB2
G = C4.G
EM = E5.EM
SC = E5.SC
WALL = EB2.WALL
AB = EB2.AB
MENU8 = E5.MENU8
R64_2 = 37778931862957161709568
R64_SQ = 295147905179352825856
R128_2 = 18889465931478580854784
R128_SQ = 73786976294838206464
U_ABS2 = ['mul', ['var', 7], ['conj', ['var', 7]]]
U_ABS6 = ['mul', U_ABS2, ['mul', U_ABS2, U_ABS2]]

def upow(t, k):
    for _ in range(k):
        t = ['mul', t, ['var', 7]]
    return t

def upowC(t, k):
    for _ in range(k):
        t = ['mul', t, ['conj', ['var', 7]]]
    return t

def homSU(t, a2, a3):
    op = t[0]
    if op == 'cst':
        return ((0, 0), t)
    if op == 'var':
        k = int(t[1])
        if k == 5:
            return ((0, 0), ['add', ['cst', a2 * SC, 0], ['mul', ['var', 7], ['var', 5]]])
        if k == 6:
            return ((0, 0), ['add', ['cst', a3 * SC, 0], ['mul', ['var', 7], ['var', 6]]])
        if k == 7:
            return ((1, 0), ['cst', SC, 0])
        if k in (8, 9):
            return ((1, 0), ['var', k])
        return ((0, 0), ['var', k])
    if op == 'neg':
        dd, a = homSU(t[1], a2, a3)
        return (dd, ['neg', a])
    if op == 'conj':
        (d, dc), a = homSU(t[1], a2, a3)
        return ((dc, d), ['conj', a])
    if op == 'mul':
        (da, dca), a = homSU(t[1], a2, a3)
        (db, dcb), b = homSU(t[2], a2, a3)
        return ((da + db, dca + dcb), ['mul', a, b])
    if op in ('add', 'sub'):
        (da, dca), a = homSU(t[1], a2, a3)
        (db, dcb), b = homSU(t[2], a2, a3)
        D, Dc = (max(da, db), max(dca, dcb))
        return ((D, Dc), [op, upowC(upow(a, (D - da) // 2), (Dc - dca) // 2), upowC(upow(b, (D - db) // 2), (Dc - dcb) // 2)])
    raise ValueError(op)

def killU_sq(a2, a3, X, Y):
    Xu = homSU(X, a2, a3)[1]
    Yu = homSU(Y, a2, a3)[1]
    return ['sub', ['mul', Xu, Xu], ['mul', U_ABS6, ['mul', Yu, Yu]]]

def killU_amgm(a2, a3, r2c, r2sq, X, Y):
    Xu = homSU(X, a2, a3)[1]
    Yu = homSU(Y, a2, a3)[1]
    return ['sub', ['mul', ['cst', r2c, 0], Xu], ['mul', ['mul', U_ABS2, ['add', U_ABS2, ['cst', r2sq, 0]]], Yu]]

def b2u_spec(TR, UG, base_key):
    a2, a3 = AB[base_key]
    uk = UG['kinds'][base_key + '_U']
    rows = []
    for i, r in enumerate(TR['kinds'][base_key]['rows']):
        rows.append(uk['rows'][i] if i in (2, 3, 4) else homSU(r, a2, a3)[1])
    kT3 = TR['kinds'][base_key]['kills']['T3ab']
    kTK = TR['kinds'][base_key]['kills']['TKm']
    assert kT3[0] == 'sub' and kTK[0] == 'sub'
    kills = {'T3ab_U2': killU_sq(a2, a3, kT3[1], kT3[2]), 'TKm_U2': killU_sq(a2, a3, kTK[1], kTK[2]), 'T3am64': killU_amgm(a2, a3, R64_2, R64_SQ, kT3[1], kT3[2]), 'T3am128': killU_amgm(a2, a3, R128_2, R128_SQ, kT3[1], kT3[2]), 'TKam64': killU_amgm(a2, a3, R64_2, R64_SQ, kTK[1], kTK[2]), 'TKam128': killU_amgm(a2, a3, R128_2, R128_SQ, kTK[1], kTK[2])}
    return {'rows': rows, 'kills': kills, 'ex': homSU(TR['kinds'][base_key]['ex'], a2, a3)[1], 'ey': homSU(TR['kinds'][base_key]['ey'], a2, a3)[1], 'eL': ['cst', SC, 0]}

def box3_of(key, w0, w1, q0, q1, t0, t1):
    BA, BB = EM.boxes(w0, w1, q0, q1, t0, t1)
    return BB if key in ('PNf', 'PNf_B2QR', 'PNf_B2U') else BA

def par_of(key, w, q, t):
    return np.array([w ** 2, q ** 2, t] if key in ('PNf', 'PNf_B2QR', 'PNf_B2U') else [w ** 6, q ** 6, t])
