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
G = C4.G
EM = E5.EM
SC = E5.SC
WALL = {'PNeP': {22, 23, 28, 29, 38, 39}, 'PNf': {48, 49, 50, 51, 52, 53}}
AB = {'PNeP': (0, -1), 'PNf': (1, -1)}
MENU8 = E5.MENU8

def vpow(t, k):
    for _ in range(k):
        t = ['mul', t, ['var', 7]]
    return t

def vpowC(t, k):
    for _ in range(k):
        t = ['mul', ['conj', ['var', 7]], t]
    return t

def homS(t, a2, a3):
    op = t[0]
    if op == 'cst':
        return ((0, 0), t)
    if op == 'var':
        k = int(t[1])
        if k == 5:
            return ((0, 0), ['add', ['cst', a2 * SC, 0], ['mul', ['mul', ['var', 7], ['var', 7]], ['var', 5]]])
        if k == 6:
            return ((0, 0), ['add', ['cst', a3 * SC, 0], ['mul', ['mul', ['var', 7], ['var', 7]], ['var', 6]]])
        if k == 7:
            return ((1, 0), ['cst', SC, 0])
        if k in (8, 9):
            return ((1, 0), ['var', k])
        return ((0, 0), ['var', k])
    if op == 'neg':
        dd, a = homS(t[1], a2, a3)
        return (dd, ['neg', a])
    if op == 'conj':
        (d, dc), a = homS(t[1], a2, a3)
        return ((dc, d), ['conj', a])
    if op == 'mul':
        (da, dca), a = homS(t[1], a2, a3)
        (db, dcb), b = homS(t[2], a2, a3)
        return ((da + db, dca + dcb), ['mul', a, b])
    if op in ('add', 'sub'):
        (da, dca), a = homS(t[1], a2, a3)
        (db, dcb), b = homS(t[2], a2, a3)
        D, Dc = (max(da, db), max(dca, dcb))
        return ((D, Dc), [op, vpowC(vpow(a, D - da), Dc - dca), vpowC(vpow(b, D - db), Dc - dcb)])
    raise ValueError(op)

def homKill(t, a2, a3):
    (d, dc), h = homS(t, a2, a3)
    M = max(d, dc)
    return vpowC(vpow(h, M - d), M - dc)

def b2_spec(TR, red_pnep, red_pnf, base_key):
    a2, a3 = AB[base_key]
    rd = red_pnep if base_key == 'PNeP' else red_pnf
    rows = []
    for i, r in enumerate(TR['kinds'][base_key]['rows']):
        rows.append(rd[str(i)]['ce'] if i in (2, 3, 4) else homS(r, a2, a3)[1])
    kills = {kid: homKill(ke, a2, a3) for kid, ke in TR['kinds'][base_key]['kills'].items()}
    return {'rows': rows, 'kills': kills, 'ex': homS(TR['kinds'][base_key]['ex'], a2, a3)[1], 'ey': homS(TR['kinds'][base_key]['ey'], a2, a3)[1], 'eL': ['var', 7]}

def box3_of(key, w0, w1, q0, q1, t0, t1):
    BA, BB = EM.boxes(w0, w1, q0, q1, t0, t1)
    return BB if key in ('PNf', 'PNf_B2QR') else BA

def par_of(key, w, q, t):
    return np.array([w ** 2, q ** 2, t] if key in ('PNf', 'PNf_B2QR') else [w ** 6, q ** 6, t])
