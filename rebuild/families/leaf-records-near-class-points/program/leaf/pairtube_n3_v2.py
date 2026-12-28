import os
import sys
import json
import time
import argparse
import numpy as np
import mpmath as mp
S_ = os.environ['LEAF_TREE']
sys.path.insert(0, S_ + '/b1b2')
import tailclus_v5 as V5
import tailclus_v4 as TC
from tailclus_v4 import R, System, newton, PZ, dyad
import ptm_kill_v1 as KL
from ptm_dsl_v1 import B as Builder
from math import isqrt
C0P = [0, 0]

def c0p_node(Bd):
    return Bd.cst(C0P[0] * (Bd.ONE >> 20), C0P[1] * (Bd.ONE >> 20))

def root_rows(Bd):
    m1, m2, m3, Tp, Tm = TC.base_nodes(Bd)
    u2, u3 = (Bd.fv(0), Bd.fv(1))
    eqA = Bd.add(Bd.add(Bd.mul(m1, Tp), Bd.mul(Bd.mul(m2, Tp), u2)), Bd.mul(Bd.mul(m3, Tm), u3))
    U2, U3 = (Bd.mul(u2, u2), Bd.mul(u3, u3))
    eqB = Bd.add(Bd.add(Bd.mul(m1, Bd.mul(U2, U3)), Bd.mul(m2, U3)), Bd.mul(m3, U2))
    return [eqA, eqB]

def _sc(Bd, node, e):
    if e == 0:
        return node
    if e > 0:
        return Bd.smul(1 << e, node)
    return Bd.mul(Bd.cst(Bd.ONE >> -e, 0), node)

def pair_rows_fn(g, rexp=None, cexp=None):
    rexp = rexp or [0] * 10
    cexp = cexp or [0] * 10

    def fn(Bd):
        m1, m2, m3, Tp, Tm = TC.base_nodes(Bd)
        fz = [_sc(Bd, Bd.fv(j), cexp[j]) for j in range(10)]
        Rg = PZ.Ring(Bd, fz[0], fz[1])
        q = dict(m1=m1, m2=m2, m3=m3, u2=Rg.sc(Bd.pv(3)), u3=Rg.sc(Bd.pv(4)))
        X, k = ([], 2)
        for j in range(5):
            if j == g:
                X.append(Rg.add(Rg.sc(c0p_node(Bd)), Rg.gen()))
            else:
                X.append(PZ.RB(fz[k], fz[k + 1]))
                k += 2
        out = []
        for e in TC.hform_ring(Rg, q, X):
            out += [PZ.nz(Bd, e.a), PZ.nz(Bd, e.b)]
        return [_sc(Bd, o, rexp[i]) for i, o in enumerate(out)]
    return fn

def single_rows_fn(rexp=None, cexp=None):
    rexp = rexp or [0] * 5
    cexp = cexp or [0] * 5

    def fn(Bd):
        m1, m2, m3, Tp, Tm = TC.base_nodes(Bd)
        Rg = PZ.Ring(Bd, None, None)
        q = dict(m1=m1, m2=m2, m3=m3, u2=Rg.sc(Bd.pv(3)), u3=Rg.sc(Bd.pv(4)))
        X = [PZ.RB(_sc(Bd, Bd.fv(j), cexp[j])) for j in range(5)]
        return [_sc(Bd, e.a, rexp[i]) for i, e in enumerate(TC.hform_ring(Rg, q, X))]
    return fn

def jac_at(sysm, z, pv):
    J = sysm.Jnum([np.array([v]) for v in z], pv)
    n = sysm.n
    return np.array([[complex(np.ravel(J[i][j])[0]) for j in range(n)] for i in range(n)])
KSEEDS = ['U2', 'U3', 'x2', 'y2', 'A1']

def kill_prog_fn(Bd):
    m1, m2, m3, Tp, Tm = TC.base_nodes(Bd)
    mul, add, sub = (Bd.mul, Bd.add, Bd.sub)
    one = Bd.one()
    u2, u3 = (Bd.fv(0), Bd.fv(1))
    x, y, c12, c13, c23 = (Bd.fv(j) for j in range(2, 7))
    U2, U3 = (mul(u2, u2), mul(u3, u3))
    c12c, c13c, c23c = (mul(mul(c, c), c) for c in (c12, c13, c23))
    x2, y2 = (mul(x, x), mul(y, y))
    x3 = mul(x2, x)
    iU2, iU3, ix2, iy2 = (Bd.rcp(U2, 0), Bd.rcp(U3, 1), Bd.rcp(x2, 2), Bd.rcp(y2, 3))
    U2m, U3m = (sub(U2, one), sub(U3, one))
    A1 = mul(U3, sub(one, x3))
    B1n = add(add(add(mul(mul(mul(c12c, m1), mul(U2, U3)), U2m), mul(mul(mul(c12c, m2), mul(U3, x3)), U2m)), mul(mul(mul(c13c, m3), mul(U2, x3)), U3m)), mul(mul(mul(c23c, m3), U2), sub(U2, U3)))
    B1 = mul(B1n, iU2)
    Mc = add(mul(mul(mul(m2, c12c), U2m), iU2), mul(mul(mul(m3, c13c), U3m), iU3))
    M5x = sub(Bd.neg(mul(B1, Bd.rcp(A1, 4))), Mc)
    L0x = sub(sub(Mc, mul(mul(m2, c12c), sub(one, mul(U2, ix2)))), mul(mul(m3, c13c), sub(one, mul(U3, iy2))))
    num = add(add(m1, mul(mul(m2, U2), x)), mul(mul(m3, U3), y))
    kill_prog_fn.sargs = {'U2': U2, 'U3': U3, 'x2': x2, 'y2': y2, 'A1': A1}
    return [A1, M5x, L0x, num]

def scale_model(ly, m, c):
    if c == 0:
        return m
    if c > 0:
        return R.cm_smul(1 << c, m)
    v, ok = R.cm_mul(ly, m, R.cm_cst(ly, ly.ONE >> -c, 0))
    return v

def pair_kill(ly, box, pins, T3, N, d, g, c0, cexp, pres, rres, rmods):
    pm = PZ.tube_models(ly, pres)
    W = [scale_model(ly, pm[j], cexp[j]) for j in range(10)]
    Sm, Pm = (W[0], W[1])
    halfS, ok1 = R.cm_mul(ly, Sm, R.cm_cst(ly, ly.ONE // 2, 0))
    S2, ok2 = R.cm_mul(ly, Sm, Sm)
    D4, ok3 = R.cm_mul(ly, S2, R.cm_cst(ly, ly.ONE // 4, 0))
    Dn, ok4 = R.cm_norm(ly, R.cm_sub(D4, Pm))
    hiD, loD = (R.cm_hi(Dn), KL.lo_best(ly, Dn))
    info = dict(hiD=hiD / ly.ONE, loD=loD / ly.ONE)
    Rd = isqrt(hiD * ly.ONE) + 2
    mems = [R.cm_adde(halfS, Rd)]
    info['mode'] = 'disc'
    info['disc_rad'] = Rd / ly.ONE
    cv = [np.asarray(pres['cv'][j]) * 2.0 ** cexp[j] for j in range(10)]
    Xt = cv[0] / 2
    zt, k = ([], 2)
    for j in range(5):
        if j == g:
            zt.append(c0 + Xt)
        else:
            zt.append(cv[k] + cv[k + 1] * Xt)
            k += 2
    xt, yt, h12t, h13t, h23t = zt
    rawt = [xt, yt, h12t * xt, h13t * yt, h23t * xt * yt]
    u2t, u3t = (np.asarray(rres['cv'][0]), np.asarray(rres['cv'][1]))
    Bd = Builder(ly.ONE, 7)
    outs = kill_prog_fn(Bd)
    prog, pos = Bd.emit(outs)
    KO = [pos[o] for o in outs]
    pvt = box.fpins(T3[0], T3[1], T3[2])
    svals = Bd.evaluate([kill_prog_fn.sargs[kk] for kk in KSEEDS], [u2t, u3t] + rawt, pvt, list(T3))
    seeds = []
    for v in svals:
        m, okm = PZ.to_model(ly, PZ.taylor3(1 / np.broadcast_to(np.asarray(v, dtype=complex), T3[0].shape), N, d)[0])
        seeds.append(m)
    results = []
    for mem in mems:
        z, k, ok = ([], 2, True)
        for j in range(5):
            if j == g:
                z.append(R.cm_add(R.cm_cst(ly, int(round(c0.real * ly.ONE)), int(round(c0.imag * ly.ONE))), mem))
            else:
                p, o = R.cm_mul(ly, W[k + 1], mem)
                ok = ok and o
                z.append(R.cm_add(W[k], p))
                k += 2
        x, y, h12, h13, h23 = z
        c12, o1 = R.cm_mul(ly, h12, x)
        c13, o2 = R.cm_mul(ly, h13, y)
        xy, o3 = R.cm_mul(ly, x, y)
        c23, o4 = R.cm_mul(ly, h23, xy)
        ok = ok and o1 and o2 and o3 and o4
        fins = [rmods[0], rmods[1], x, y, c12, c13, c23]
        res, okp = R.eval_prog(ly, prog, fins, pins, seeds)
        kouts = [R.node_at(res, kk) for kk in KO]
        lows = [KL.lo_best(ly, o) / ly.ONE for o in kouts]
        his = [R.cm_hi(o) / ly.ONE for o in kouts]
        dU = -(-(1 << 60) // 1000)
        kc = KL.kill_choose(ly, dU, kouts) if ok and okp else None
        results.append(dict(kill=kc, ok_models=bool(ok and okp), lows=lows, his=his))
    info['members'] = results
    info['kill_ok'] = all((r_['kill'] is not None for r_ in results))
    return info
