"""A complex Taylor model as a rectangle with exact rational corners: centre, and the sum of all other digits and the error as radius
(a little widened: 4096 + radius / 2^32 units, so that the check in Lean, which reads the rounded numbers, has room)."""

import mpmath as mp

import record as E
import straight_line as C
import taylor as T
from rationals import Fr


def ccstD(K, kr, ki, e):
    return (C.pcstD(K, kr, e), C.pcstD(K, ki, e))


def hull_data(K, Tm):
    cr, ci, e = (E.c0(K, Tm[0]), E.c0(K, Tm[1]), K.S)
    D = T.csub(K, Tm, ccstD(K, cr, ci, e))
    return (cr, ci, e, T.mag1(K, D[0]), T.mag1(K, D[1]))


def hd_of(K, O, regs, regof, k):
    hd = hull_data(K, C.tget(O, regs, regof[k]))
    assert hd[2] == K.S
    h = [int(v) for v in hd]
    h[3] += 4096 + (h[3] >> 32)
    h[4] += 4096 + (h[4] >> 32)
    return tuple(h)


def row_cb(S, ex, hd):
    cr, ci, e, rr, ri = (int(x) for x in hd)
    assert e == S
    k = S + ex
    return tuple(Fr(v, 1 << k) if k >= 0 else Fr(v << -k) for v in (cr - rr, cr + rr, ci - ri, ci + ri))


def rect(K, O, gr, regof, rg, k):
    hd = hd_of(K, O, rg, regof, k)
    return (tuple((Fr(x) for x in row_cb(K.S, 0 if k < 9 else int(gr['exlist'][k]), hd))), hd)


def cen(K, z):
    return mp.mpc(mp.mpf(E.c0(K, z[0])) / 2 ** K.S, mp.mpf(E.c0(K, z[1])) / 2 ** K.S)

