#
#
# lean/TRA1/K6/KBase.lean + the K6 ports (TRA1.K6.TK.ops / mul / inv fix K = 6; cbrtCand = Newton towards rho^(-1/3) in TK
# arithmetic with the dummy deviation box D0; boxR = the linear box models [[c], [ax, ay]]). Twins tra7k / tra8k / tra9k /
# tra10k / tra7xk import this module as M in place of tra2_mirror.
import sys
pass
import tk_mirror as TK
from tra2_mirror import (pt_add, pt_neg, pt_sub, pt_conj, pt_mul, pt_mod, pt_inv, pt_ofNat, pt_smul, cdivP, lsAdd, lsNeg, lsMul,
                         lsScale, lsBound)
from tra1_mirror import cb_up, cb_lo2, ndiv, nsub

KC = int(__import__('os').environ.get('TRA1_KC', '6'))   # 12-13: TRA1_KC = 7 / 8 for TWIN-ONLY order tests (Lean is K6)
PT0 = (0, 0, 0, 0)
D0 = (0, 0, [])


class T2Ops:
    """TRA1.K6.TK.ops P D = TRA1.TK.ops P 6 D (name kept for the twins)"""
    def __init__(s, P, D): s.P = P; s.D = D
    def add(s, f, g): return TK.tk_add(f, g)
    def sub(s, f, g): return TK.tk_sub(f, g)
    def mul(s, f, g): return TK.tk_mul(s.P, KC, s.D, f, g)
    def neg(s, f): return TK.tk_neg(f)
    def cst(s, b, n): return TK.tk_cst(s.P, b, n)


def t2_add(f, g): return TK.tk_add(f, g)
def t2_neg(f): return TK.tk_neg(f)
def t2_sub(f, g): return TK.tk_sub(f, g)
def t2_cst(P, b, n): return TK.tk_cst(P, b, n)
def t2_mul(P, D, f, g): return TK.tk_mul(P, KC, D, f, g)
def t2_toCB(P, D, f): return TK.tk_toCB(P, D, f)
def t2_inv(P, D, g): return TK.tk_inv(P, KC, D, g)
def t2_ofPt(c): return TK.tk_ofPt(c)
T2ZERO = TK.tk_ofPt(PT0)
def t2_slot(P, k): return TK.tk_slot(P, k)
def t2_withSlot(P, k, f): return TK.tk_withSlot(P, k, f)
def t2_conjData(f): return TK.tk_conjData(f)
def nodeBeq(f, g): return TK.tk_nodeBeq(f, g)
def cbRad(P, D, f): return TK.cbRad(P, D, f)
def cen(f): return TK.cen(f)
def ls_of(f): return f[1]
def t2_ball(c, rad): return TK.tk_ball(c, rad)
def t2_ballAt(cT, rad): return TK.tk_ballAt(cT, rad)
def t2_dropTo(P, D, f, k): return TK.tk_dropTo(P, D, f, k)
def t2_isReal(f): return TK.tk_isReal(f)
def tk_node(co): return (co, [], 0)


# ---------- K6/KBase: candidate cube root ----------
def scaleC(P, c, f): return ([lsScale(P, c, A) for A in f[0]], lsScale(P, c, f[1]), 0)
def third(P): return ((1 << P) // 3, 0, 0, 0)


def rcbrtSteps(P, rho, n, y):
    for _ in range(n):
        y3 = TK.tk_mul(P, KC, D0, TK.tk_mul(P, KC, D0, y, y), y)
        y = scaleC(P, third(P), TK.tk_mul(P, KC, D0, y, TK.tk_sub(TK.tk_cst(P, False, 4), TK.tk_mul(P, KC, D0, rho, y3))))
    return y


def cbrtCand(P, rho, u0):
    y = rcbrtSteps(P, rho, TK.nbits(KC, KC), TK.tk_ofPt(pt_inv(P, u0)))
    return TK.noE(TK.tk_mul(P, KC, D0, rho, TK.tk_mul(P, KC, D0, y, y)))


# ---------- driver (K6 ports of Drv.branches / mainEnv, DrvWS.r2Of / r3Of) ----------
def mainEnv(p, t2, t3): return [t2, t3, p['r2'], p['r3'], p['z2'], p['z3'], p['w']]


def branches(P, D, om, rho, u0):
    o = T2Ops(P, D)
    u = cbrtCand(P, rho, u0)
    res = cb_up(t2_toCB(P, D, o.sub(rho, o.mul(u, o.mul(u, u)))))
    lo = cb_lo2(t2_toCB(P, D, u))
    if not (0 < lo): return None
    r0 = ndiv(res << (P + P), lo) + 1
    rr = r0 + cdivP(P, om['eps'] * cb_up(t2_toCB(P, D, u)))
    return rr, [t2_withSlot(P, 2, u), t2_withSlot(P, 3, o.mul(t2_ofPt(om['w1']), u)), t2_withSlot(P, 4, o.mul(t2_ofPt(om['w2']), u))]


def boxR(P, b):
    return ([[b['c2']], [b['ax2'], b['ay2']]], [], 0), ([[b['c3']], [b['ax3'], b['ay3']]], [], 0)
