"""group4.py: group3 with the two sign tests that need no conjugation (Lean SgKill.e3 / SgKill.hol, OpsV2.cellK / cellG): linear in s, no ball for the slot."""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
from group3 import *
import group1 as V1


def cellK(k, Kv, D, bm, s, v, a, b, c, i3):
    """K = C1^3 (Z1 / N3)^2, at a true point e^3 / S^5"""
    mul, add, sub, sq, cu, neg = k.ops(Kv, D); one = k.one; s2 = sq(s); v2 = sq(v); x3 = cu(bm["x"]); ua = mul(x3, cu(a)); oA = sub(one, bm["A2"])
    C1 = add(add(mul(bm["w1"], s2), mul(bm["w2"], v2)), mul(mul(bm["t2"], bm["w3h"]), mul(s2, v2)))
    Z = add(add(mul(mul(k.g["eval_N3_xt"](Kv, D, bm, s, v), mul(bm["w2"], oA)), ua), mul(mul(bm["w3h"], oA), mul(cu(v), ua))),
            mul(mul(bm["w3h"], bm["t3"]), sub(mul(mul(bm["A2"], add(one, bm["t2"])), cu(b)), mul(add(one, mul(bm["A2"], bm["t2"])), mul(x3, cu(c))))))
    return mul(cu(C1), sq(mul(Z, i3)))


def cellG(k, Kv, D, bm, kT, q):
    """K (1 + 9 l) - (uM + 9 l + 24 l^2)^3, l = w3h N5 / N3"""
    mul, add, sub, sq, cu, neg = k.ops(Kv, D); cst = lambda n: k.TK.tk_cst(k.P, False, n); l = mul(bm["w3h"], q); l9 = mul(cst(9), l); w3 = mul(bm["t2"], bm["w3h"])
    uM = add(add(mul(bm["w1"], bm["w2"]), mul(bm["w1"], w3)), mul(bm["w2"], w3))
    return sub(mul(kT, add(cst(1), l9)), cu(add(add(uM, l9), mul(cst(24), sq(l)))))


