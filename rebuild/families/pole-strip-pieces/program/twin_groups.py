"""The outer layer, with box polynomials given term by term."""
import sys
sys.dont_write_bytecode = True
import twin_numbers as M
from twin_first import *
from twin_first import XG

def l1L(cs):
    return sum((abs(c) for _, c in cs))

def pkL(K, cs):
    return sum((c << K.L.w * M.pexp(K.L, t) for t, c in cs))

def ppoly(K, cs):
    bd = l1L(cs)
    if M.guard(K.L, bd):
        return M.PM(pkL(K, cs), 0, bd)
    return M.pfail(bd)

def gparX(K, cs):
    return XG([(ppoly(K, cs), M.pzero)], 0)
