""
import sys
sys.path[:0] = ['@KIT@/kb/src/s18/mixtm/py']
import m9mixr_twin_v1 as MR
def x23(K, O, e9):
    g = e9; t = O.mul(O.cst(0, 1), O.mul(O.mul(g[2], g[2]), g[2])); c = O.sub(O.cst(1, 0), t)
    if not (MR.recipOK(K, c) and MR.recipOK(K, g[1])): return None
    a3 = O.neg(O.mul(O.add(O.mul(O.add(O.cst(1, 0), t), MR.crecip(K, c)), O.mul(g[0], g[3])), MR.crecip(K, g[1])))
    return [g[1], g[0], g[2], a3, g[5], g[4], g[7], g[6], g[8]]
