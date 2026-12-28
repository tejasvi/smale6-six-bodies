import os as os_
ROOT_ = os_.path.abspath(__file__)
for _ in range(6):
    ROOT_ = os_.path.dirname(ROOT_)
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, ROOT_ + '/program/charts/ext_pk2/pk2py')
import pk2_mixtm5_twin_v1 as M
from pk2_xg_twin_v1 import *
from pk2_xg_twin_v1 import XG

def l1L(cs):
    return sum((abs(c) for _, c in cs))

def pkL(K, cs):
    return sum((c * 2 ** (K.L.w * M.pexp(K.L, t)) for t, c in cs))

def ppoly(K, cs):
    bd = l1L(cs)
    if M.guard(K.L, bd):
        return M.PM(pkL(K, cs), 0, bd)
    return M.pfail(bd)

def gparX(K, cs):
    return XG([(ppoly(K, cs), M.pzero)], 0)

def gparXM(K, KM, cs):
    return XG([M.ccast(K, KM, (ppoly(K, cs), M.pzero))], 0)

def inMF(K, cs):
    ms = set(M.monos(K.L.D))
    return all((t in ms for t, _ in cs))

def rin_testG(S, nu, A, B, radN, rinN):
    for a in range(2 * nu):
        acc = sum((B(a, b) * (radN[b] if b < len(radN) else 0) for b in range(2 * nu)))
        if not A(a) * 2 ** S + acc <= (rinN[a] if a < len(rinN) else 0) * 2 ** S:
            return False
    return True

def rin_from_diag(S, nu, diag, radN):
    A = diag['A']
    Bm = diag['B']
    out = []
    for a in range(2 * nu):
        acc = A[a] * 2 ** S + sum((Bm[a % nu, b % nu] * radN[b] for b in range(2 * nu)))
        out.append(-(-acc // 2 ** S))
    return out
