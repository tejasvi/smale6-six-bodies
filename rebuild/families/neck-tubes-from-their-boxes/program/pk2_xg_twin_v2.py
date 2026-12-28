#!/usr/bin/env python3
"""pk2_xg_twin_v2.py (): = pk2_xg_twin_v1 + the EXPLICIT polynomial parameter models of PK2.XGPolyParV1
(ppoly / gparX / gparXM, op for op): ppoly K cs = PM(sum c 2^(w pexp t), 0, sum |c|) under the guard, else pfail(sum |c|)."""
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, __file__.rsplit('/', 1)[0] if '/' in __file__ else '.')
import pk2_mixtm5_twin_v1 as M  # noqa: E402
from pk2_xg_twin_v1 import *  # noqa: E402,F401,F403
from pk2_xg_twin_v1 import XG  # noqa: E402


def l1L(cs):
    return sum(abs(c) for _, c in cs)


def pkL(K, cs):
    return sum(c * 2 ** (K.L.w * M.pexp(K.L, t)) for t, c in cs)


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
    return all(t in ms for t, _ in cs)


def rin_testG(S, nu, A, B, radN, rinN):
    """mirror of PK2.XGLocV1.rinTestG: A(a) 2^S + sum_b B(a, b) radN_b <= rinN_a 2^S for every realified row a < 2 nu"""
    for a in range(2 * nu):
        acc = sum(B(a, b) * (radN[b] if b < len(radN) else 0) for b in range(2 * nu))
        if not A(a) * 2 ** S + acc <= (rinN[a] if a < len(rinN) else 0) * 2 ** S:
            return False
    return True


def rin_from_diag(S, nu, diag, radN):
    """the smallest natural inner radii passing rin_testG, from row_testG's diag (A list, B dict over (a % nu, b % nu))"""
    A = diag['A']
    Bm = diag['B']
    out = []
    for a in range(2 * nu):
        acc = A[a] * 2 ** S + sum(Bm[(a % nu, b % nu)] * radN[b] for b in range(2 * nu))
        out.append(-(-acc // 2 ** S))
    return out
