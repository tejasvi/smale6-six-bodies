#!/usr/bin/env python3

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'ptmlib'))
sys.path.insert(0, HERE)
import ptmc1_base_v1 as B
import ln_ptm_v2 as LN

BINOM = [[1]]
for _m in range(1, 20):
    BINOM.append([1] + [BINOM[-1][r - 1] + BINOM[-1][r] for r in range(1, _m)] + [1])

def sub_comp(ly, comp, dim, sigma):

    D = 2 * ly.d + 1
    M = ly.d
    acc = {}
    for idx, c in LN.coeffs(ly, comp).items():
        e = [idx % D, (idx // D) % D, idx // (D * D)]
        m = e[dim]
        for r in range(m + 1):
            f = list(e)
            f[dim] = r
            j = f[0] + f[1] * D + f[2] * D * D
            acc[j] = acc.get(j, 0) + c * BINOM[m][r] * (sigma ** (m - r)) * (1 << (M - m))
    out = {}
    half = 1 << (M - 1)
    for j, v in acc.items():
        q = (abs(v) + half) >> M
        if q:
            out[j] = q if v > 0 else -q
    return LN.from_coeffs(ly, out)

def sub_pair(ly, pair, dim, sigma):
    return (sub_comp(ly, pair[0], dim, sigma), sub_comp(ly, pair[1], dim, sigma))

def sub_rec(ly, rec, dim, sigma):
    r = dict(rec)
    r['cen'] = [sub_pair(ly, p, dim, sigma) for p in rec['cen']]
    r['Y'] = [[sub_pair(ly, p, dim, sigma) for p in row] for row in rec['Y']]
    r['seed'] = [sub_pair(ly, p, dim, sigma) for p in rec['seed']]
    r['atoms'] = []
    return r
