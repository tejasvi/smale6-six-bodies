#!/usr/bin/env python3
"""corner_chartk_v1.py: the SCALED a2-chart K_k of the corner: a2 = W~ + 2^-k (var 0 + i var 1) (normalized
parameters), W~ = (WX + i WY) / 2^80 exact (WX = -2^79, WY = 1046960471077192669696698). Same rows and kill trees as corner_chart_v1
(plain trees under sigma(A)) with
  AK  = ['add', ['cst', WX, WY],  ['mul', ['cst', 2^(80-k), 0], A2]]    (a2)
  AKB = ['add', ['cst', WX, -WY], ['mul', ['cst', 2^(80-k), 0], A2B]]   (conj a2)
Why: the unscaled chart's packed kcheck overflows its product guards (10 bnd bnd < 2^255) on the slow X** roots / escaper for
eps = |a2 - W| < ~0.012 (a2-slopes V ~ eps^-3/4 .. eps^-3/2 raised to powers); normalized parameters scale every a2-slope by 2^-k.
A2ChartK(k): fF / fJ / fP / refine / track take TRUE a2 coordinates (inherited); build() returns the record in NORMALIZED units:
pc = (pc_true - (WX, WY)) 2^k, h = h_true 2^k, V = V_true 2^-k, Y1 = Y1_true 2^-k (Y unchanged), F / slopes / kill trees = K_k trees.
Lean side: SPS13LO.CornerSysK (FAK, TAK, TBK, rgOKK k) + rgCertK -> the SAME consumer CertAOK (true a2: pc' = W + pc / 2^k,
h' = h / 2^k, V' = V 2^k; exact since pc, h are multiples of 2^k by construction)."""
import sys

import mpmath as mp
import plain_matrix as np  # in place of numpy

import corner_chart_v1 as CC  # noqa: E402
import gk_aa_v1 as GA  # noqa: E402
import json  # noqa: E402

SC = CC.SC
WX = -(1 << 79)
WY = 1046960471077192669696698
N_UNK = CC.N_UNK


def trees_k(k, path=CC.TREES):
    AK = ['add', ['cst', WX, WY], ['mul', ['cst', 1 << (80 - k), 0], CC.A2]]
    AKB = ['add', ['cst', WX, -WY], ['mul', ['cst', 1 << (80 - k), 0], CC.A2B]]
    tj = json.load(open(path))['plain']
    F = tj['F']
    FA = [CC.subst(F[0], AK), CC.subst(F[0], AKB)] + [CC.subst(F[i], AK) for i in range(1, 6)]
    K = {kk: CC.subst(tj[kk], AK) for kk in CC.KEYS}
    return FA, K


class A2ChartK(CC.A2Chart):
    def __init__(self, k, path=CC.TREES):
        super().__init__(path)
        self.k = k
        self.name = 'a2k%d' % k
        self.FA, self.K = trees_k(k, path)
        self.CE = self.FA
        self.slopes = [[GA.slope3(self.FA[a], 2 + j, 2 + N_UNK) for j in range(N_UNK)] for a in range(N_UNK)]
        for kk in CC.KEYS:
            setattr(self, kk, self.K[kk])

    def build(self, x, arc, aic, h0, h1):
        D = super().build(x, arc, aic, h0, h1)
        k = self.k
        cx, cy = int(mp.nint(mp.mpf(arc) * SC)), int(mp.nint(mp.mpf(aic) * SC))
        hx, hy = int(mp.ceil(mp.mpf(h0) * SC)), int(mp.ceil(mp.mpf(h1) * SC))
        D['F'] = self.CE
        D['pc'] = [(cx - WX) << k, (cy - WY) << k]
        D['h'] = [hx << k, hy << k]
        D['V'] = [[int(round(v / (1 << k))) for v in row] for row in D['V']]
        D['Y1'] = [[[int(round(v / (1 << k))) for v in row] for row in m] for m in D['Y1']]
        return D


def norm_ph(k, cx, cy, hx, hy):
    """normalized (pc, h) of a true-coordinate leaf (integers at 2^80)"""
    return [(cx - WX) << k, (cy - WY) << k], [hx << k, hy << k]
