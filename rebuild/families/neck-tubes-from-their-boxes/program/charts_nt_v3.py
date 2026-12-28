#!/usr/bin/env python3
"""charts_nt_v3.py [OUTDIR]: the NT septic chart on the e-pins for pkchart_v3 / chart_gen_v2, in the layout of the present strip records (NECK1.LAY_n3d9sc96s256) and with the table of kinds
NTCHART1.KindsNEV1 (0 = K_U_NE, 1 = K_FNTep): packages PKC.U_nt, PKC.F_nt; short exclusion of its own (compared in Lean)"""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ntc_prog_v1 as NP
import ln_ptm_v2 as LN, ln_ptm_ne_v1 as NE, ne_kill_v1 as NK
import pkchart_v3 as C


def nt():
    LN.set_sc(96)
    FP, FO = NP.prog_rows(); KP, KO, DK = NP.prog_kill(); FU, OU = NE.prog_U_ne(); FF, OF = NE.prog_F_ne('NTep'); K0, O0, _, _, _ = NK.kill_prog_full('NTep')
    e = dict(var='NT', own=True, K0=K0, O0=O0, KP=KP, KO=KO, DENS=[None, DK], fixed={0: LN.SEED3}, routes=[('K1', [0, 1], [4, 5, 6, 7, 8, 9], None), ('K2', [2, 3], [4, 5, 6, 7, 8, 9], None)], kindF=1, leanF='K_FNTep', kinds='NTCHART1.KindsNEV1')
    return C.Chart(name='NT', fam='NT', mU=2, mF=6, FU=FU, OU=OU, FF=FF, OF=OF, FP=FP, FO=FO, exs=[e], D=9, st=(6, 3, 8, 6), nzI=[5], kindU=0, leanU='K_U_NE', lay='NECK1.LAY_n3d9sc96s256', laymod='NECK1.LayP1d9')


def nth():
    """needed where the exact curve or the pairs come near (route K cannot hold there)"""
    d = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data', 'nodes_second_exclusion.json'))); c = nt(); K0 = [tuple(n) for n in d['nodes']]; O0 = list(d['KO']); sh = [('fv', n[1] - 3) if n[0] == 'pv' and n[1] >= 3 else ('fv', n[1] + 2) if n[0] == 'fv' else n for n in K0]
    e = dict(var='NTH', K0=K0, O0=O0, KP=sh, KO=list(O0), DENS=[None] + list(d['DENS']), fixed={0: LN.SEED3}, routes=[('H', [], [1, 2, 3, 4, 5, 6, 7], ('reNegS', 0, 8))], kindF=3, leanF='K_FNTepH', kinds='KDNT.KindsNEHV1')
    return C.Chart(name='NTH', fam='NT', mU=2, mF=6, FU=c.FU, OU=c.OU, FF=c.FF, OF=c.OF, FP=c.FP, FO=c.FO, exs=[e], D=9, st=(6, 3, 8, 6), nzI=[5], kindU=0, leanU='NTCHART1.KindsNEV1.K_U_NE', lay='NECK1.LAY_n3d9sc96s256', laymod='NECK1.LayP1d9', keepP=True)          # keepP: module <J>.P (rows and the short exclusion of kind 1) is written by nt()


