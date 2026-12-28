#!/usr/bin/env python3
"""the chart with the third form of the exclusion"""
import charts_wh_v1 as WH
import e2_kill_v1 as EK
CW = WH.CW
C, LN = CW.C, CW.LN
_sp, _cs = C.special, C.cand_special


def atoms(sp):
    return [('reNegS', ('mul', ('out', sp[1]), ('conj', ('out', sp[2])))), ('reNegS', ('mul', ('out', sp[3]), ('conj', ('out', sp[4]))))]


def special(ly, ou, sp):
    if sp[0] == 'reE':
        a = atoms(sp)
        return a if all(C.RB2.kaB(ly, ou, q) for q in a) else None
    return _sp(ly, ou, sp)


def cand_special(ly, ou, F, sp):
    if sp[0] == 'reE':
        ok = all((F(i) * F(j).conj()).real.max() < 0 for i, j in ((sp[1], sp[2]), (sp[3], sp[4])))
        return atoms(sp) if ok else None
    return _cs(ly, ou, F, sp)


C.special, C.cand_special = special, cand_special


def excl():
    K0, O0, CHK, DN, lay = EK.kill_prog_full()
    return dict(var='W2E', K0=K0, O0=list(O0), KP=CW.shift(K0), KO=list(O0), DENS=[None] + list(DN), fixed={0: LN.SEED3},
                routes=[('E+', [], [5, 6, 7], ('reE', 3, 5, 0, 2)), ('E-', [], [5, 6, 7], ('reE', 4, 5, 1, 2))], kindF=28, leanF='K_FW2E', kinds='T0BE.KindsW2EV1')


def chart(st=(6, 3, 8, 6)):
    ch = CW.chart(2, st)
    e = excl()
    ch.exs = [e]
    e['stg'] = C.stages(e)
    return ch
