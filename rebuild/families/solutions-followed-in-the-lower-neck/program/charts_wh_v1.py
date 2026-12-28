#!/usr/bin/env python3
"""the chart with the other form of the exclusion"""
import charts_w_v1 as CW
import w0h_kill_v1 as WK
C, LN = CW.C, CW.LN
_sp, _cs = C.special, C.cand_special


def atom(sp):
    return ('reNegS', ('out', sp[1])) if sp[0] == 'reS' else ('reNegS', ('mul', ('out', sp[1]), ('conj', ('out', sp[2]))))


def special(ly, ou, sp):
    if sp[0] in ('reS', 'reD'):
        a = atom(sp)
        return [a] if C.RB2.kaB(ly, ou, a) else None
    return _sp(ly, ou, sp)


def cand_special(ly, ou, F, sp):
    if sp[0] in ('reS', 'reD'):
        v = F(sp[1]) if sp[0] == 'reS' else F(sp[1]) * F(sp[2]).conj()
        return [atom(sp)] if v.real.max() < 0 else None
    return _cs(ly, ou, F, sp)


C.special, C.cand_special = special, cand_special


def excl():
    K0, O0, CHK, DN, lay = WK.kill_prog_full('W0')
    return dict(var='W0H', K0=K0, O0=list(O0), KP=CW.shift(K0), KO=list(O0), DENS=[None] + list(DN), fixed={0: LN.SEED3},
                routes=[('S', [], [3, 4, 5], ('reS', 2)), ('D', [], [3, 4, 5], ('reD', 0, 1))], kindF=28, leanF='K_FW0H', kinds='KDWH.KindsW0HV1')


def chart(st=(6, 3, 8, 6), both=True):
    ch = CW.chart(0, st)
    ex = excl()
    ch.exs = (ch.exs if both else []) + [ex]
    ex['stg'] = C.stages(ex)
    return ch
