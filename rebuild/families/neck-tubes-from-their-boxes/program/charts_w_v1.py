#!/usr/bin/env python3
"""charts_w_v1.py [OUTDIR]: the w-free kinds (table NPC5.Kinds9E6: 22 K_FW0K, 24 K_FW1K, 26 K_FW2K; root 0 K_U;
Rows of the kind: conv/ln_ptm_w.py prog_F(w); joined rows = ck_v6 build (root rows + the same five rows, value for value); exclusion = the kind's own prog_K(w), shifted (no comparison of the exclusion): outputs 0 u2^2, 1 u3^2, 2 xi^2, 3 eta^2 (ge), 4 K, 5 Kf (ge),
6 M (imNe, route T2).  Settings 6 3 8 6 (packages PKC.U_nw, PKC.F_w<w>) and 8 5 10 6 (PKC.U_nw8, PKC.F_w<w>e).  Env PKBR = the unpacked package upbase_v5."""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
for p in (HERE,):
    if p not in sys.path:
        sys.path.insert(0, p)
import ln_ptm_v2 as LN  # noqa: E402
import pkchart_v4 as C  # noqa: E402
LN.set_sc(96)
import ck_v6 as CK  # noqa: E402
import ln_ptm_w as LW  # noqa: E402
WT = {0: 'S', 1: 'O', 2: 'U'}
KIND = {0: (22, 'K_FW0K'), 1: (24, 'K_FW1K'), 2: (26, 'K_FW2K')}
KIN = 'NPC5.Kinds9E6'
_sp, _cs = C.special, C.cand_special


def special(ly, ou, sp):
    if sp[0] == 'imNe1':
        a = ('imNe', ('out', sp[1]))
        return [a] if C.RB2.kaB(ly, ou, a) else None
    return _sp(ly, ou, sp)


def cand_special(ly, ou, F, sp):
    if sp[0] == 'imNe1':
        v = F(sp[1])
        return [('imNe', ('out', sp[1]))] if v.imag.min() * v.imag.max() > 0 else None
    return _cs(ly, ou, F, sp)


C.special, C.cand_special = special, cand_special


def shift(prog, mU=2):
    return [('fv', n[1] - 3) if n[0] == 'pv' and n[1] >= 3 else ('fv', n[1] + mU) if n[0] == 'fv' else n for n in prog]


def chart(w, st=(6, 3, 8, 6)):
    FU, OU = LN.prog_U()
    FF, OF = LW.prog_F(w)
    FP, FO = CK._prog(lambda P, t: CK.build(P, t)[0], WT[w])
    K0, O0, _, DN = LW.prog_K(w)
    e = dict(var='W%dK' % w, K0=K0, O0=list(O0), KP=shift(K0), KO=list(O0), DENS=[None] + list(DN), fixed={0: LN.SEED3},
             routes=[('K', [4, 5], [0, 1, 2, 3], None), ('T2', [], [0, 1, 2, 3], ('imNe1', 6))], kindF=KIND[w][0], leanF=KIND[w][1], kinds=KIN)
    return C.Chart(name='W%d' % w, fam='W%d' % w, mU=2, mF=5, FU=FU, OU=OU, FF=FF, OF=OF, FP=FP, FO=FO, exs=[e], D=9, st=st, nzI=[], kindU=0, leanU='K_U', lay='NECK1.LAY_n3d9sc96s256', laymod='NECK1.LayP1d9')


def packs(w, st):
    e = '' if st == (6, 3, 8, 6) else 'e'
    return 'PKC.U_nw' + e, 'PKC.F_w%d%s' % (w, e)


def test():
    """joined rows against the kind's rows, shifted exclusion against the kind's, at random Gaussian-rational points (exact)"""
    import random
    from ses_fact_v1 import _zq
    from short_rows_v1 import ev
    Zq, F = _zq()
    one = lambda a, b: Zq(F(a, 2 ** 96), F(b, 2 ** 96))
    rng = random.Random(4)
    q = lambda: F(rng.randint(-30, 30), rng.randint(1, 20))
    for w in range(3):
        ch = chart(w)
        ok = []
        for _ in range(4):
            pins, x = [Zq(q()) for _ in range(3)], [Zq(q(), q()) for _ in range(7)]
            r = ev(ch.FP, x, pins, one)
            f, u = ev(ch.FF, x[2:], pins + x[:2], one), ev(ch.FU, x[:2], pins, one)
            ok.append(all(a == b for a, b in zip([r[k] for k in ch.FO], [u[k] for k in ch.OU] + [f[k] for k in ch.OF])))
            e = ch.exs[0]
            a, b = ev(e['K0'], x[2:], pins + x[:2], one), ev(e['KP'], x, pins, one)
            ok.append(all(a[k] == b[k] for k in e['KO']))
        print('w', w, 'rows and exclusion equal to the kind:', all(ok), '| joined rows', len(ch.FP), 'nodes, body', len(ch.bJ), 'instructions, N', ch.NJ, '; exclusion', len(e['KP']), 'nodes', flush=True)


