"""charts_h_v1.py: chart of the lower-neck kind H (Lean PKH.MidHV1; the four near zeros HR_00 .. HR_03 at slab 18 and above) for pkchart_v4 / chart_gen_v4 / leaf_gen_v4: root = the present root kind K_U (chart PKW.U_ln of kind W, shared),
fibre unknowns p, sg, al, be, gb; joined rows prog_h_v1.joint(); exclusion = the kind's own program HK, shifted: outputs 0 e^2 U3^2, 1 e^2 U2^2, 2 p, 3 rho (ge), 4 K1, 5 Kf1 (ge).  Table PKH.KindsH1 = NPC5.Kinds9E6 (0 .. 27) + 28 K_FHK."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pkchart_v4 as C
import ln_ptm_v2 as LN
LN.set_sc(96)
import prog_h_v1 as H
KIN, KI = 'PKH.KindsH1', 28


def shift(prog, mU=2): return [('fv', n[1] - 3) if n[0] == 'pv' and n[1] >= 3 else ('fv', n[1] + mU) if n[0] == 'fv' else n for n in prog]


def chart(st=(6, 3, 8, 6)):
    FU, OU = LN.prog_U(); FF, OF, _ = H.prog_F(); FP, FO = H.joint(); K0, O0, _ = H.prog_K()
    e = dict(var='HK', K0=K0, O0=list(O0), KP=shift(K0), KO=list(O0), DENS=[None], fixed={0: LN.SEED3}, routes=[('K', [4, 5], [0, 1, 2, 3], None)], kindF=KI, leanF='K_FHK', kinds=KIN)
    return C.Chart(name='H', fam='H', mU=2, mF=5, FU=FU, OU=OU, FF=FF, OF=OF, FP=FP, FO=FO, exs=[e], D=9, st=st, nzI=[], kindU=0, leanU='NPC5.Kinds9E6.K_U', lay='NECK1.LAY_n3d9sc96s256', laymod='NECK1.LayP1d9')


def packs(st=(6, 3, 8, 6)): return ('PKW.U_ln', 'PKH.F_H') if tuple(st) == (6, 3, 8, 6) else ('PKH.U_e', 'PKH.F_He')


def to_h(p, U2, V3, y, x, c13, c12, c23):
    """a D3 point (PM values y, x, c13, c12, c23 at the pins p = e, s, v and the root unknowns U2, V3) in the unknowns of kind H"""
    e, s, _ = [float(q) for q in p]; G = (e * s) ** 3; d = e * G; U3 = 1j * U2 + G * V3; u3, u2 = e * U2, e * U3; pp = u3 / (d * y); rho = u2 * y / (u3 * x); return [U2, V3, pp, (-1j * rho - 1) / G, c13 / u3, c12 / u2, c23 * e / (y * u2)]


def test():
    """joined rows and shifted exclusion against the kind's programs at random Gaussian-rational points (exact)"""
    import random
    from fractions import Fraction as F
    class Z:
        def __init__(s, a, b=0): s.a, s.b = F(a), F(b)
        def __add__(s, o): return Z(s.a + o.a, s.b + o.b)
        def __sub__(s, o): return Z(s.a - o.a, s.b - o.b)
        def __mul__(s, o): return Z(s.a * o.a - s.b * o.b, s.a * o.b + s.b * o.a) if isinstance(o, Z) else Z(s.a * o, s.b * o)
        def __neg__(s): return Z(-s.a, -s.b)
        def inv(s): n = s.a ** 2 + s.b ** 2; return Z(s.a / n, -s.b / n)
        def __eq__(s, o): return s.a == o.a and s.b == o.b
    one = lambda a, b: Z(F(a, 2 ** 96), F(b, 2 ** 96)); rng = random.Random(4); q = lambda: F(rng.randint(-30, 30), rng.randint(1, 20)); ch = chart(); ok = []
    def ev(P, f, p):
        r = []
        for n in P:
            t = n[0]; g = lambda x: r[len(r) - x]
            r.append(f[n[1]] if t == 'fv' else p[n[1]] if t == 'pv' else one(n[1], n[2]) if t == 'cst' else g(n[1]) + g(n[2]) if t == 'add' else g(n[1]) - g(n[2]) if t == 'sub' else g(n[1]) * g(n[2]) if t == 'mul' else -g(n[1]) if t == 'neg' else g(n[2]) * n[1] if t == 'smul' else g(n[1]).inv())
        return r
    for _ in range(4):
        pins, x = [Z(q()) for _ in range(3)], [Z(q(), q()) for _ in range(7)]; r = ev(ch.FP, x, pins); f, u = ev(ch.FF, x[2:], pins + x[:2]), ev(ch.FU, x[:2], pins)
        ok.append(all(a == b for a, b in zip([r[k] for k in ch.FO], [u[k] for k in ch.OU] + [f[k] for k in ch.OF]))); e = ch.exs[0]; a, b = ev(e['K0'], x[2:], pins + x[:2]), ev(e['KP'], x, pins); ok.append(all(a[k] == b[k] for k in e['KO']))
    print('rows and exclusion equal to the kind:', all(ok), '| joined rows', len(ch.FP), 'nodes, body', len(ch.bJ), 'instructions, N', ch.NJ, '; exclusion', len(e['KP']), 'nodes')


