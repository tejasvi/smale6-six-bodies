"""symtm_mono_v1.py:
SymTM.MonoS1.monoStage1B K hK ps huge d cell ks hs1 hs2 with ps = JK2KG.R5gV1.rootProg (compiled KIns from data/r5g_kins_v1.json,
printed by the Lean module SymTMR5gJsonV1).

  env  = SymTM.Mono.monoEnv: slots 0, 1 linC (plin of the floored 2^80 data, error + 2), 2..7 symbol variables (centreC of the PCert
  front = identity / huge transform (inv 3, mul 4 24, mul 7 24), outs as SymTM.MonoS1.outsM;
  stage 2 = compiled R5g; hulls of the SLOTS5 registers on the collapse (lean6eng8a's F.hull_data).

mono_cell(K, d, o, hb, ks, huge) -> dict(ok, flag1, flag2, hulls {slot: (reg, cr, ci, e, rr, ri)})
union_hulls([cell results]) -> per slot the union rectangle (same HullD for every cell; LitOfDM-ready, e = S)
"""
import json, os, sys
import symtm_exact_v1 as X
import mixtm4_twin_v1 as T
import mixfact_twin_v1 as F
import r5c0_hull_twin_v1 as H1

TCH = 141670994486089356410880
NCH = 1360041547066457821544448
SC = 2 ** 80
SLOTS5 = [2, 50, 51, 52, 54, 86, 87, 88, 89, 90, 93]
_R5G = None


def r5g():
    global _R5G
    if _R5G is None:
        d = json.load(open((__import__('os').path.dirname(__import__('os').path.abspath(__file__)) + '/r5g_kins_v1.json')))
        _R5G = ([tuple(x) for x in d['prog']], d['regOf'])
    return _R5G


def load_mono(path):
    d = json.load(open(path))
    Pre = [[(int(m[0]), int(m[1]), int(m[2])) for m in Pj] for Pj in d['P']]
    Pim = [[(int(m[0]), int(m[1]), int(m[3])) for m in Pj] for Pj in d['P']]
    return dict(pc=[int(x) for x in d['pc']], h=[int(x) for x in d['h']], P=Pre + Pim,
                rR=[int(x) for x in d['rR']], rI=[int(x) for x in d['rI']], ks=[int(x) for x in d['ks']],
                huge=(d.get('chart', 'plain') == 'huge'), src=os.path.basename(path))


def cpowC(K, dv, n):
    r = T.ccst(K, 1, 0)
    for _ in range(n):
        r = T.cmulC(K, r, dv)
    return r


def monoC(K, d0, d1, m):
    a, b, c = m
    return T.cmulC(K, T.cmulC(K, F.ccstD(K, c, 0, 80), cpowC(K, d0, a)), cpowC(K, d1, b))


def polyC(K, d0, d1, L):
    acc = T.czero
    for m in reversed(L):        # polyC (m :: L) = cadd (monoC m) (polyC L): a right fold
        acc = T.cadd(K, monoC(K, d0, d1, m), acc)
    return acc


def centreC(K, d0, d1, Lre, Lim):
    return T.cadd(K, polyC(K, d0, d1, Lre), T.ckmul(K, polyC(K, d0, d1, Lim), 0, 1))


def linC(K, c, h, t):
    k = 80 - K.S
    x = T.plin(K, H1.fdiv(c, k), H1.fdiv(h, k), t)
    return (T.PM(x.v, x.e + 2, x.bd), T.pzero)


def rdR(ks, j):
    return {0: (TCH, 0, TCH), 1: (NCH, 0, NCH), 2: (0, 0, SC), 13: (ks[0], 0, 0), 14: (ks[1], 0, 0),
            15: (ks[2], 0, 0)}.get(j, (0, 0, 0))


def restC(K, x):
    k = 80 - K.S
    re, im, e = x
    return T.caddErr(F.ccstD(K, re, im, 80), H1.cabs(e, k), H1.cabs(e, k))


def radM(K, d):
    k = 80 - K.S
    return [H1.cabs(max(d['rR'][j], d['rI'][j]), k) for j in range(6)]


def monoEnv(K, d, o, hb, ks):
    env = []
    d0, d1 = linC(K, o[0], hb[0], 0), linC(K, o[1], hb[1], 1)
    for i in range(24):
        if i < 2:
            env.append((linC(K, d['pc'][i] + o[i], hb[i], i), [], 0))
        elif i < 8:
            j = i - 2
            env.append((centreC(K, d0, d1, d['P'][j], d['P'][6 + j]), X.unitA(K, j), 0))
        else:
            env.append((restC(K, rdR(ks, i - 8)), [], 0))
    return env


def frontM(huge):
    p = [('v', i) for i in range(24)]
    return p + [('i', 3), ('m', 4, 24), ('m', 7, 24)] if huge else p


def outsM(huge):
    return [0, 1, 2, 24, 25, 5, 6, 26] + list(range(8, 24)) if huge else list(range(24))


def mono_cell(K, d, o, hb, ks, huge):
    O = X.AffOps(K, radM(K, d))
    env = monoEnv(K, d, o, hb, ks)
    regs1, flag1 = X.akvalues(O, env, frontM(huge))
    env2 = [X.tget(O, regs1, r) for r in outsM(huge)[:24]]
    prog2, regOf = r5g()
    regs2, flag2 = X.akvalues(O, env2, prog2)
    hulls = {}
    for s in SLOTS5:
        r = regOf[s]
        hulls[s] = (r,) + tuple(F.hull_data(K, O.collapse(X.tget(O, regs2, r))))
    return dict(ok=bool(flag1 and flag2), flag1=bool(flag1), flag2=bool(flag2), hulls=hulls)


def union_hulls(cells):
    """per slot one HullD (reg, cr, ci, e = S, rr, ri) containing every cell's rectangle: centre = floored midpoint of the extreme
    edges, radius = max_k (r_k + |c_k - c_U|) (then mag1(T - c_U) <= mag1(T - c_k) + |c_k - c_U| <= r_U on every cell)"""
    out = {}
    for s in SLOTS5:
        hs = [c['hulls'][s] for c in cells]
        reg, e = hs[0][0], hs[0][3]
        assert all(h[0] == reg and h[3] == e for h in hs)
        res = []
        for ci_, ri_ in ((1, 4), (2, 5)):
            lo = min(h[ci_] - h[ri_] for h in hs)
            hi = max(h[ci_] + h[ri_] for h in hs)
            cU = (lo + hi) // 2
            rU = max(h[ri_] + abs(h[ci_] - cU) for h in hs)
            res.append((cU, rU))
        out[s] = (reg, res[0][0], res[1][0], e, res[0][1], res[1][1])
    return out


def lit_of(S, s, hd):
    """the 2^80 hull literal of a HullD (SymTM.MonoS1.LitOfDM)"""
    reg, cr, ci, e, rr, ri = hd
    return (s, (cr * 2 ** (80 - e), rr * 2 ** (80 - S)), (ci * 2 ** (80 - e), ri * 2 ** (80 - S)))


def rel_widths(hulls):
    out = {}
    for s, (reg, cr, ci, e, rr, ri) in hulls.items():
        c = abs(complex(cr, ci))
        out[s] = round(max(rr, ri) / c, 4) if c > 0 else float('inf')
    return out
