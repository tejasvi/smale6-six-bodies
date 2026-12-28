"""The equations and tables of the far roots over (w, q, s)."""
import json, os, sys
from fractions import Fraction as F
import npa_emit_piece_v3 as E3
G, C, GA, UTB = E3.G, E3.C, E3.GA, E3.UTB
SC, HDR = E3.SC, E3.HDR
p1, p2, p3, li, li2, qlean = E3.p1, E3.p2, E3.p3, E3.li, E3.li2, E3.qlean
MENU8 = ["T2p", "T2m", "T3rep", "T3rem", "T3ab", "S", "TKp", "TKm"]
MENU13 = MENU8 + ["TXKp", "TXKm", "T3Xrep", "T3Xrem", "T3Xab"]

V = lambda i: ('var', i)
ES6 = ('mul', ('mul', V(2), ('mul', V(2), V(2))), ('mul', V(2), ('mul', V(2), V(2))))
ER4 = ('mul', ('mul', V(1), V(1)), ('mul', V(1), V(1)))
EV2 = ('mul', V(0), V(0))
EV14 = ('mul', ('mul', ('mul', EV2, EV2), ('mul', EV2, EV2)), ('mul', ('mul', EV2, EV2), EV2))
EAP = ('add', ES6, ('cst', 0, SC))
EAM = ('sub', ES6, ('cst', 0, SC))
EXC = ('add', ('cst', SC, 0), ('mul', ('mul', ER4, EV2), V(5)))
EXCT = ('add', ('cst', SC, 0), ('mul', ('mul', ('mul', ER4, EV2), ES6), V(5)))
EXFT6 = ('add', ('cst', SC, 0), ('mul', ES6, V(5)))
EYT6 = ('add', ('cst', SC, 0), ('mul', ES6, V(6)))
EYD = ('add', ('mul', ('mul', ('mul', EAP, ER4), EV14), V(6)), EAM)
EYDT = ('add', ('mul', ('mul', ('mul', ('mul', EAP, ER4), EV14), ES6), V(6)), EAM)
EYD_MP = ('add', ('mul', ('mul', ('mul', EAM, ER4), EV14), V(6)), EAP)
EYDT_MP = ('add', ('mul', ('mul', ('mul', ('mul', EAM, ER4), EV14), ES6), V(6)), EAP)

KEYS = ["PFcP", "PFcM", "PFf", "PFcTPM", "PFcTMP", "PFdP", "PFdM", "PFdTPM", "PFdTMP", "PFeR"]
TIES_F10G = [(5, 0, 5, 0), (6, 0, 5, 0), (0, 9, 4, 1), (0, 2, 4, 2), (3, 0, 4, 3), (4, 0, 4, 3), (7, 0, 5, 4), (8, 0, 5, 4), (5, 1, 5, 0),
             (6, 1, 5, 0), (1, 9, 4, 1), (1, 2, 4, 2), (3, 1, 4, 3), (4, 1, 4, 3), (7, 1, 5, 4), (8, 1, 5, 4), (5, 9, 5, 5), (5, 2, 4, 6),
             (5, 3, 5, 7), (5, 4, 5, 7), (7, 5, 4, 3), (8, 5, 4, 3), (6, 9, 5, 5), (6, 2, 4, 6), (6, 3, 5, 7), (6, 4, 5, 7), (7, 6, 4, 3),
             (8, 6, 4, 3), (9, 2, 4, 8), (3, 9, 4, 9), (4, 9, 4, 9), (7, 9, 5, 10), (8, 9, 5, 10), (3, 2, 4, 11), (4, 2, 4, 11),
             (7, 2, 4, 12), (8, 2, 4, 12), (7, 3, 5, 0), (8, 3, 5, 0), (7, 4, 5, 0), (8, 4, 5, 0)]
EXG_F = [(14, 6, 0), (12, 12, 0), (54, 30, 0), (0, 0, 3), (14, 6, 3), (26, 18, 0), (48, 24, 0), (14, 6, -3), (42, 18, 0), (12, 12, 3),
         (26, 18, 3), (54, 30, 3), (48, 24, 3)]
COMM_F10 = {(0, 1): {0, 1, 3, 4, 5, 6}, (5, 6): {0, 1, 2, 4, 5, 6}, (3, 4): {0, 1, 4, 5, 6}, (7, 8): {0, 1, 4, 5, 6}}
TIEA_F10 = {(0, 1): (2, "kC"), (3, 4): (2, "kCT"), (5, 6): (3, "kD"), (7, 8): (3, "kDT")}

CONFIGS = {
    "PMF6": dict(
        keys=KEYS,
        ex={"PFcP": EXC, "PFcM": EXC, "PFf": V(5), "PFcTPM": EXCT, "PFcTMP": EXCT, "PFdP": V(5), "PFdM": V(5), "PFdTPM": EXFT6,
            "PFdTMP": EXFT6, "PFeR": V(6)},
        ey={"PFcP": V(6), "PFcM": V(6), "PFf": V(6), "PFcTPM": EYT6, "PFcTMP": EYT6, "PFdP": EYD, "PFdM": EYD, "PFdTPM": EYDT,
            "PFdTMP": EYDT, "PFeR": V(7)},
        menus={"PFcP": MENU13, "PFcM": MENU13, "PFcTPM": MENU13, "PFcTMP": MENU13},
        rows={**{k: "NPRLF1.KF6X.F%s6" % k for k in KEYS[:9]}, "PFeR": "NPRLF1.KF6E.FPFeR6"},
        kk={"PFeR": 4}, kw={"PFdP": 2, "PFdM": 2, "PFdTPM": 2, "PFdTMP": 2},
        table="NPRLF1.KF6E.kfF10", recok="NPRL1.PS6K.RecOKS6k", phase=False, tiesg=TIES_F10G, exg=EXG_F, comm=COMM_F10, tieA=TIEA_F10,
        tieT="NPRLF1.TF6.tieF10g", commL="NPRLF1.TF6.commF10", tieAL="NPRLF1.TF6.tieAF10", imp="NPRLF1.PieceF6V1",
        ctor="NPRLF1.PF6.pieceF6a", urow="NPAL1.UT.rowF2 true false", near=False, ukey="PFcP",
        lab=(1, -1), rowflags=(True, False), k4imp="NPRLF1.KTE4", k4kc="NPRLF1.KTE4.kcheckT_of_TF", k4pt="NPRLF1.KTE4.posT_of_TF",
        core="D3ASM1.Core.LeadCoreSU 1"),
    "MPF6": dict(
        keys=KEYS,
        ex={"PFcP": EXC, "PFcM": EXC, "PFf": V(5), "PFcTPM": EXCT, "PFcTMP": EXCT, "PFdP": V(5), "PFdM": V(5), "PFdTPM": EXFT6,
            "PFdTMP": EXFT6, "PFeR": V(6)},
        ey={"PFcP": V(6), "PFcM": V(6), "PFf": V(6), "PFcTPM": EYT6, "PFcTMP": EYT6, "PFdP": EYD_MP, "PFdM": EYD_MP, "PFdTPM": EYDT_MP,
            "PFdTMP": EYDT_MP, "PFeR": V(7)},
        menus={"PFcP": MENU13, "PFcM": MENU13, "PFcTPM": MENU13, "PFcTMP": MENU13},
        rows={**{k: "NPRLMP1.KF6XM.F%s6" % k for k in KEYS[:9]}, "PFeR": "NPRLMP1.KF6EM.FPFeR6"},
        kk={"PFeR": 4}, kw={"PFdP": 2, "PFdM": 2, "PFdTPM": 2, "PFdTMP": 2},
        table="NPRLMP1.KF6EM.kfF10", recok="NPRL1.PS6K.RecOKS6k", phase=True, tiesg=TIES_F10G, exg=EXG_F, comm=COMM_F10, tieA=TIEA_F10,
        tieT="NPRLMP1.TF6M.tieF10g", commL="NPRLMP1.TF6M.commF10", tieAL="NPRLMP1.TF6M.tieAF10", imp="NPRLMP1.PieceF6MV1",
        ctor="NPRLMP1.PF6M.pieceF6a", urow="NPAL1.UT.rowF2 false true", near=False, ukey="PFcP",
        lab=(-1, 1), rowflags=(False, True), k4imp="NPRLMP1.KTEM4", k4kc="NPRLMP1.KTEM4.kcheckT_of_TF", k4pt="NPRLMP1.KTEM4.posT_of_TF",
        core="CHTail.LC.LeadCoreS 1"),
}
CONFIGS["PMF6ST"] = dict(CONFIGS["PMF6"], recok="NPRLF1.PF6ST.RecOKS6ST", imp="NPRLF1.PieceF6STV1",
                         ctor="NPRLF1.PF6ST.pieceF6ST", st=True)
CONFIGS["MPF6ST"] = dict(CONFIGS["MPF6"], recok="NPRLMP1.PF6STM.RecOKS6ST", imp="NPRLMP1.PieceF6STMV1", ctor="NPRLMP1.PF6STM.pieceF6ST", st=True)


def cmF(cfg, a, b, c):
    s = cfg["comm"].get((a, b)) or cfg["comm"].get((b, a))
    return s is not None and c in s


def pairOK_f(cfg, D, E, same, a, b):
    if not ((same and E3.disjA(D, E)) or any(cmF(cfg, a, b, c) and E3.sepRect(D, E, c, False) for c in range(7))):
        return False
    return (same and E3.disjA(D, E3.flipK(E))) or any(cmF(cfg, a, b, c) and E3.sepRect(D, E, c, E3.SG[c]) for c in range(7))


def ePh6Tk(k, s, cR, cI, vR, vI, pT, a):
    esi = ('cst', 0, SC) if s else ('cst', 0, -SC)
    cen = ('add', ('cst', cR, cI), ('mul', ('cst', vR, vI), ('sub', ES6, ('cst', pT, 0))))
    d = ('sub', ('mul', V(k), ('add', ES6, esi)), ('mul', cen, ('sub', ES6, esi)))
    return ('sub', ('mul', ('cst', a, 0), ('add', ('mul', ES6, ES6), ('cst', SC, 0))), ('mul', d, ('conj', d)))


def eSr(m):
    v12 = ('mul', V(1), V(1))
    return ('mul', v12, V(0)) if m == 1 else ('mul', v12, ('mul', V(0), ('mul', V(0), V(0))))


def ePh6STk(k, m, s, cR, cI, vSR, vSI, pS, vTR, vTI, pT, a):
    esi = ('cst', 0, SC) if s else ('cst', 0, -SC)
    esr = eSr(m)
    cen = ('add', ('add', ('cst', cR, cI), ('mul', ('cst', vSR, vSI), ('sub', esr, ('cst', pS, 0)))),
           ('mul', ('cst', vTR, vTI), ('sub', ES6, ('cst', pT, 0))))
    d = ('sub', ('mul', V(k), ('add', ES6, esi)), ('mul', cen, ('sub', ES6, esi)))
    return ('sub', ('mul', ('cst', a, 0), ('add', ('mul', ES6, ES6), ('cst', SC, 0))), ('mul', d, ('conj', d)))


def phv(s, T):
    si = 1 if s else -1
    return complex(T, si) / complex(T, -si)


def good(r):
    if "good" in r:
        return bool(r["good"])
    return bool(r.get("ok")) and r.get("kill") is not None and bool(r.get("nzx", True)) and bool(r.get("nzy", True))


def intern(node, H):
    op = node[0]
    if op in ('cst', 'var'):
        key = node
    elif op in ('neg', 'conj'):
        key = (op, id(node[1]))
    else:
        key = (op, id(node[1]), id(node[2]))
    got = H.get(key)
    if got is not None:
        return got[0]
    H[key] = (node, )
    return node


def shiftT(e, H, memo):
    k = id(e)
    if k in memo:
        return memo[k]
    op = e[0]
    if op == 'cst':
        r = intern(e, H)
    elif op == 'var':
        r = intern(('var', e[1] if e[1] < 3 else e[1] + 1), H)
    elif op in ('neg', 'conj'):
        r = intern((op, shiftT(e[1], H, memo)), H)
    else:
        r = intern((op, shiftT(e[1], H, memo), shiftT(e[2], H, memo)), H)
    memo[k] = r
    return r


def qchkN(n, cen, wid, L, H):
    return all(F(cen[t] - wid[t]) <= L[t] * SC and H[t] * SC <= F(cen[t] + wid[t]) for t in range(n))
