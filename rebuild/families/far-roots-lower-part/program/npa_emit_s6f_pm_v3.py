"""Writer of the order-2 cells (form R): T is the sixth power of the third parameter, U has a centre that is linear in two parameters."""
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
        ctor="NPRLF1.PF6.pieceF6a", urow="NPAL1.UT.rowF2 true false", near=False, ukey="PFcP", st=False),
}
CONFIGS["PMF6ST"] = dict(CONFIGS["PMF6"], recok="NPRLF1.PF6ST.RecOKS6ST", imp="NPRLF1.PieceF6STV1",
                         ctor="NPRLF1.PF6ST.pieceF6ST", st=True)
CONFIGS["PMF6STa0"] = dict(CONFIGS["PMF6ST"], imp="NPRLF2.PieceF6STW0V1", ctor="NPRLF2.PF6STW0.pieceF6STa0", w0zero=True)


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


def main():
    sys.set_int_max_str_digits(0)
    cfg = CONFIGS[sys.argv[1]]
    gp, grp, ra, rb, rr = sys.argv[2:7]
    w0, w1, q0, q1, s0, s1 = (F(x) for x in sys.argv[7:13])
    assert (0 <= w0 if cfg.get("w0zero") else 0 < w0) and w0 <= w1 and 0 < q0 <= q1 and 0 < s0 <= s1, (w0, w1, q0, q1, s0, s1)
    outdir, mod = sys.argv[13], sys.argv[14]
    nper = int(sys.argv[15]) if len(sys.argv) > 15 else 30
    rfac = float(sys.argv[16]) if len(sys.argv) > 16 else 1.5
    rmin = float(sys.argv[17]) if len(sys.argv) > 17 else 0.02
    assert rmin >= 0.02, ("radius below .02", rmin)
    KEYS = cfg["keys"]
    TR, TRR = json.load(open(gp)), json.load(open(grp))
    H = {}
    menus = {key: cfg["menus"].get(key, MENU8) for key in KEYS}
    kills = {}
    for key in KEYS:
        src = TRR["kinds"]["PFe"] if key == "PFeR" else TR["kinds"][key]
        kills[key] = {kid: C.load(t, H) for kid, t in src["kills"].items()}
        assert all(k in kills[key] for k in menus[key]), ("generator json lacks the Lean menu", key, sorted(kills[key]))
    memo = {}
    rowsE = [C.load(t, H) for t in TR["kinds"]["PFe"]["rows"]]
    rowsR = [C.load(t, H) for t in TRR["kinds"]["PFe"]["rows"]]
    for r in range(6):
        assert shiftT(rowsE[r], H, memo) is rowsR[r], ("PFeR row != shiftCE PFe row", r)
    killsE = {kid: C.load(t, H) for kid, t in TR["kinds"]["PFe"]["kills"].items()}
    for kid in MENU8:
        assert shiftT(killsE[kid], H, memo) is kills["PFeR"][kid], ("PFeR kill != shiftCE PFe kill", kid)
    recs = []
    for path in (ra, rb, rr):
        for l in open(path):
            if l.strip():
                r = json.loads(l)
                if r["key"] == "PFe" and r.get("k") == 4:
                    r["key"] = "PFeR"
                if good(r) and r["key"] in KEYS:
                    recs.append(r)
    recs.sort(key=lambda r: (KEYS.index(r["key"]), r["idx"]))
    cnt = {key: sum(1 for r in recs if r["key"] == key) for key in KEYS}
    rep = {"mod": mod, "config": sys.argv[1], "box": [str(x) for x in (w0, w1, q0, q1, s0, s1)], "counts": cnt, "n": len(recs),
           "version": "s6fv1"}
    assert len(recs) == 120, rep
    fam = {}
    for r in recs:
        key = r["key"]
        kk = cfg["kk"].get(key, 3)
        assert r["k"] == kk and r["n"] == 7, ("record shape", key, r["idx"], r["k"], r["n"])
        pk = (tuple(r["pc"]), tuple(r["h"]))
        fam.setdefault(key, pk)
        assert fam[key] == pk, ("record box differs within key", key)
        best = None
        for i, kid in enumerate(menus[key]):
            ok, m = G.posT(r, kills[key][kid])
            if ok and (best is None or m > best[1]):
                best = (i, m)
        assert best is not None, ("no kill in the Lean menu", key, r["idx"])
        r["_kc"], r["_kmg"] = best
        assert G.nzE(r, cfg["ex"][key]) and G.nzE(r, cfg["ey"][key]), ("nz (Lean ex / ey mirror)", key, r["idx"])
    for key in KEYS:
        if key in fam:
            continue
        kw = cfg["kw"].get(key, 6)
        kk = cfg["kk"].get(key, 3)
        L = [w0 ** kw, q0 ** 3, s0, (1 / q1 ** 3) ** 4][:kk]
        Hh = [w1 ** kw, q1 ** 3, s1, (1 / q0 ** 3) ** 4][:kk]
        pcs, hs = [], []
        for a, b in zip(L, Hh):
            c = ((a + b) * SC) // 2
            cf = F(c, SC)
            wd = max(cf - a, b - cf)
            hs.append(-((-wd.numerator * SC) // wd.denominator) + 1)
            pcs.append(int(c))
        fam[key] = (tuple(pcs), tuple(hs))
        rep.setdefault("synthetic_keys", []).append(key)
    for key in KEYS:
        kw = cfg["kw"].get(key, 6)
        kk = cfg["kk"].get(key, 3)
        L = [w0 ** kw, q0 ** 3, s0, (1 / q1 ** 3) ** 4]
        Hh = [w1 ** kw, q1 ** 3, s1, (1 / q0 ** 3) ** 4]
        assert qchkN(kk, fam[key][0], fam[key][1], L, Hh), ("key box misses the piece box (qchkN)", key)
    near = cfg["near"]
    lo = [q0 ** 6 * w0 ** 6, 1 / q1 ** 6, s0 ** 6]
    hi = [q1 ** 6 * w1 ** 6, 1 / q0 ** 6, s1 ** 6]
    pc = [((a + b) * SC) // 2 for a, b in zip(lo, hi)]
    h = []
    for t in range(3):
        c = F(pc[t], SC)
        wdt = max(c - lo[t], hi[t] - c)
        h.append(-((-wdt.numerator * SC) // wdt.denominator))
    sm, rm, Tm = [pc[t] / SC for t in range(3)]
    ph = cfg["phase"]
    r0 = next(r for r in recs if r["key"] == cfg["ukey"])
    W = complex(r0["cR"][0], r0["cI"][0]) / SC * phv(ph, (r0["pc"][2] / SC) ** 6)
    for _ in range(80):
        f, df = UTB.poly_val(near, sm, rm, Tm, W, 1, -1)
        dW = -f / df
        W += dW
        if abs(dW) < 1e-18 * max(1, abs(W)):
            break
    f, df = UTB.poly_val(near, sm, rm, Tm, W, 1, -1)
    g = 1 / df
    cRU, cIU = int(round(W.real * SC)), int(round(W.imag * SC))
    st_mode = cfg.get("st", False)
    if st_mode:
        dS = 1e-6 * max(sm, 1e-12)
        fsp, _ = UTB.poly_val(near, sm + dS, rm, Tm, W, 1, -1)
        fsm, _ = UTB.poly_val(near, sm - dS, rm, Tm, W, 1, -1)
        vS = -((fsp - fsm) / (2 * dS)) / df
        vSRU, vSIU = int(round(vS.real * SC)), int(round(vS.imag * SC))
    else:
        vS = 0j
        vSRU, vSIU = 0, 0
    dT = 1e-6 * max(Tm, 1e-12)
    fp, _ = UTB.poly_val(near, sm, rm, Tm + dT, W, 1, -1)
    fm, _ = UTB.poly_val(near, sm, rm, Tm - dT, W, 1, -1)
    vW = -((fp - fm) / (2 * dT)) / df
    vRU, vIU = int(round(vW.real * SC)), int(round(vW.imag * SC))
    spread = 0.0
    for r in recs:
        z0 = complex(r["cR"][0], r["cI"][0]) / SC
        scr = r["pc"][2] / SC
        kw = cfg["kw"].get(r["key"], 6)
        s_r = ((r["pc"][1] / SC) ** 2) * ((r["pc"][0] / SC) ** (1 if kw == 6 else 3))
        rad = (GA.arad(E3.aff(r, 0, False), r["h"]) + GA.arad(E3.aff(r, 0, True), r["h"])) / SC
        spread = max(spread, abs(z0 * phv(ph, scr ** 6) - (W + vS * (s_r - sm) + vW * (scr ** 6 - Tm))) + rad)
    R = max(spread * rfac, rmin, 1e-12)
    U = None
    for it in range(40):
        Rr = int(R * SC)
        aU = (Rr * Rr) // SC
        D = dict(k=3, n=1, F=[UTB.rowN2(True, False) if near else UTB.rowF2(True, False)], pc=pc, h=h, cR=[cRU], cI=[cIU],
                 V=[[vSRU, 0, vRU], [vSIU, 0, vIU]], rR=[Rr], rI=[Rr],
                 Y=[[int(round(g.real * SC)), int(round(-g.imag * SC))], [int(round(g.imag * SC)), int(round(g.real * SC))]])
        if st_mode:
            ph_ok = all(G.posT(r, ePh6STk(r["k"], 1 if cfg["kw"].get(r["key"], 6) == 6 else 3, ph, cRU, cIU, vSRU, vSIU, pc[0], vRU, vIU, pc[2], aU))[0] for r in recs)
        else:
            ph_ok = all(G.posT(r, ePh6Tk(r["k"], ph, cRU, cIU, vRU, vIU, pc[2], aU))[0] for r in recs)
        if ph_ok:
            okU, worstU, _ = GA.kcheckA(D)
            rep.setdefault("utry", []).append([R, bool(okU), worstU])
            if okU:
                U = D
                break
        R *= 1.25
    assert U is not None, ("no radius passes the phase tests + U kcheckA", rep.get("utry"))
    rep["U"] = {"W": [W.real, W.imag], "dWdS": [vS.real, vS.imag], "dWdT": [vW.real, vW.imag], "R": R, "aU": aU, "pc": pc, "h": h, "spread": spread}
    MG = [E3.zbound(w0, w1, a) * E3.zbound(q0, q1, b) * E3.zbound(s0, s1, c) for (a, b, c) in cfg["exg"]]
    LNG, LDG = [m.numerator for m in MG], [m.denominator for m in MG]
    TT = {}
    for (sk, bk, c, gi) in cfg["tiesg"]:
        TT[(sk, bk)] = ((c, c, True), gi)
        TT[(bk, sk)] = ((c, c, False), gi)
    KAPS = {"kC": int(F(2 * SC) / (q1 ** 12 * w1 ** 12)), "kCT": int(F(2 * SC) / (q1 ** 12 * w1 ** 12 * s1 ** 6)),
            "kD": int(F(2 * SC) / (q1 ** 12 * w1 ** 28)), "kDT": int(F(2 * SC) / (q1 ** 12 * w1 ** 28 * s1 ** 6))}
    TA = {}
    for (x, y), (c, kn) in cfg["tieA"].items():
        TA[(x, y)] = (c, KAPS[kn])
        TA[(y, x)] = (c, KAPS[kn])
    tags = [KEYS.index(r["key"]) for r in recs]
    bad, nmag, nadd, ncomm = [], 0, 0, 0
    for i in range(120):
        for j in range(i + 1, 120):
            a, b = tags[i], tags[j]
            ok = pairOK_f(cfg, recs[i], recs[j], a == b, a, b)
            ncomm += ok and a != b
            if not ok and (a, b) in TT:
                t, gi = TT[(a, b)]
                ok = E3.magPair(t, recs[i], recs[j], LNG[gi], LDG[gi])
                nmag += ok
            if not ok and (a, b) in TA:
                c, kap = TA[(a, b)]
                ok = E3.maxabsQ(recs[i], c) + E3.maxabsQ(recs[j], c) < kap
                nadd += ok
            if not ok:
                bad.append([i, j, recs[i]["key"], recs[j]["key"]])
    if bad:
        raise SystemExit("PAIRS FAIL %d (sample %s)" % (len(bad), bad[:5]))
    base = os.path.join(outdir, *mod.split("."))
    os.makedirs(base, exist_ok=True)
    nk = len(KEYS)
    pcT = [list(fam[key][0]) for key in KEYS]
    hT = [list(fam[key][1]) for key in KEYS]
    L = ["import %s" % cfg["imp"], "", HDR, "/-! # %s.UD (npaRLF1 npa_emit_s6f_v1 %s): the T-affine far U tube and parameter boxes -/" % (mod, sys.argv[1]), "",
         "namespace %s" % mod, "", "open HA1.GK L8B.F1.Iv", "",
         "noncomputable def U : KDataA where", "  k := 3", "  n := 1", "  F := fun _ => %s" % cfg["urow"],
         "  pc := fun t => (%s).getD t 0" % li(pc), "  h := fun t => (%s).getD t 0" % li(h),
         "  cR := fun j => (%s).getD j 0" % li([cRU]), "  cI := fun j => (%s).getD j 0" % li([cIU]),
         "  V := fun a t => ((%s).getD a []).getD t 0" % li2([[vSRU, 0, vRU], [vSIU, 0, vIU]]),
         "  rR := fun j => (%s).getD j 0" % li([U["rR"][0]]), "  rI := fun j => (%s).getD j 0" % li([U["rI"][0]]),
         "  Y := fun a c => ((%s).getD a []).getD c 0" % li2(U["Y"]), "",
         "theorem U_ok : U.kcheckA = true := by decide +kernel", "", "noncomputable def aU : Int := %d" % aU, "",
         "noncomputable def cenK : Fin %d → Nat → Int := fun a t => ((%s : List (List Int)).getD a.val []).getD t 0" % (nk, li2(pcT)),
         "noncomputable def widK : Fin %d → Nat → Int := fun a t => ((%s : List (List Int)).getD a.val []).getD t 0" % (nk, li2(hT)), "",
         "end %s" % mod, ""]
    open(os.path.join(base, "UD.lean"), "w").write("\n".join(L))
    nmod = (120 + nper - 1) // nper
    ph_lean = "true" if ph else "false"
    for m in range(nmod):
        L = ["import %s.UD" % mod, "import NPAL1.FastKrawTV2", "import NPRLF1.KTE4", "import NPAL1.PackV1", "", HDR,
             "/-! # %s.R%d (npaRLF1 npa_emit_s6f_v1): tube records %d .. %d -/" % (mod, m, m * nper, min(120, (m + 1) * nper) - 1), "",
             "namespace %s" % mod, "", "noncomputable section", "", "open HA1.GK L8B.F1.Iv HA1.GK.TM2", ""]
        for i in range(m * nper, min(120, (m + 1) * nper)):
            r = recs[i]
            k = r["k"]
            mk = menus[r["key"]]
            KC, PT = ("NPAL1.FK2.kcheckT_of_TF2", "NPAL1.FK2.posT_of_TF2") if k == 3 else ("NPRLF1.KTE4.kcheckT_of_TF", "NPRLF1.KTE4.posT_of_TF")
            assert k in (3, 4), ("no fast checker for k", k)
            recok_hdr = ("%s U aU cenK widK %d %d T%d" % (cfg["recok"], tags[i], r["_kc"], i)) if st_mode else ("%s %s %s U aU cenK widK %d %d T%d" % (cfg["recok"], cfg["table"], ph_lean, tags[i], r["_kc"], i))
            L += ["/-- record %d: key %s, seed %d, kill %s (index %d, margin %.3g) -/" % (i, r["key"], r["idx"], mk[r["_kc"]], r["_kc"], r["_kmg"]),
                  "noncomputable def T%d : KDataT where" % i, "  k := %d" % k, "  n := %d" % r["n"], "  F := %s" % cfg["rows"][r["key"]],
                  "  pc := fun t => %s" % p1(r["pc"], "t"), "  h := fun t => %s" % p1(r["h"], "t"),
                  "  cR := fun j => %s" % p1(r["cR"], "j"), "  cI := fun j => %s" % p1(r["cI"], "j"),
                  "  V := fun a t => %s" % p2([row[:k] for row in r["V"]], "a", "t"),
                  "  rR := fun j => %s" % p1(r["rR"], "j"), "  rI := fun j => %s" % p1(r["rI"], "j"),
                  "  Y := fun a c => %s" % p2(r["Y"], "a", "c"),
                  "  Y1 := fun t a c => %s" % p3(r["Y1"], "t", "a", "c"), "",
                  "theorem ok%d : %s :=" % (i, recok_hdr),
                  "  ⟨%s _ (by decide +kernel), by decide +kernel, rfl, fun _ _ => rfl," % KC,
                  "   ⟨by decide +kernel, by decide +kernel⟩, %s _ _ (by decide +kernel)," % PT,
                  "   %s _ _ (by decide +kernel)⟩" % PT, ""]
        L += ["end", "", "end %s" % mod, ""]
        open(os.path.join(base, "R%d.lean" % m), "w").write("\n".join(L))
    L = ["\n".join("import %s.R%d" % (mod, m) for m in range(nmod)), "", HDR,
         "/-! # %s.Piece (npaRLF1 npa_emit_s6f_v1 %s): w [%s, %s], q [%s, %s], s [%s, %s] (T = s^6) -/" % (mod, sys.argv[1], w0, w1, q0, q1, s0, s1), "",
         "namespace %s" % mod, "", "open HA1.GK L8B.F1.Iv HA1.GK.TM2 HRA1.RA NPAL1.RAG NPAL1.FNR", "",
         "noncomputable def TL : List KDataT := [%s]" % ", ".join("T%d" % i for i in range(120)),
         "noncomputable def tagL : List (Fin %d) := [%s]" % (nk, ", ".join(str(t) for t in tags)),
         "noncomputable def kcL : List Nat := [%s]" % ", ".join(str(r["_kc"]) for r in recs),
         "noncomputable def T : Fin 120 → KDataT := fun i => TL.getD i.val T0",
         "noncomputable def tag : Fin 120 → Fin %d := fun i => tagL.getD i.val 0" % nk,
         "noncomputable def kc : Fin 120 → Nat := fun i => kcL.getD i.val 0", "",
         ("theorem okAll : ∀ i : Fin 120, %s U aU cenK widK (tag i) (kc i) (T i) := fun i =>" % cfg["recok"] if st_mode else
          "theorem okAll : ∀ i : Fin 120, %s %s %s U aU cenK widK (tag i) (kc i) (T i) := fun i =>" % (cfg["recok"], cfg["table"], ph_lean)),
         "  match i with"]
    L += ["  | ⟨%d, _⟩ => ok%d" % (i, i) for i in range(120)]
    L += ["  | ⟨n + 120, h⟩ => absurd h (by omega)", ""]
    kapsL = "%d %d %d %d" % (KAPS["kC"], KAPS["kCT"], KAPS["kD"], KAPS["kDT"])
    L += ["noncomputable def LNg : Nat → Int := fun g => (%s : List Int).getD g 0" % li(LNG),
          "noncomputable def LDg : Nat → Int := fun g => (%s : List Int).getD g 0" % li(LDG), "",
          "noncomputable def check (i j : Nat) : Bool :=",
          "  pairOK (TL.getD i T0).toKDataA (TL.getD j T0).toKDataA (decide (tagL.getD i 0 = tagL.getD j 0))",
          "      (%s (tagL.getD i 0) (tagL.getD j 0)) 7 GBC146C1.NPAK.sgC ||" % cfg["commL"],
          "    magPair (%s LNg LDg (tagL.getD i 0) (tagL.getD j 0)) (TL.getD i T0).toKDataA (TL.getD j T0).toKDataA ||" % cfg["tieT"],
          "    addPair (%s %s (tagL.getD i 0) (tagL.getD j 0)) (TL.getD i T0).toKDataA (TL.getD j T0).toKDataA" % (cfg["tieAL"], kapsL), ""]
    L += ["theorem pairsOK : pairsB 120 check = true := by decide +kernel", "",
          "/-- **the piece** -/",
          "noncomputable def piece : RGK1.D3G.PieceC (D3ASM1.Core.LeadCoreSU 1) :=",
          "  %s %s %s %s %s %s %s (by decide +kernel) %s cenK widK (by decide +kernel)" % (
              cfg["ctor"], *(qlean(x) for x in (w0, w1, q0, q1, s0, s1)), "(by norm_num)" if cfg.get("w0zero") else "(by norm_num) (by norm_num)"),
          "    U (by decide +kernel) U_ok (by decide +kernel) rfl rfl aU (by decide) rfl (by decide +kernel)",
          "    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) LNg LDg (by decide) (by decide +kernel)",
          "    %s (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)" % kapsL,
          "    120 tag kc T okAll (pairs_of_pairsB 120 check pairsOK) (by norm_num)", "",
          "end %s" % mod, "", "#print axioms %s.piece" % mod, ""]
    open(os.path.join(base, "Piece.lean"), "w").write("\n".join(L))
    rep["modules"] = ["%s.UD" % mod] + ["%s.R%d" % (mod, m) for m in range(nmod)] + ["%s.Piece" % mod]
    rep["LN_LD"] = [[str(x) for x in LNG], [str(x) for x in LDG]]
    rep["KAPS"] = KAPS
    json.dump(rep, open(os.path.join(outdir, "emit_%s.json" % mod.split(".")[-1]), "w"), indent=1)
    print("EMITTED %s (s6fv1 %s): U R %.3g vW %.3g%+.3gi aU %d, pairs ok (comm %d, mag %d, add %d), modules %s" % (
        mod, sys.argv[1], R, vW.real, vW.imag, aU, ncomm, nmag, nadd, rep["modules"]))


if __name__ == '__main__':
    main()
