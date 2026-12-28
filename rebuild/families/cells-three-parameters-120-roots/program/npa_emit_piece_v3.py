#!/usr/bin/env python3
"""npa_emit_piece_v3.py: Lean text of numbers, trees and records, and the table of exponents for the comparison of moduli (loaded as a module).
Its own mode writes files of another family, which this folder does not use."""
import os, sys, json, math
from fractions import Fraction as F
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "ext"))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
os.environ.setdefault("OMP_NUM_THREADS", "1")
import gk_aa_v1 as GA
import npa_ce_v1 as C
import npa_tm2_gen_v1 as G
import npa_utube_v1 as UTB

SC = GA.SC
KEYS = ["PNa", "PNb", "PNeP", "PNeM", "PNf"]
MENU8 = ["T2p", "T2m", "T3rep", "T3rem", "T3ab", "S", "TKp", "TKm"]
MENU6 = MENU8[:6]
SG = [False, False, False, False, True, True, True]   # GBC146C1.NPAK.sgC = slots 4, 5, 6
EXQ = [(48, 24), (42, 24), (28, 16), (6, 0), (20, 8), (14, 8)]


def iabs(a):
    return a if a >= 0 else -a


def aff(D, j, im):
    """the affine form (c, l, e) of unknown j (real or imaginary part) of a KDataA-like dict"""
    n, k = D["n"], D["k"]
    if im:
        return (D["cI"][j], list(D["V"][n + j][:k]), D["rI"][j])
    return (D["cR"][j], list(D["V"][j][:k]), D["rR"][j])


def sepA(h, a, b):
    return GA.arad(GA.asub(a, b), h) < iabs(a[0] - b[0])


def disjA(D, E):
    h = D["h"]
    return any(sepA(h, aff(D, j, False), aff(E, j, False)) or sepA(h, aff(D, j, True), aff(E, j, True)) for j in range(D["n"]))


def flipK(E):
    n = E["n"]
    F2 = dict(E)
    F2["cR"] = [-E["cR"][j] if SG[j] else E["cR"][j] for j in range(n)]
    F2["cI"] = [-E["cI"][j] if SG[j] else E["cI"][j] for j in range(n)]
    F2["V"] = [([-x for x in E["V"][a]] if SG[a if a < n else a - n] else list(E["V"][a])) for a in range(2 * n)]
    return F2


def sepRect(D, E, c, neg):
    hD, hE = D["h"], E["h"]
    aR, bR = aff(D, c, False), aff(E, c, False)
    aI, bI = aff(D, c, True), aff(E, c, True)
    eR = -E["cR"][c] if neg else E["cR"][c]
    eI = -E["cI"][c] if neg else E["cI"][c]
    return (GA.arad(aR, hD) + GA.arad(bR, hE) < iabs(D["cR"][c] - eR)) or (GA.arad(aI, hD) + GA.arad(bI, hE) < iabs(D["cI"][c] - eI))


def commQ(a, b, c):
    return ((a == 2 and b == 3) or (a == 3 and b == 2)) and 3 <= c <= 6


def pairOK(D, E, same, a, b, N=7):
    p1 = (same and disjA(D, E)) or any(commQ(a, b, c) and sepRect(D, E, c, False) for c in range(N))
    if not p1:
        return False
    return (same and disjA(D, flipK(E))) or any(commQ(a, b, c) and sepRect(D, E, c, SG[c]) for c in range(N))


def maxabsQ(D, c):
    h = D["h"]
    return (iabs(D["cR"][c]) + GA.arad(aff(D, c, False), h)) + (iabs(D["cI"][c]) + GA.arad(aff(D, c, True), h))


def minabsQ(D, c):
    h = D["h"]
    return max(iabs(D["cR"][c]) - GA.arad(aff(D, c, False), h), iabs(D["cI"][c]) - GA.arad(aff(D, c, True), h))


def magOK(D, E, c, c2, ln, ld):
    return 0 <= ln and 0 < ld and ln * maxabsQ(D, c) < ld * minabsQ(E, c2)


def tieQ(a, b):
    """NPAL1.FNR.tieQ: (c, c', rev) or None"""
    T = {(0, 1): (6, True), (1, 0): (6, False), (0, 2): (6, True), (2, 0): (6, False), (0, 3): (6, True), (3, 0): (6, False),
         (0, 4): (6, True), (4, 0): (6, False), (2, 1): (4, True), (1, 2): (4, False), (3, 1): (4, True), (1, 3): (4, False),
         (4, 1): (6, True), (1, 4): (6, False), (4, 2): (6, True), (2, 4): (6, False), (4, 3): (6, True), (3, 4): (6, False)}
    t = T.get((a, b))
    return None if t is None else (t[0], t[0], t[1])


def magPair(t, D, E, ln, ld):
    if t is None:
        return False
    c, c2, rev = t
    return magOK(E, D, c2, c, ln, ld) if rev else magOK(D, E, c, c2, ln, ld)


def addPair(a, b, D, E, kap):
    """NPAL1.FNR.tieAQ + NPAL1.RAG.addPair: PNeP (2) / PNeM (3) slot 2, both orders"""
    if (a, b) not in ((2, 3), (3, 2)):
        return False
    return maxabsQ(D, 2) + maxabsQ(E, 2) < kap


def zbound(lo, hi, a):
    return hi ** a if a >= 0 else F(1) / (lo ** (-a))


# ---------------- the t-base phase test ePh3 (NPAL1.FNR.ePh3 true cR cI a) ----------------

ET3 = ('mul', ('var', 2), ('mul', ('var', 2), ('var', 2)))
ESI = ('cst', 0, SC)


def ePh3(cR, cI, a):
    d = ('sub', ('mul', ('var', 3), ('add', ET3, ESI)), ('mul', ('cst', cR, cI), ('sub', ET3, ESI)))
    return ('sub', ('mul', ('cst', a, 0), ('add', ('mul', ET3, ET3), ('cst', SC, 0))), ('mul', d, ('conj', d)))


# ---------------- Lean emission helpers ----------------

def li(xs):
    return "[" + ", ".join("(%d)" % int(x) for x in xs) + "]"


def li2(xss):
    return "[" + ", ".join(li(r) for r in xss) + "]"


def li3(xsss):
    return "[" + ", ".join(li2(m) for m in xsss) + "]"


def zc(x):
    x = int(x)
    return 2 * abs(x) + (1 if x < 0 else 0)


def pw(flat):
    return max([1] + [zc(x).bit_length() for x in flat])


def pkn(flat, w):
    n = 0
    for i, x in enumerate(flat):
        n |= zc(x) << (w * i)
    return n


def p1(xs, v):
    w = pw(xs)
    return "(NPAL1.Pack.decI %d %d %d).getD %s 0" % (w, len(xs), pkn(xs, w), v)


def p2(xss, v1, v2):
    cols = len(xss[0]) if xss else 0
    assert all(len(r) == cols for r in xss), "ragged 2-D table"
    flat = [x for r in xss for x in r]
    w = pw(flat)
    return "((NPAL1.Pack.decI2 %d %d %d %d).getD %s []).getD %s 0" % (w, cols, len(xss), pkn(flat, w), v1, v2)


def p3(xsss, v1, v2, v3):
    rows = len(xsss[0]) if xsss else 0
    cols = len(xsss[0][0]) if rows else 0
    assert all(len(m) == rows and all(len(r) == cols for r in m) for m in xsss), "ragged 3-D table"
    flat = [x for m in xsss for r in m for x in r]
    w = pw(flat)
    return "(((NPAL1.Pack.decI3 %d %d %d %d %d).getD %s []).getD %s []).getD %s 0" % (w, rows, cols, len(xsss), pkn(flat, w), v1, v2, v3)


def qlean(q):
    q = F(q)
    return "(%d / %d : ℚ)" % (q.numerator, q.denominator) if q.denominator != 1 else "(%d : ℚ)" % q.numerator


HDR = """set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false
"""


def main():
    sys.set_int_max_str_digits(0)
    tp, ra, rb = sys.argv[1], sys.argv[2], sys.argv[3]
    w1, q0, q1, t0, t1 = (F(x) for x in sys.argv[4:9])
    outdir, mod = sys.argv[9], sys.argv[10]
    nper = int(sys.argv[11]) if len(sys.argv) > 11 else 30
    rfac = float(sys.argv[12]) if len(sys.argv) > 12 else 1.5
    TR = json.load(open(tp))
    H = {}
    kills = {key: {kid: C.load(t, H) for kid, t in TR["kinds"][key]["kills"].items()} for key in KEYS}
    exs = {key: C.load(TR["kinds"][key]["ex"], H) for key in KEYS}
    eys = {key: C.load(TR["kinds"][key]["ey"], H) for key in KEYS}
    recs = []
    for path in (ra, rb):
        for l in open(path):
            if l.strip():
                r = json.loads(l)
                if r.get("good"):
                    recs.append(r)
    recs.sort(key=lambda r: (KEYS.index(r["key"]), r["idx"]))
    cnt = {key: sum(1 for r in recs if r["key"] == key) for key in KEYS}
    rep = {"mod": mod, "box": [str(x) for x in (w1, q0, q1, t0, t1)], "counts": cnt, "n": len(recs)}
    assert len(recs) == 120, rep
    # family boxes (cenK / widK) and the per-record kill inside the key's Lean menu
    fam = {}
    for r in recs:
        key = r["key"]
        pk = (tuple(r["pc"]), tuple(r["h"]))
        fam.setdefault(key, pk)
        assert fam[key] == pk, ("record box differs within key", key)
        menu = MENU8 if key in ("PNa", "PNb") else MENU6
        kc, mg = None, None
        if r.get("kill") in menu:
            ok, m = G.posT(r, kills[key][r["kill"]])
            if ok:
                kc, mg = menu.index(r["kill"]), m
        if kc is None:
            best = None
            for i, kid in enumerate(menu):
                ok, m = G.posT(r, kills[key][kid])
                if ok and (best is None or m > best[1]):
                    best = (i, m)
            assert best is not None, ("no kill in the Lean menu", key, r["idx"])
            kc, mg = best
        r["_kc"], r["_kmg"] = kc, mg
        r["_nz"] = (G.nzE(r, exs[key]), G.nzE(r, eys[key]))
        assert r["_nz"][0] and r["_nz"][1], ("nz", key, r["idx"])
    # the U tube over the router box (parU image of the piece box)
    lo = [F(0), 1 / q1 ** 6, t0 ** 3]
    hi = [q1 ** 6 * w1 ** 6, 1 / q0 ** 6, t1 ** 3]
    pc = [((a + b) * SC) // 2 for a, b in zip(lo, hi)]
    h = []
    for t in range(3):
        c = F(pc[t], SC)
        wdt = max(c - lo[t], hi[t] - c)
        h.append(-((-wdt.numerator * SC) // wdt.denominator))
    sm, rm, Tm = [pc[t] / SC for t in range(3)]
    r0 = next(r for r in recs if r["key"] == "PNb")
    tc = r0["pc"][2] / SC
    Tc = tc ** 3
    ph = complex(Tc, 1) / complex(Tc, -1)
    W = complex(r0["cR"][0], r0["cI"][0]) / SC * ph
    for _ in range(80):
        f, df = UTB.poly_val(True, sm, rm, Tm, W, 1, -1)
        dW = -f / df
        W += dW
        if abs(dW) < 1e-18 * max(1, abs(W)):
            break
    f, df = UTB.poly_val(True, sm, rm, Tm, W, 1, -1)
    g = 1 / df
    cRU, cIU = int(round(W.real * SC)), int(round(W.imag * SC))
    # radius: the spread of z0 * phase over the records, times rfac; grow until every phase test passes, then kcheckA
    spread = 0.0
    for r in recs:
        z0 = complex(r["cR"][0], r["cI"][0]) / SC
        tcr = r["pc"][2] / SC
        phr = complex(tcr ** 3, 1) / complex(tcr ** 3, -1)
        rad = (GA.arad(aff(r, 0, False), r["h"]) + GA.arad(aff(r, 0, True), r["h"])) / SC
        spread = max(spread, abs(z0 * phr - W) + rad)
    R = max(spread * rfac, 1e-12)
    U = None
    for it in range(40):
        Rr = int(R * SC)
        aU = (Rr * Rr) // SC
        D = dict(k=3, n=1, F=[UTB.rowN2(True, False)], pc=pc, h=h, cR=[cRU], cI=[cIU], V=[[0, 0, 0], [0, 0, 0]],
                 rR=[Rr], rI=[Rr], Y=[[int(round(g.real * SC)), int(round(-g.imag * SC))], [int(round(g.imag * SC)), int(round(g.real * SC))]])
        allph = all(G.posT(r, ePh3(cRU, cIU, aU))[0] for r in recs)
        if allph:
            okU, worstU, _ = GA.kcheckA(D)
            rep.setdefault("utry", []).append([R, bool(okU), worstU])
            if okU:
                U = D
                break
            raise SystemExit("U kcheckA fails at the radius every phase test needs: R %g worst %g" % (R, worstU))
        R *= 1.25
    assert U is not None, "phase tests never all pass"
    rep["U"] = {"W": [W.real, W.imag], "R": R, "aU": aU, "pc": pc, "h": h}
    # pairs
    LN = 1
    LD = int(F(1) / (w1 ** 6))
    assert all(zbound(F(0), w1, e1) * zbound(q0, q1, e2) * zbound(t0, t1, 0) * LD <= LN for e1, e2 in EXQ)
    KAP = (2 * SC * w1.denominator ** 12) // (w1.numerator ** 12)
    assert F(KAP) * w1 ** 12 <= 2 * SC
    tags = [KEYS.index(r["key"]) for r in recs]
    bad = []
    nmag = 0
    nadd = 0
    for i in range(120):
        for j in range(i + 1, 120):
            a, b = tags[i], tags[j]
            ok = pairOK(recs[i], recs[j], a == b, a, b)
            if not ok:
                ok = magPair(tieQ(a, b), recs[i], recs[j], LN, LD)
                nmag += ok
            if not ok:
                ok = addPair(a, b, recs[i], recs[j], KAP)
                nadd += ok
            if not ok:
                bad.append([i, j, recs[i]["key"], recs[j]["key"]])
    rep["pairs"] = {"bad": len(bad), "mag": nmag, "add": nadd, "sample": bad[:10]}
    if bad:
        json.dump(rep, open(os.path.join(outdir, "emit_%s.json" % mod.split(".")[-1]), "w"), indent=1)
        raise SystemExit("PAIRS FAIL %d (sample %s)" % (len(bad), bad[:5]))
    # ---------------- Lean ----------------
    base = os.path.join(outdir, *mod.split("."))
    os.makedirs(base, exist_ok=True)
    pcT = [list(fam[key][0]) for key in KEYS]
    hT = [list(fam[key][1]) for key in KEYS]
    L = ["import NPAL1.PieceNR3V1", "", HDR, "/-! # %s.UD (npa_emit_piece_v1): the U tube and parameter boxes of the piece -/" % mod, "",
         "namespace %s" % mod, "", "open HA1.GK L8B.F1.Iv", "",
         "def U : KDataA where", "  k := 3", "  n := 1", "  F := fun _ => NPAL1.FNR.FUQ",
         "  pc := fun t => (%s).getD t 0" % li(pc), "  h := fun t => (%s).getD t 0" % li(h),
         "  cR := fun j => (%s).getD j 0" % li([cRU]), "  cI := fun j => (%s).getD j 0" % li([cIU]),
         "  V := fun a t => ((%s).getD a []).getD t 0" % li2([[0, 0, 0], [0, 0, 0]]),
         "  rR := fun j => (%s).getD j 0" % li([U["rR"][0]]), "  rI := fun j => (%s).getD j 0" % li([U["rI"][0]]),
         "  Y := fun a c => ((%s).getD a []).getD c 0" % li2(U["Y"]), "",
         "theorem U_ok : U.kcheckA = true := by decide +kernel", "",
         "def aU : Int := %d" % aU, "",
         "def cenK : Fin 5 → Nat → Int := fun a t => ((%s : List (List Int)).getD a.val []).getD t 0" % li2(pcT),
         "def widK : Fin 5 → Nat → Int := fun a t => ((%s : List (List Int)).getD a.val []).getD t 0" % li2(hT), "",
         "end %s" % mod, ""]
    open(os.path.join(base, "UD.lean"), "w").write("\n".join(L))
    nmod = (120 + nper - 1) // nper
    for m in range(nmod):
        L = ["import %s.UD" % mod, "import NPAL1.FastKrawTV2", "import NPAL1.PackV1", "", HDR,
             "/-! # %s.R%d (npa_emit_piece_v1): tube records %d .. %d -/" % (mod, m, m * nper, min(120, (m + 1) * nper) - 1), "",
             "namespace %s" % mod, "", "noncomputable section", "", "open HA1.GK L8B.F1.Iv HA1.GK.TM2", ""]
        for i in range(m * nper, min(120, (m + 1) * nper)):
            r = recs[i]
            k = r["k"]
            L += ["/-- record %d: key %s, seed %d, kill %s (index %d, margin %.3g) -/" % (i, r["key"], r["idx"],
                                                                                         (MENU8 if r["key"] in ("PNa", "PNb") else MENU6)[r["_kc"]], r["_kc"], r["_kmg"]),
                  "def T%d : KDataT where" % i, "  k := %d" % k, "  n := %d" % r["n"], "  F := NPAL1.FNR.F%s" % r["key"],
                  "  pc := fun t => %s" % p1(r["pc"], "t"), "  h := fun t => %s" % p1(r["h"], "t"),
                  "  cR := fun j => %s" % p1(r["cR"], "j"), "  cI := fun j => %s" % p1(r["cI"], "j"),
                  "  V := fun a t => %s" % p2([row[:k] for row in r["V"]], "a", "t"),
                  "  rR := fun j => %s" % p1(r["rR"], "j"), "  rI := fun j => %s" % p1(r["rI"], "j"),
                  "  Y := fun a c => %s" % p2(r["Y"], "a", "c"),
                  "  Y1 := fun t a c => %s" % p3(r["Y1"], "t", "a", "c"), "",
                  "theorem ok%d : NPAL1.FNR.RecOKNR U aU cenK widK %d %d T%d :=" % (i, tags[i], r["_kc"], i),
                  "  ⟨NPAL1.FK2.kcheckT_of_TF2 _ (by decide +kernel), by decide +kernel, rfl, fun _ _ => rfl,",
                  "   ⟨by decide +kernel, by decide +kernel⟩, NPAL1.FK2.posT_of_TF2 _ _ (by decide +kernel),",
                  "   NPAL1.FK2.posT_of_TF2 _ _ (by decide +kernel)⟩", ""]
        L += ["end", "", "end %s" % mod, ""]
        open(os.path.join(base, "R%d.lean" % m), "w").write("\n".join(L))
    L = ["\n".join("import %s.R%d" % (mod, m) for m in range(nmod)), "", HDR,
         "/-! # %s.Piece (npa_emit_piece_v1): the PM NR piece over w (0, %s], q [%s, %s], t [%s, %s] -/" % (
             mod, w1, q0, q1, t0, t1), "",
         "namespace %s" % mod, "", "open HA1.GK L8B.F1.Iv HA1.GK.TM2 HRA1.RA NPAL1.RAG NPAL1.FNR", "",
         "def TL : List KDataT := [%s]" % ", ".join("T%d" % i for i in range(120)),
         "def tagL : List (Fin 5) := [%s]" % ", ".join(str(t) for t in tags),
         "def kcL : List Nat := [%s]" % ", ".join(str(r["_kc"]) for r in recs),
         "def T : Fin 120 → KDataT := fun i => TL.getD i.val T0",
         "def tag : Fin 120 → Fin 5 := fun i => tagL.getD i.val 0",
         "def kc : Fin 120 → Nat := fun i => kcL.getD i.val 0", "",
         "theorem okAll : ∀ i : Fin 120, RecOKNR U aU cenK widK (tag i) (kc i) (T i) := fun i =>",
         "  match i with"]
    L += ["  | ⟨%d, _⟩ => ok%d" % (i, i) for i in range(120)]
    L += ["  | ⟨n + 120, h⟩ => absurd h (by omega)", "",
          "def check (i j : Nat) : Bool :=",
          "  pairOK (TL.getD i T0).toKDataA (TL.getD j T0).toKDataA (decide (tagL.getD i 0 = tagL.getD j 0))",
          "      (commQ (tagL.getD i 0) (tagL.getD j 0)) 7 GBC146C1.NPAK.sgC ||",
          "    magPair (tieQ %d %d (tagL.getD i 0) (tagL.getD j 0)) (TL.getD i T0).toKDataA (TL.getD j T0).toKDataA ||" % (LN, LD),
          "    addPair (tieAQ %d (tagL.getD i 0) (tagL.getD j 0)) (TL.getD i T0).toKDataA (TL.getD j T0).toKDataA" % KAP, "",
          "theorem pairsOK : pairsB 120 check = true := by decide +kernel", "",
          "/-- **the piece** -/",
          "noncomputable def piece : RGK1.D3G.PieceC (D3ASM1.Core.LeadCoreSU 1) :=",
          "  pieceNR3k %s %s %s %s %s (by decide +kernel) cenK widK (by decide +kernel) (by decide +kernel)" % tuple(qlean(x) for x in (w1, q0, q1, t0, t1)),
          "    U U.pc U.h (by decide +kernel) U_ok (by decide +kernel) rfl rfl aU (by decide) (by decide +kernel)",
          "    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) %d %d (by decide)" % (LN, LD),
          "    (by decide +kernel) %d (by decide +kernel) 120 tag kc T okAll (pairs_of_pairsB 120 check pairsOK) (by norm_num)" % KAP, "",
          "end %s" % mod, "", "#print axioms %s.piece" % mod, ""]
    open(os.path.join(base, "Piece.lean"), "w").write("\n".join(L))
    rep["modules"] = ["%s.UD" % mod] + ["%s.R%d" % (mod, m) for m in range(nmod)] + ["%s.Piece" % mod]
    rep["kills"] = {key: {} for key in KEYS}
    for r in recs:
        menu = MENU8 if r["key"] in ("PNa", "PNb") else MENU6
        kk = menu[r["_kc"]]
        rep["kills"][r["key"]][kk] = rep["kills"][r["key"]].get(kk, 0) + 1
    json.dump(rep, open(os.path.join(outdir, "emit_%s.json" % mod.split(".")[-1]), "w"), indent=1)
    print("EMITTED %s: U R %.3g aU %d, pairs ok (mag %d), modules %s" % (mod, R, aU, nmag, rep["modules"]))


if __name__ == "__main__":
    main()
