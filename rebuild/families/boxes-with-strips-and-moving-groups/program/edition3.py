"""edition3.py: the writer of the tiles PDH2C: parts with 120 separate roots, and parts where some roots are enclosed as one group whose origin moves with the box (Lean: TTRFar1.CL3.boxCovered1_of_cluster)."""
import argparse, concurrent.futures, fractions, json, math, os, sys, time
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
import group6 as CL
F = fractions.Fraction
k = CL.Kit(); g = k.g; mp = k.mp; G = k.G; E = k.E; K = k.K; P = k.P; TK = k.TK; T = mp.mpf(2) ** P; KC = 1
CLMAX = F(1, 512); CLMAXX = F(1, 256); MAXCELLS = 1500
DEBUG = False
val = lambda p: mp.mpc(p[0] - p[1], p[2] - p[3]) / T


def pair_up(rts, idx):
    left = sorted(idx); prs = []
    while left:
        a, b = min(((a, b) for n, a in enumerate(left) for b in left[n + 1:]), key=lambda p: abs(rts[p[0]][0] - rts[p[1]][0])); left.remove(a); left.remove(b); prs.append((a, b))
    return prs


BLK = 10


def try_cluster(args):
    """(chart, c1, c2, r1, r2, kd, parent) -> (leaf or None, why, rts_pack); origin moves with the first factor"""
    chart, c1_f, c2_f, r1_f, r2_f, kd, parent = args; G.Kd = kd; t0 = time.time()
    with mp.workdps(60):
        q = [mp.mpf(z.numerator) / z.denominator for z in (c1_f, c2_f, r1_f, r2_f)]; c1, c2, r1, r2 = q; D = (G.fx(r1), G.fx(r2), [])
        bn0 = g["base_num_c1"]("XT", c1, c2); x0 = E.pt_of_mpf(c1); y0 = E.pt_of_mpf(c2); bm, bc = g["eval_base_c1xt"](K, D, x0, y0, bn0)
        if bm is None: return None, "c_base", None
        bmD = g["drop_base_c1xt"](kd, D, bm); bmC = g["drop_base_c1xt"](KC, D, bm)
        if not g["check_degen4_xt"](kd, D, bmD): return None, "c_degen4", None
        dc = g["build_degen9_xt"](kd, D, bmD, bn0)
        if dc is None: return None, "c_degen9", None
        bf = [g["_base_f_c1"]("XT", float(c1) + gx * float(r1), float(c2) + gy * float(r2)) for (gx, gy) in g["GRID_F"]]; rts = None
        if parent is not None: rts = g["continue_120_roots_c1"]("XT", parent[0], parent[1], c1, c2, parent[2])
        if rts is None: rts = g["find_all_120_roots_c1"]("XT", c1, c2)
        pack = (c1, c2, rts); cls = []; bad = []; why_of = {}; wbad = Counter()
        for i, rt in enumerate(rts):
            cc, why = g["build_c1_class_cert"]("XT", kd, D, bm, bmD, c1, c2, r1, r2, rt, bn0, bf)
            if cc is None:
                w0 = why.split("(")[0]; bad.append(i); why_of[i] = w0; wbad[w0] += 1
                if len(bad) > 8:
                    if DEBUG: print("c_many", dict(wbad), "of", i + 1, flush=True)
                    return None, "c_many", pack
            else: cc["i"] = i; cls.append(cc)
        meet = set(); cb = lambda f: g["to_cb_xy"](P, D, f)
        for a in range(len(cls)):
            for b in range(a + 1, len(cls)):
                if not G.cb_nz(cb(TK.tk_sub(cls[a]["_sBox"], cls[b]["_sBox"]))) and not G.cb_nz(cb(TK.tk_sub(cls[a]["_vB"], cls[b]["_vB"]))): meet |= {a, b}
        if meet:
            for a in meet: why_of[cls[a]["i"]] = "meet"
            bad += [cls[a]["i"] for a in meet]; cls = [c for a, c in enumerate(cls) if a not in meet]
        if not bad or len(bad) > 8: return None, "c_nopair%d" % len(bad), pack
        sing = [i for i in bad if why_of[i].startswith(("o11_m1", "o11_m2", "kill"))]; left = [i for i in bad if i not in sing]; prs = []
        while len(left) > 1:                                # closest pairs first; roots that are far apart (or left over) become single factors
            a, b = min(((a, b) for n, a in enumerate(left) for b in left[n + 1:]), key=lambda p: abs(rts[p[0]][0] - rts[p[1]][0]))
            if abs(rts[a][0] - rts[b][0]) / (1 + abs(rts[a][0])) > mp.mpf("0.6"): break
            left.remove(a); left.remove(b); prs.append((a, b))
        sing += left; near = [(True, (rts[a][0] + rts[b][0]) / 2) for a, b in prs] + [(False, rts[i][0]) for i in sing]
        g0 = near[0][1]; wts = [G.ptc(1 / (g0 - val(TK.cen(c["sC"])))) for c in cls]; t1 = time.time(); best = None; whys = []
        for moving in (True, False):
            try: r = finish(k, D, c1, c2, r1, r2, bm, bmC, cls, wts, near, moving, wbad)
            except (ValueError, ZeroDivisionError, OverflowError) as e: r = (None, "c_exc")
            whys.append(r[1])
            if r[0] is not None and (best is None or r[0]["ncells"] < best["ncells"]): best = r[0]
            if best is not None and best["ncells"] <= 60: break
        if DEBUG: print("classes %.0f s rest %.0f s" % (t1 - t0, time.time() - t1), whys, flush=True)
        if best is None: return None, whys[0] if whys[0] == whys[1] else whys[0] + "/" + whys[1], pack
        for c in cls: c.pop("_vB", None); c.pop("_sBox", None)
        return dict(best, kind="cluster", chart="XT", c1=c1_f, c2=c2_f, r1=r1_f, r2=r2_f, x0_pt=x0, y0_pt=y0, dx=D[0], dy=D[1], bc=bc, dc=dc, classes=cls, wts=wts, npairs=len(prs)), "ok", pack


KCS = (1, 3)


def finish(k, D, c1, c2, r1, r2, bm, bmC0, cls, wts, near, moving, wbad):
    facs, nus, cons, info = CL.fit6(k, c1, c2, r1, r2, cls, wts, near, [max(mp.mpf("0.3"), abs(c) * mp.mpf("0.05")) for _, c in near], BLK, moving)
    hm = [mp.sqrt(mp.mpf(k.up(D, f["d"])) / T) if f["two"] else mp.mpf(0) for f in facs]; mu = [mp.mpf(k.up(D, TK.tk_sub(f["c"], f["g"]))) / T for f in facs]
    dbg = ["%s bad %s hm %s mu %s a %s Nc %s" % ("MOV" if moving else "FIX", dict(wbad), [mp.nstr(z, 3) for z in hm], [mp.nstr(z, 2) for z in mu], mp.nstr(info["a"], 3), mp.nstr(info["Nc"], 3))]
    if max(hm) > 3: return None, "c_wide"
    out = None; cf = [dict(two=f["two"], g=TK.cen(f["g"])) for f in facs]; hx = max(hm)
    for rad in sorted({max(hx * mp.mpf("1.3"), mp.mpf("0.002")), max(hx * mp.mpf("0.6"), mp.mpf("0.006")), mp.mpf("0.02"), mp.mpf("0.06"), mp.mpf("0.15"), mp.mpf("0.3"), mp.mpf("0.6")}):
        if rad > mp.mpf("2") or rad < hx * mp.mpf("0.25"): continue
        npt = CL.choose_nodes(k, cf, cls, rad); nn = sum(2 if f["two"] else 1 for f in facs) + 1
        if len(npt) != nn: continue
        nodes = []                                                # node = origin of the nearest factor + constant
        for z in npt:
            f = min(facs, key=lambda f: abs(val(z) - val(TK.cen(f["g"])))); nodes.append(CL.shift(k, f["g"], G.ptc(val(z) - val(TK.cen(f["g"])))))
        cands = []; dls = []; invs = []
        for zT in nodes:
            rho = g["eval_rho_xt"](K, D, bm, zT); vc = G.make_cbrt_cand(K, rho, mp.cbrt(val(TK.cen(rho)))); N = CL.nodeN5(k, D, bm, zT, vc)
            if N is None: break
            PP = CL.nodeP5(k, D, zT, cls, wts, nus); iv = G.make_inv_cand(K, D, PP); dl = CL.nodeRow6(k, D, zT, N, PP, cons, facs, iv)
            if dl is None: break
            cands.append(vc); dls.append(dl); invs.append(iv)
        if len(dls) < len(nodes): dbg.append("rad %s: node %d fails" % (mp.nstr(rad, 3), len(dls))); continue
        dbg.append("rad %s delta %s" % (mp.nstr(rad, 3), [mp.nstr(mp.mpf(d) / T, 2) for d in dls])); best = None
        for flo in ("0.0003", "0.001", "0.003", "0.01", "0.02", "0.04", "0.08", "0.16", "0.3", "0.5", "0.8"):
            for fac in ("1.03", "1.1", "1.25"):
                R = [max(G.fx((h + m) * mp.mpf(fac)), G.fx(mp.mpf(flo))) for h, m in zip(hm, mu)]; Rvs = []; ok = True
                for c in range(len(facs)):
                    Rv = [R[f] if f == c else max(R[f], CL.dist6(k, D, facs[c]["g"], facs[f]["g"])[1] // 2) for f in range(len(facs))]; Rvs.append(Rv)
                    ok = ok and CL.locOK6(k, D, nodes, dls, facs, Rv)[0]
                    if not ok: break
                if ok: best = (R, Rvs); break
            if best: break
        if best and (out is None or sum(best[0]) < sum(out[0])): out = (best[0], best[1], nodes, cands, dls, invs)
    if DEBUG: print("; ".join(dbg), "centres", [mp.nstr(val(TK.cen(f["g"])), 5) for f in facs], flush=True)
    if out is None: return None, "c_loc"
    R, Rvs, nodes, cands, dls, invs = out; lss = [[CL.dist6(k, D, z, w)[1] for n2, w in enumerate(nodes) if n2 != n1] for n1, z in enumerate(nodes)]; cld = dict(facs=facs, nodes=nodes, dls=dls, lss=lss); why = None
    for kc in KCS:
        trees = []; tot = 0; bud = [2 * MAXCELLS if kc == 1 else 400]; t2 = time.time(); bmK = g["drop_base_c1xt"](kc, D, bm); fail = None
        for f, Rf in zip(facs, R):
            h = 1; bmK["org"] = G.drop_order(kc, D, f["g"])
            while h < Rf: h *= 2
            t = CL.cell_tree6(k, kc, D, bmK, Rf, (0, 0, 0, 0), h, 0, 7, k3from=1, budget=bud, cl=cld); st = CL.tree_stat(t); tot += st.get("kill", 0)
            if DEBUG: print("  kc", kc, "disc", mp.nstr(val(TK.cen(f["g"])), 4), "R", mp.nstr(mp.mpf(Rf) / T, 4), "h", mp.nstr(mp.mpf(h) / T, 4), {a: b for a, b in st.items() if a != "first"}, (st["first"][0], mp.nstr(val(st["first"][1]), 5), mp.nstr(mp.mpf(st["first"][2]) / T, 3)) if "FAIL" in st else "", "%.0f s" % (time.time() - t2), flush=True)
            if "FAIL" in st: fail = "c_cell(%s)" % st["first"][0].split(" ")[0]; break
            if tot > MAXCELLS: fail = "c_cells"; break
            trees.append((h, t, st.get("kill", 0)))
        if fail is None: return dict(facs=facs, R=R, Rvs=Rvs, nodes=nodes, cands=cands, dls=dls, invs=invs, lss=lss, trees=trees, ncells=tot, nus=nus, nT=cons, kc=kc, mode="mov" if moving else "fix"), "ok"
        why = fail
    return None, why


def try_mixed(args):
    cert, why, rp = g["try_certify_c1_box"](args)
    if cert is not None: cert["kind"] = "normal"; return cert, why, rp
    chart, c1, c2, r1, r2, kd, parent = args
    if max(r1, r2) > (CLMAXX if ("o11_m0" in why or "kill" in why) else CLMAX) or why in ("degen4XT", "baseXT", "degen9XT") or why == "okTop": return None, why, rp
    a2 = (chart, c1, c2, r1, r2, kd, rp if rp is not None else parent)
    if rp is not None:                                   # the roots of this very box: no continuation needed
        g["continue_120_roots_c1"], keep = (lambda *a: rp[2]), g["continue_120_roots_c1"]
        try: cert, w2, rp2 = try_cluster(a2)
        finally: g["continue_120_roots_c1"] = keep
    else: cert, w2, rp2 = try_cluster(a2)
    return cert, (w2 if cert is not None else why.split("(")[0] + "|" + w2), (rp if rp is not None else rp2)


def build_tree(c1, c2, r1, r2, kd, workers, max_rounds, prune=None):
    root = dict(c1=c1, c2=c2, r1=r1, r2=r2, leaf=None, split=None, children=None, rts_pack=None); pend = [root]; t0 = time.time()
    with concurrent.futures.ProcessPoolExecutor(max_workers=max(1, workers)) as ex:
        for rnd in range(max_rounds):
            if not pend: break
            t1 = time.time(); jobs = [("XT", n["c1"], n["c2"], n["r1"], n["r2"], kd, n.get("rts_pack")) for n in pend]
            res = list(ex.map(try_mixed, jobs)) if workers > 1 else [try_mixed(j) for j in jobs]
            nxt = []; fails = Counter(); kinds = Counter()
            for n, (cert, why, rp) in zip(pend, res):
                if cert is not None: n["leaf"] = cert; n["rts_pack"] = None; kinds[cert["kind"]] += 1; continue
                fails[why] += 1; rp = rp if rp is not None else n.get("rts_pack"); n["rts_pack"] = None
                if n["r1"] >= n["r2"]: h = n["r1"] / 2; ch = [dict(c1=n["c1"] + s * h, c2=n["c2"], r1=h, r2=n["r2"], leaf=None, split=None, children=None, rts_pack=rp) for s in (-1, 1)]; n["split"] = "x"
                else: h = n["r2"] / 2; ch = [dict(c1=n["c1"], c2=n["c2"] + s * h, r1=n["r1"], r2=h, leaf=None, split=None, children=None, rts_pack=rp) for s in (-1, 1)]; n["split"] = "y"
                n["children"] = tuple(ch); nxt.extend(ch)
                for q in ch: q["why"] = why
            print("[CL-XT rnd=%d] tried=%d ok=%s fail=%d fails=%s (%.1fs)" % (rnd, len(pend), dict(kinds), len(pend) - sum(kinds.values()), dict(fails.most_common(8)), time.time() - t1), flush=True)
            pend = nxt
            if len(pend) > 640 and rnd >= 8: break
    if pend:
        json.dump([[str(n[z]) for z in ("c1", "c2", "r1", "r2")] + [n.get("why", "")] for n in pend], open(os.path.join(OUTDIR, "..", "open.json"), "w"))
        for n in pend[:20]: print("OPEN", n["c1"], n["c2"], n["r1"], n["r2"])
        raise RuntimeError("tree did not finish in %d rounds: %d pending" % (max_rounds, len(pend)))
    print("[CL-XT TREE OK] total %.1fs" % (time.time() - t0), flush=True)
    return root


# ------------------------------------------------------------------------------------------------ Lean writer
fpt = E.fmt_pt_c; ftk = E.fmt_tk_c


def ftks(f):
    if not f[1]: return ftk((f[0], [], 0))
    return "(TK.mk [" + ",".join("[" + ",".join(fpt(a) for a in r) + "]" for r in f[0]) + "] [" + ",".join(fpt(a) for a in f[1]) + "] 0)"


def fsg(s): return {"reNeg": "SgKill.reNeg", "e3": "SgKill.e3", "hol": "SgKill.hol"}.get(s[0]) or "(SgKill.ball %s)" % g["fmt_c1_sk"]("XT", s)


def fpat(p): return {"ew": "PatKill.ew", "im": "PatKill.im"}.get(p[0]) or "(PatKill.sg %s %s)" % (fsg(p[1]), fsg(p[2]))


def fbr(b):
    if b[0] == "negSV": return "(BrCert.negSV %s)" % ftks(b[1])
    if b[0] in ("big12", "big13"): return "(BrCert.%s %s)" % (b[0], ftks(b[1]))
    if b[0] == "big23": return "(BrCert.big23 %s %s)" % (ftks(b[1]), ftks(b[2]))
    return "(BrCert.pats %s %s %s %s)" % (ftks(b[1]), ftks(b[2]), ftks(b[3]) if b[3] is not None else "(tk0 [[(p00 0 0)]])", " ".join(fpat(p) for p in b[4]))


def tree_defs(t, nm, out, cnt):
    """Lean term of a quad tree; squares become separate defs nm_k<n>"""
    if t[0] == "out": return "CellTree.out"
    if t[0] == "outQ": return "CellTree.outQ"
    if t[0] == "kill":
        c = t[1]; n = "%s_k%d" % (nm, cnt[0]); cnt[0] += 1
        out.append("def %s : CellCert := CellCert.mk %s %s %s" % (n, ftks(c["vC"]), ("(some %s)" % ftks(c["c23"]) if c["c23"] is not None else "none"), " ".join(fbr(b) for b in c["br"]))); return "(CellTree.kill %s)" % n
    return "(CellTree.split %s)" % " ".join(tree_defs(c, nm, out, cnt) for c in t[1])


def emit(tile, kd, tree, od, chunk=12):
    os.makedirs(od, exist_ok=True); mpx = "PDH2C_" + tile; ns = "PratDivH2.C6C." + tile; fr = g["fmt_frac_lean"]; w = lambda n, L: open(os.path.join(od, n + ".lean"), "w").write("\n".join(L) + "\n")
    w(mpx + "_Anc", ["import C41Case1XTOps_v1", "namespace " + ns, "open TTR41CX.T1 Smale6AllMasses.C41PfaffOps Smale6AllMasses.C41Case1Ops", "abbrev c1P : Nat := %d" % P, "abbrev c1K : Nat := %d" % K,
       "abbrev c1Kd : Nat := %d" % kd, "abbrev c1Kc : Nat := %d" % KC, "abbrev c1S3h : Nat := %d" % g["SQRT3_HALF"], "def p00 (rp ip : Nat) : Pt := Pt.mk rp 0 ip 0", "def p01 (rp iq : Nat) : Pt := Pt.mk rp 0 0 iq",
       "def p10 (rq ip : Nat) : Pt := Pt.mk 0 rq ip 0", "def p11 (rq iq : Nat) : Pt := Pt.mk 0 rq 0 iq", "def tk0 (co : List (List Pt)) : TK := TK.mk co [] 0", "end " + ns])
    leaves = []
    def assign(n):
        if n["leaf"] is not None: n["leaf_idx"] = len(leaves); leaves.append(n["leaf"])
        else: assign(n["children"][0]); assign(n["children"][1])
    assign(tree); parts = []; fin = []; opens = "open TTR41CX.T1 Smale6AllMasses.C41PfaffOps Smale6AllMasses.C41Case1Ops Smale6AllMasses.C41Case1XTOps TTRFar1.CL3 " + ns + "\nopen TTRFar1.CL2 (SgKill PatKill BrCert CellCert CellTree ptSh)"; box = "c1P c1K c1Kd c1S3h x0 y0 dx dy bc"; boxn = "c1P c1K c1S3h x0 y0 dx dy bc"
    for li, lf in enumerate(leaves):
        lp = "%s.L%d" % (ns, li); clu = lf["kind"] == "cluster"; cl = lf["classes"]; n = len(cl); nch = (n + chunk - 1) // chunk; Dm = "%s_L%d_D" % (mpx, li)
        d = ["import C41Case1XTOps_v1", "import TTRFar1.CL3.OpsV3", "import %s_Anc" % mpx, "namespace " + lp, opens, "def x0 : Pt := %s" % fpt(lf["x0_pt"]), "def y0 : Pt := %s" % fpt(lf["y0_pt"]), "def dx : Nat := %d" % lf["dx"],
             "def dy : Nat := %d" % lf["dy"], "def bc : BaseCertC1XT := BaseCertC1XT.mk %s %s" % (ftk(lf["bc"]["invDen"]), ftk(lf["bc"]["invS"])), "def dc : Degen9Cert := " + E.fmt_d9_c(lf["dc"])]
        d += ["def c%d : C1XTClassCert := %s" % (i, g["fmt_c1_cls"]("XT", c)) for i, c in enumerate(cl)]
        d += ["def cls%d : List C1XTClassCert := [%s]" % (ci, ", ".join("c%d" % i for i in range(ci * chunk, min(n, (ci + 1) * chunk)))) for ci in range(nch)] + ["def clsAll : List C1XTClassCert := " + " ++ ".join("cls%d" % ci for ci in range(nch))]
        if clu:
            m = len(lf["facs"]); nn = len(lf["nodes"])
            d += ["def f%d : PairFac := PairFac.mk %s %s %s %s %d" % (i, "true" if f["two"] else "false", ftk(f["g"]), ftk(f["c"]), ftk(f["d"]), R) for i, (f, R) in enumerate(zip(lf["facs"], lf["R"]))]
            d += ["def n%d : NodeCert := NodeCert.mk %s %s %s %d" % (i, ftk(z), ftk((v[0], [], 0)), ftk((iv[0], [], 0)), dl) for i, (z, v, iv, dl) in enumerate(zip(lf["nodes"], lf["cands"], lf["invs"], lf["dls"]))]
            d += ["def h%d : Nat := %d" % (i, t[0]) for i, t in enumerate(lf["trees"])]
            d += ["def kc : Nat := %d" % lf["kc"], "def nus : List (Option TK) := [%s]" % ", ".join("none" if v is None else "some " + ftk(v) for v in lf["nus"])]
            d += ["def wts : List Pt := [%s]" % ", ".join(fpt(a) for a in lf["wts"]), "def cl : ClusterCert := ClusterCert.mk wts nus %s %s %d [%s] [%s] [%s] [%s]" % (ftk(k.one), "[" + ", ".join(ftk(f) for f in lf["nT"]) + "]", 1 << P, ", ".join("f%d" % i for i in range(m)),
                  ", ".join("n%d" % i for i in range(nn)), ", ".join("[%s]" % ", ".join(map(str, a)) for a in lf["lss"]), ", ".join("[%s]" % ", ".join(map(str, a)) for a in lf["Rvs"]))]
        w(Dm, d + ["end " + lp]); hd = ["import " + Dm, "namespace " + lp, opens]
        def thm(tag, stmt, tw):
            w("%s_L%d_%s" % (mpx, li, tag), ["import TTRFar1.%s.Twin%s" % (("CL2", "V2") if tw in ("TwC", "TwK") else ("CL3", "V3"))] + hd + ["theorem ok%s : %s = true := TTRFar1.%s.%s.ok (by decide +kernel)" % (tag, stmt, "CL2" if tw in ("TwC", "TwK") else "CL3", tw), "end " + lp]); parts.append("%s_L%d_%s" % (mpx, li, tag))
        thm("S", ("checkCLStruct %s dc clsAll cl" if clu else "checkC1XTStruct %s dc clsAll") % box, "TwS" if clu else "TwK")
        for ci in range(nch): thm("P%d" % ci, "checkC1XTClasses %s cls%d" % (box, ci), "TwC")
        cur = "%s.okP0" % lp
        for ci in range(1, nch): cur = "(Smale6AllMasses.C41Case1XT.checkC1XTClasses_append c1P c1K c1Kd c1S3h %s.x0 %s.y0 %s.dx %s.dy %s.bc _ _ %s %s.okP%d)" % (lp, lp, lp, lp, lp, cur, lp, ci)
        rfl = "(rfl : %s.x0.ip = %s.x0.iq) (rfl : %s.y0.ip = %s.y0.iq)" % (lp, lp, lp, lp)
        if clu:
            thm("L", "checkCLLoc c1P dx dy cl", "TwL")
            for i in range(nn): thm("N%d" % i, "checkCLNodes %s clsAll cl [n%d]" % (boxn, i), "TwN")
            nod = "%s.okN%d" % (lp, nn - 1)
            for i in range(nn - 2, -1, -1): nod = "(nodes_cons %s.okN%d %s)" % (lp, i, nod)
            dis = []
            for i, (h, t, nk) in enumerate(lf["trees"]):
                # big trees: the four subtrees as separate theorems, joined by tree_split
                split = nk > 120 and t[0] == "split"; subs = t[1] if split else [t]; nms = []; hx = ["import " + Dm, "import TTRFar1.CL3.TwinV3"]
                for j, st in enumerate(subs):
                    nm = "t%d_%d" % (i, j) if split else "t%d" % i; out = []; term = tree_defs(st, nm, out, [0]); sx, sy = ("true" if j >= 2 else "false"), ("true" if j % 2 else "false")
                    zz = "(ptSh pt0 %s %s (Nat.shiftRight h%d 1)) (Nat.shiftRight h%d 1)" % (sx, sy, i, i) if split else "pt0 h%d" % i; tag = "T%d_%d" % (i, j) if split else "T%d" % i
                    w("%s_L%d_%s" % (mpx, li, tag), hx + ["namespace " + lp, opens] + out + ["def %s : CellTree := %s" % (nm, term), "theorem ok%s : checkCLTree c1P c1K kc c1S3h x0 y0 dx dy bc cl f%d.g f%d.R %s %s = true := TTRFar1.CL3.TwT.ok (by decide +kernel)" % (tag, i, i, zz, nm)]
                      + (["theorem okR%d : Nat.ble f%d.R h%d = true := by decide +kernel" % (i, i, i), "theorem okH%d : Nat.beq (Nat.add (Nat.shiftRight h%d 1) (Nat.shiftRight h%d 1)) h%d = true := by decide +kernel" % (i, i, i, i)] if j == 0 else []) + ["end " + lp])
                    parts.append("%s_L%d_%s" % (mpx, li, tag)); nms.append("%s.ok%s" % (lp, tag))
                tr = "(tree_split %s.okH%d %s)" % (lp, i, " ".join(nms)) if split else nms[0]
                dis.append("(disc_of (by decide) hq3 %s %s.okR%d %s)" % (rfl, lp, i, tr))
            fin += ["private theorem disc_%d : forall f, Membership.mem %s.cl.facs f -> exists h : Nat, f.R <= h /\\ SqKill c1P %s.x0 %s.y0 %s.dx %s.dy %s.cl f.g f.R pt0 h :=" % (li, lp, lp, lp, lp, lp, lp),
                    "  forall_mem_of [%s] (%s)" % (", ".join("%s.f%d" % (lp, i) for i in range(m)), "⟨%s⟩" % ", ".join(dis + ["trivial"]) if m == 0 else (dis[0] if m == 1 else "⟨%s⟩" % ", ".join(dis)))]
            bx = "boxCovered1_of_cluster %s %s.okS %s %s.okL %s disc_%d" % (rfl, lp, cur, lp, nod, li)
        else: bx = "Smale6AllMasses.C41Case1XT.boxCovered1_of_c1xt %s %s.okS %s" % (rfl, lp, cur)
        fin += ["private theorem leaf_%d : BoxCovered1 C1Chart.XT %s %s %s %s := by" % (li, fr(lf["c1"]), fr(lf["c2"]), fr(lf["r1"]), fr(lf["r2"])), "  have h := " + bx,
                "  exact box_of_eq h (by norm_num [%s.x0, p00, p01, p10, p11, Pt.val, dv, c1P]) (by norm_num [%s.y0, p00, p01, p10, p11, Pt.val, dv, c1P]) (by norm_num [%s.dx, c1P]) (by norm_num [%s.dy, c1P])" % (lp, lp, lp, lp)]
    f = ["import C41Case1XT_v1", "import TTRFar1.CL3.LeafV3", "import %s_Anc" % mpx] + ["import " + m_ for m_ in parts] + ["set_option maxRecDepth 100000", "namespace %s.Final" % ns,
         "open TTR41CX.T1 R147KTTRW.C1NKB Smale6AllMasses.C41PfaffOps Smale6AllMasses.C41Case1XTOps Smale6AllMasses.C41Case1XT TTRFar1.CL3 " + ns, "open TTRFar1.CL2 (split_x split_y box_of_eq)", "", "private theorem hq3 : checkSqrt3Half c1P c1S3h = true := by decide +kernel", ""] + fin; glue = []; cnt = [0]
    def nm(n):
        if n["leaf"] is not None: return "leaf_%d" % n["leaf_idx"]
        a, b = nm(n["children"][0]), nm(n["children"][1]); c = "cov_%d" % cnt[0]; cnt[0] += 1; e4 = "(by norm_num) (by norm_num) (by norm_num) (by norm_num)"
        glue.append("private theorem %s : BoxCovered1 C1Chart.XT %s %s %s %s :=\n  %s (box_of_eq %s %s) (box_of_eq %s %s)" % (c, fr(n["c1"]), fr(n["c2"]), fr(n["r1"]), fr(n["r2"]), "split_x" if n["split"] == "x" else "split_y", a, e4, b, e4)); return c
    root = nm(tree); th = "tile_%s_covered" % tile
    w(mpx + "_Final", f + glue + ["", "theorem %s : BoxCovered1 C1Chart.XT %s %s %s %s :=" % (th, fr(tree["c1"]), fr(tree["c2"]), fr(tree["r1"]), fr(tree["r2"])), "  " + root, "", "end %s.Final" % ns, "", "#print axioms %s.Final.%s" % (ns, th)])
    ncl = sum(1 for l in leaves if l["kind"] == "cluster")
    json.dump(dict(tile_id=tile, chart="XT", kd=kd, leaves=len(leaves), cluster_leaves=ncl, squares=sum(l.get("ncells", 0) for l in leaves), anc_mod=mpx + "_Anc", data_mods=["%s_L%d_D" % (mpx, i) for i in range(len(leaves))], part_mods=parts,
                   final_mod=mpx + "_Final", final_thm="%s.Final.%s" % (ns, th)), open(os.path.join(od, mpx + "_plan.json"), "w"), indent=1)
    tot = 0
    for fn in sorted(os.listdir(od)):
        if fn.endswith(".lean"):
            L = open(os.path.join(od, fn)).read().split("\n"); O = []
            for ln in L:
                if ln.startswith("def "): ln = "noncomputable " + ln; tot += 1
                O.append(ln)
            open(os.path.join(od, fn), "w").write("\n".join(O))
    print("[CL EMIT DONE] %s: %d leaves (%d cluster), %d part modules, %d noncomputable defs -> %s" % (mpx, len(leaves), ncl, len(parts), tot, od), flush=True)
