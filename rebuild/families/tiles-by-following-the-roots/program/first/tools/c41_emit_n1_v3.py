import sys, os, json, argparse, importlib.util, math, time
ap = argparse.ArgumentParser()
for o in ("--tile-id", "--sg3", "--use-tv", "--u0", "--v0", "--hexp", "--out-dir"): ap.add_argument(o)
ap.add_argument("--max-depth"); ap.add_argument("--classes-per-part"); ap.add_argument("--cls-chunk"); ap.add_argument("--nkb", action="store_true"); a = ap.parse_args(); t00 = time.time()
T = (__import__("os").environ["TILES_FIRST"] + "/"); sp = importlib.util.spec_from_file_location("emit_c41_tile_v1", T + "pykit_v1/emit_v2/emit_c41_tile_v1.py"); E = importlib.util.module_from_spec(sp); sys.modules["emit_c41_tile_v1"] = E; sp.loader.exec_module(E); G = E.G; mp = E.mp
sp = importlib.util.spec_from_file_location("n1x", T + "tools/n1_exact_v3.py"); X = importlib.util.module_from_spec(sp); sp.loader.exec_module(X)
truth = lambda s: str(s).lower() in ("1", "true", "yes"); P = a.tile_id; sg3, tv = truth(a.sg3), truth(a.use_tv); u0, v0, hx0 = mp.mpf(a.u0), mp.mpf(a.v0), int(a.hexp); PP = G.P; K = 2; Q = int(os.environ.get("N1_Q", 32)); MAXH = int(os.environ.get("N1_MAXH", 18)); MINH = int(os.environ.get("N1_MINH", 11)); FU = 19
NEARC, FARC, NEARS, FARS, TASK = 500, 500, 0.024, 0.026, 150.0
units, nodes, pr = [], [], lambda *z: print(*z, flush=True)
def part(test, n, q, chunk):
    0
    c = X.cover(test, n, *q)
    if c <= chunk or n <= 2: return ("leaf", q, n, c)
    k = (q[4] + 1) >> 1; xp, xq, yp, yq, _ = q; return ("four", q, [part(test, n - 1, z + (k,), chunk) for z in ((xp + k, xq, yp + k, yq), (xp + k, xq, yp, yq + k), (xp, xq + k, yp + k, yq), (xp, xq + k, yp, yq + k))])
def leaf(t, v, hx):
    r = X.box_data(E, t, v, hx, sg3, tv, K, Q)
    if r is None: return None
    cd, nn = r; ab2 = math.hypot(cd.a2[0] - cd.a2[1], cd.a2[2] - cd.a2[3]) / 2 ** Q; AB2 = ab2 * ab2; why = ""
    if 2.0 ** -hx * ab2 > 1.3e-3: return None
    for fr in (3.0, 2.5, 4.0, 6.0, 2.2):
        RR = max(1, round(fr / ab2 * 32)) << (Q - 5); VV = (16 * math.ceil(3 * AB2 / 16)) << Q; rho = (4 ** Q + RR - 1) // RR; Vi = (4 ** Q + VV - 1) // VV; ne = [(lambda *z, k=k: X.near_cell(cd, k, *z)) for k in range(3)]; fa = lambda *z: X.far_cell(cd, rho, *z)
        if not X.outer_ok(cd, Vi): why = "outer"; continue
        try: c1 = [X.cover(ne[k], FU, 0, 0, 0, 0, RR, None, [9000]) for k in (1, 2, 0)]
        except X.Open as e: why = "small s: %s" % e; continue
        try: c2 = X.cover(fa, FU, 0, 0, 0, 0, VV, None, [12000])
        except X.Open as e: why = "large s: %s" % e; continue
        pr("  leaf (%s, %s) h 2^-%d: small s %s squares, large s %d, RR %.3f VV %.0f w2 <= %.2e, %.0fs" % (mp.nstr(t, 12), mp.nstr(v, 12), hx, c1, c2, RR / 2 ** Q, VV / 2 ** Q, cd.w2u / 2 ** Q, time.time() - t00))
        return dict(cd=cd, nn=nn, RR=RR, VV=VV, rho=rho, Vi=Vi, t=t, v=v, hx=hx, S=[part(ne[k], FU, (0, 0, 0, 0, RR), NEARC) for k in range(3)], V=part(fa, FU, (0, 0, 0, 0, VV), FARC))
    pr("  no leaf (%s, %s) h 2^-%d: %s, %.0fs" % (mp.nstr(t, 12), mp.nstr(v, 12), hx, why, time.time() - t00)); return None
def node(t, v, hx):
    h = mp.mpf(2) ** -hx; dx = G.fx(h); D = (dx, dx, []); i = len(nodes); nodes.append(None); nd = dict(t=t, v=v, hx=hx)
    if E.check_outside_R2N1_lean(tv, sg3, G.ptr(t), G.ptr(v), D): nd["kind"] = "out"; nodes[i] = nd; return i
    L = leaf(t, v, hx) if hx >= MINH else None
    if L is not None: nd["kind"] = "leaf"; nd["u"] = len(units); units.append(L); nodes[i] = nd; return i
    if hx >= MAXH: raise SystemExit("NO COVER at (%s, %s) h 2^-%d" % (mp.nstr(t, 12), mp.nstr(v, 12), hx))
    h2 = h / 2; nd["kind"] = "split"; nd["ch"] = [node(t + x * h2, v + y * h2, hx + 1) for x in (-1, 1) for y in (-1, 1)]; nodes[i] = nd; return i
node(u0, v0, hx0); os.makedirs(a.out_dir, exist_ok=True); M = "C41T_%s" % P; NS = "Smale6AllMasses.%s" % M; b = lambda x: "true" if x else "false"
def w(n, t):
    t.encode("ascii"); open(os.path.join(a.out_dir, "%s_%s.lean" % (M, n)), "w").write(t)
def pt(z): z = tuple(z); return "(p00 %d %d)" % (z[0], z[2]) if z[1] == 0 and z[3] == 0 else "(p10 %d %d)" % (z[1], z[2]) if z[0] == 0 and z[3] == 0 else "(Pt.mk %d %d %d %d)" % z
fp = lambda z: "(Pt.mk %d %d %d %d)" % tuple(z); ft = lambda t: "(TK.mk [" + ",".join("[" + ",".join(fp(z) for z in row) + "]" for row in t[0]) + "] [] %d)" % t[2]; cb = lambda x: "CB.zero" if x is None else "(CB.ball %d %d %d %d %d)" % x
fields = ("A2", "A3", "a2", "a3", "w1", "w2", "w3", "#w2u", "#w3u", "#w3l", "#w1l", "#uMl", "oA2", "oA3", "dA", "A22", "A32", "m2A2", "w3A3", "w3A2", "q12", "q13", "q23", "#wA", "e12", "om", "om2")
s3h = math.isqrt(3 * 4 ** (Q - 1)); op = "open TTR41CX.T1 C41T1.N1X C41T1.N1X.Cov3 Smale6AllMasses.C41PfaffTreeOps"
anc = "/- %s_Anc.lean - boxes on N1 = 0, exchanged leaf without root classes (c41tiles1): numbers. -/\nimport C41T1.N1X.Cov3Ops\nnamespace %sAnc\n%s\ndef tP : Nat := %d\ndef tQ : Nat := %d\ndef tD : Nat := %d\ndef tKc : Nat := %d\ndef tS3 : Nat := %d\n" % (M, NS, op, PP, Q, PP - Q, K, s3h)
cl = "/- %s_CL99999.lean - box data and outer regions, checked by the kernel. -/\nimport C41T1.N1X.Cov3Lit\nimport %s_Anc\nnamespace %sCL99999\n%s %sAnc\n" % (M, M, NS, op, NS)
tasks = []
def term(tr, i, T_, kb=0):
    of, four, con = (("sqS_of", "sqS_four", "sqS_c") if T_ == "s" else ("sqV_of", "sqV_four", "sqV_c"))
    if tr[0] == "leaf":
        nm = "%s_%d_%d" % (T_, i, len(tasks)); q = tr[1]; tasks.append((tr[3] * (NEARS if T_ == "s" else FARS) + 0.3, "theorem %s : covG (%s) %d %d %d %d %d %d = true := by decide +kernel\n" % (nm, "nearCell tQ cd_%d %d" % (i, kb) if T_ == "s" else "farCell tQ cd_%d rho_%d" % (i, i), tr[2], *q)))
        return "(%s (by decide +kernel) (%s %s))" % (con, of, nm)
    return "(%s (k := %d) (by decide +kernel) %s)" % (four, (tr[1][4] + 1) >> 1, " ".join(term(z, i, T_, kb) for z in tr[2]))
fin = ""
for i, U in enumerate(units):
    nn, cd = U["nn"], U["cd"]; anc += "\ndef bc_%d : SwBaseCert := SwBaseCert.mk %s\ndef u0_%d : Pt := %s\ndef v0_%d : Pt := %s\ndef dx_%d : Nat := %d\n" % (i, " ".join(ft(z) for z in nn["bc"]), i, pt(nn["t0"]), i, pt(nn["v0"]), i, nn["dx"])
    anc += "".join("def %s_%d : Nat := %d\n" % (k, i, U[k]) for k in ("RR", "rho", "VV", "Vi")) + "def cd_%d : CovData := CovData.mk %s %s\n" % (i, b(sg3), " ".join(str(getattr(cd, f[1:])) if f[0] == "#" else cb(getattr(cd, f)) for f in fields))
    cl += "theorem dat_%d : boxIs tKc tQ tD %s %s tS3 u0_%d v0_%d dx_%d dx_%d bc_%d cd_%d = true := by decide +kernel\ntheorem out_%d : outerOK tQ cd_%d Vi_%d = true := by decide +kernel\n" % (i, b(tv), b(sg3), i, i, i, i, i, i, i, i, i)
    fin += "private theorem side_%d : sideOK tQ tS3 RR_%d rho_%d VV_%d Vi_%d = true := by decide +kernel\n" % (i, i, i, i, i)
    fin += "".join("private theorem hS%d_%d : SqS tQ cd_%d %d 0 0 0 0 RR_%d := %s\n" % (k, i, i, k, i, term(U["S"][k], i, "s", k)) for k in range(3))
    fin += "private theorem hV_%d : SqV tQ cd_%d rho_%d 0 0 0 0 VV_%d := %s\n" % (i, i, i, i, term(U["V"], i, "v"))
w("Anc", anc + "\nend %sAnc\n" % NS); w("CL99999", cl + "\nend %sCL99999\n" % NS)
np_ = max(1, math.ceil(sum(t[0] for t in tasks) / TASK)); parts = [[0.0, []] for _ in range(np_)]
for c, s in sorted(tasks, key=lambda z: -z[0]): q = min(parts, key=lambda z: z[0]); q[0] += c; q[1].append(s)
pm = []
for j, (c, L) in enumerate(parts): n = "P%02d" % j; pm.append(n); w(n, "/- %s_%s.lean - squares of the s-plane and of the v-plane. -/\nimport %s_Anc\nnamespace %s%s\n%s %sAnc\n%s\nend %s%s\n" % (M, n, M, NS, n, op, NS, "".join(L), NS, n))
def cov(i):
    nd = nodes[i]; h = mp.mpf(2) ** -nd["hx"]; dx = G.fx(h); hd = "private theorem cov_%d : BoxCovered tP %s %s %s %s %d %d true true ([]) :=\n  " % (i, b(tv), b(sg3), pt(G.ptr(nd["t"])), pt(G.ptr(nd["v"])), dx, dx)
    if nd["kind"] == "out": return hd + "boxCovered_outsideD_R2N1 (K := 6) (by decide +kernel)\n"
    if nd["kind"] == "leaf": u = nd["u"]; return hd + "boxCovered_cov (d := tD) side_%d (boxIs_sound dat_%d) hS0_%d hS1_%d hS2_%d hV_%d out_%d\n" % (u, u, u, u, u, u, u)
    return "".join(cov(c) for c in nd["ch"]) + hd + "boxCovered_split (dx2 := %d) (dy2 := %d) rfl rfl %s\n" % (G.fx(h / 2), G.fx(h / 2), " ".join("cov_%d" % c for c in nd["ch"]))
dx0 = G.fx(mp.mpf(2) ** -hx0); T0, V0 = pt(G.ptr(u0)), pt(G.ptr(v0))
if tv: xv, co, root = "{tR : Real} (htR_pos : 0 < tR) (hu_eq : a2.re = if %s then tR ^ 3 else -(tR ^ 3))" % b(sg3), "tR", "boxCovered_root_TV cov_0 hm hh ha2_ne hA2 hA3 ha32 ha21 him2 htk hquart htR_pos hu_eq hdx hdy"
else: raise SystemExit("only useTV pieces")
def st(nm, hy, body): return """theorem tile_%s_%s {p : TTRPt} (hm : TTRMass p) (hh : %s p)
    {a2 a3 : Complex} (ha2_ne : Not (a2 = 0))
    (hA2 : p.A2 = a2 ^ 2) (hA3 : p.A3 = sgv %s * a3 ^ 2)
    (ha32 : norm a3 <= norm a2) (ha21 : norm a2 <= 1) (him2 : 0 < p.A2.im)
    (htk : a2 * a3 + ((p.m2 / p.m1 : Real) : Complex) * a3 + ((p.m3 / p.m1 : Real) : Complex) * a2 = 0)
    (hquart : ((ttrNormCoords p).w1 + (ttrNormCoords p).w2 * a2 ^ 2) *
      ((ttrNormCoords p).w1 * a2 + (ttrNormCoords p).w2) ^ 2 +
      sgv %s * ((ttrNormCoords p).w3 : Complex) ^ 3 * a2 ^ 2 = 0)
    %s
    (hdx : |%s - (Pt.val tP %s).re| <= (%d : Real) / 2 ^ tP)
    (hdy : |a2.im - (Pt.val tP %s).re| <= (%d : Real) / 2 ^ tP) : J7Inj p :=
  %s

""" % (P, nm, hy, b(sg3), b(sg3), xv, co, T0, dx0, V0, dx0, body)
w("Final", "/- %s_Final.lean - `std3` `TTRHypNKB -> J7Inj` Assembly for Tile `%s` (exchanged leaf without root classes, boxes on N1 = 0). -/\nimport C41PfaffHoldRedNKB_v1\nimport C41T1.N1X.Cov3Glue\nimport %s_Anc\nimport %s_CL99999\n%snamespace %sFinal\nopen Complex TTR41CX TTR41CX.T1 R147KTTR R147KTTR.NKB Smale6AllMasses.C41PfaffOps Smale6AllMasses.C41PfaffTreeOps Smale6AllMasses.C41PfaffTreeSoundNKB Smale6AllMasses.Ttr41CplxCoreAndTransfer C41T1.N1X C41T1.N1X.Cov3 %s\n\n" % (M, P, M, M, "".join("import %s_%s\n" % (M, n) for n in pm), NS, " ".join("%s%s" % (NS, n) for n in ["Anc", "CL99999"] + pm))
  + fin + cov(0) + "\n" + st("j7InjNKB", "TTRHypNKB", root) + st("j7Inj", "TTRHypNK", "tile_%s_j7InjNKB hm (ttrHypNKB_of_ttrHypNK hh) ha2_ne hA2 hA3 ha32 ha21 him2 htk hquart htR_pos hu_eq hdx hdy" % P)
  + "end %sFinal\n\n#print axioms %sFinal.tile_%s_j7InjNKB\n#print axioms %sFinal.tile_%s_j7Inj\n" % (NS, NS, P, NS, P))
json.dump(dict(tile_id=P, mod_prefix=M, anc_mod=M + "_Anc", data_mods=[M + "_CL99999"], part_mods=[M + "_" + n for n in pm], final_mod=M + "_Final"), open(os.path.join(a.out_dir, "%s_plan.json" % M), "w"), indent=1)
pr("N1 PIECE %s: %d leaves, %d N1 < 0, %d nodes, %d square theorems in %d modules, about %.0f processor-seconds of Lean, planned in %.0fs" % (P, len(units), sum(1 for n in nodes if n["kind"] == "out"), len(nodes), len(tasks), np_, sum(t[0] for t in tasks), time.time() - t00))
