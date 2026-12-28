#!/usr/bin/env python3
"""program text"""
import hashlib, importlib.util, os, sys
_d = os.path.dirname(os.path.abspath(__file__))
def _load(fn, sha, name):
    p = os.path.join(_d, fn)
    with open(p, "rb") as fh: h = hashlib.sha256(fh.read()).hexdigest()[:16]
    if h != sha: sys.exit("REFUSED: %s sha256 prefix %s, expected %s" % (p, h, sha))
    s = importlib.util.spec_from_file_location(name, p); m = importlib.util.module_from_spec(s); s.loader.exec_module(m); return m
_B = _load("c41_gen_v4follow_cl2_v1.py", "4e8b6d14821a9ec0", "c41_gen_base")      # installs the follower, holds the pair rule
_C = _B._C; sign_pair = _B.sign_pair; N = _B.N; ND = dict(direct_squares=0, direct_leaves=0, sign_squares=0, sign_leaves=0)
_orig_cell, _orig_fbr, _orig_ll, _orig_make = _C.cell_try, _C.fbr, _C.leaf_lean, _C.make_cl2

def sign_kills(Kv, D, D0, bm, s, v, a, b, c):
    """mirror of C41T1.C2S.checkSgn for both global signs: kinds (kp, km) or None"""
    G, TK = _C.G, _C.TK; P = G.P; dr = lambda f: TK.tk_dropTo(P, D, f, 0); cb = lambda f: TK.tk_toCB(P, D0, f); mul = lambda x, y: TK.tk_mul(P, Kv, D0, x, y); out = []
    s0, v0 = dr(s), dr(v); n3 = G.eval_N3h(Kv, D0, bm, s0, v0)
    def hold(x, y, w):
        n5 = G.eval_N5h(Kv, D0, bm, s0, v0, x, y, w); Rh = G.tk_normSq(Kv, D0, n3); Sh = G.tk_normSq(Kv, D0, n5); Qh = G.tk_re(mul(n5, G.tk_conj(n3))); e3re = G.tk_re(G.eval_E3dDF(Kv, D0, bm, s0, v0, x, y, w))
        s12 = G.tk_sq(Kv, D0, G.tk_cube(Kv, D0, G.tk_normSq(Kv, D0, s0))); add, sub = TK.tk_add, TK.tk_sub; uM = add(add(mul(bm["w1"], bm["w2"]), mul(bm["w1"], bm["w3"])), mul(bm["w2"], bm["w3"])); c9 = TK.tk_cst(P, False, 9); c24 = TK.tk_cst(P, False, 24)
        w3Q = mul(bm["w3"], Qh); w32S = mul(G.tk_sq(Kv, D0, bm["w3"]), Sh); lhs = mul(e3re, add(Rh, mul(c9, w3Q))); rb = add(add(mul(uM, Rh), mul(c9, w3Q)), mul(c24, w32S)); return sub(lhs, mul(s12, G.tk_cube(Kv, D0, rb)))
    for sg in (1, -1):
        x, y, w = (dr(t if sg > 0 else TK.tk_neg(t)) for t in (a, b, c))
        if G.cb_reNeg(cb(mul(G.eval_N5h(Kv, D0, bm, s0, v0, x, y, w), G.tk_conj(n3)))): out.append("reNeg")
        elif G.cb_notNonnegReal(cb(G.eval_E3dDF(Kv, D0, bm, s0, v0, x, y, w))): out.append("e3")
        elif G.cb_reNeg(cb(hold(x, y, w))): out.append("hol")
        else: return None
    return tuple(out)

def cell_try(Kv, D0, bmC, org, z, h, vguess):
    r = _orig_cell(Kv, D0, bmC, org, z, h, vguess)
    if r[0] is not None: return r
    if not str(r[1]).startswith("branch") or not str(r[1]).endswith("u 111"): return r
    #
    G, TK, mp = _C.G, _C.TK, _C.mp; add, sub, neg = _C.add, _C.sub, _C.neg; tcb, nz, imnz, up, lo2 = _C.tcb, _C.cb_nz, _C.cb_imNz, _C.cb_up, _C.cb_lo2
    P = G.P; D = _C.cell_dev(D0, h); o = _C.Ops(Kv, D); mul, sq, cu = o.mul, o.sq, o.cu; s = add(org, TK.tk_ofPt(z)); s = add(s, ([], [(1 << P, 0, 0, 0)], 0)); val = lambda f: _C.ptv(TK.cen(f))
    def rs(T):
        w = val(T)
        if w == 0: return None, None
        c = G.make_rsqrt_cand(Kv, T, 1 / mp.sqrt(w)); return c, G.cert_rsqrt(Kv, D, T, c)
    rho = G.eval_rhoS(Kv, D, bmC, s); w = val(rho)
    if w == 0: return None, "v0"
    c0 = mp.cbrt(w); c0 = min([c0 * G.W1C ** k for k in range(3)], key=lambda x: abs(x - vguess)); vC = G.make_cbrt_cand(Kv, rho, c0); v0 = G.cert_cbrt(Kv, D, rho, vC)
    if v0 is None: return None, "v"
    A2, A3, a2, a3 = bmC["A2"], bmC["A3"], bmC["a2"], bmC["a3"]; A22 = sq(A2); A32 = sq(A3); s2 = sq(s); T23 = G.eval_T23(Kv, D, bmC, s); c23, u23 = rs(T23)
    if u23 is None: c23 = None
    e0A = mul(s, sub(A32, mul(A22, s2))); A = mul(e0A, cu(u23)) if u23 is not None else None; brs = []; st = []; nd = 0; ns = 0
    def big(a, b, p, T):
        ss = up(tcb(D, a)) + up(tcb(D, b)); t = up(tcb(D, T)); return ss * ss * (t * (t * t)) < lo2(tcb(D, p)) << (3 * P)
    for m, om in enumerate((None, G.tk_omg(), G.tk_omg2())):
        v = v0 if om is None else mul(om, v0); v2 = sq(v); T12 = G.eval_T12(Kv, D, bmC, s, v); T13 = G.eval_T13(Kv, D, bmC, v); (c12, u12), (c13, u13) = rs(T12), rs(T13)
        e0B = mul(mul(a3, mul(v, s)), sub(mul(A22, s2), v2)); e0C = mul(mul(a2, v), sub(A32, v2))
        B = mul(e0B, cu(u12)) if u12 is not None else None; C = mul(e0C, cu(u13)) if u13 is not None else None
        if u23 is not None and u12 is not None and u13 is not None:
            n3 = G.eval_N3h(Kv, D, bmC, s, v); den = mul(mul(a2, sub(A32, v2)), n3); fac = mul(mul(s, mul(A2, A3)), G.eval_DeltaNh(Kv, D, bmC, s, v)); v3 = cu(v); xc = mul(cu(a3), cu(u23)); done = False
            for kind, q in (("im", den), ("sg", n3), ("ss", n3)):
                w3 = val(q); c3 = ([[(0, 0, 0, 0)]], [], 0); i3 = None
                if w3 != 0: c3 = G.make_inv_cand(Kv, D, q); i3 = G.cert_inv(Kv, D, q, c3)
                ks = []
                for t12, t13 in ((1, 1), (1, -1), (-1, 1), (-1, -1)):
                    e = add(A, B) if t12 > 0 else sub(A, B); e = sub(e, C) if t13 > 0 else add(e, C)
                    if nz(tcb(D, e)): ks.append("ew"); continue
                    ua, ub = (u12 if t12 > 0 else neg(u12)), (u13 if t13 > 0 else neg(u13))
                    if i3 is not None and kind == "im" and imnz(tcb(D, mul(mul(fac, sub(mul(v3, cu(ua)), xc)), i3))): ks.append("im"); continue
                    if i3 is not None and kind in ("sg", "ss") and imnz(tcb(D, mul(G.eval_N5h(Kv, D, bmC, s, v, ua, ub, u23), i3))): ks.append("sg"); continue
                    if kind == "ss":
                        kk = sign_kills(Kv, D, D0, bmC, s, v, ua, ub, u23)
                        if kk is not None: ks.append(kk); continue
                    ks = None; break
                if ks is not None:
                    brs.append(("pats", c12, c13, c3, ks)); st.append("".join(k[0] for k in ks)); done = True; nd += "sg" in ks; ns += any(isinstance(k, tuple) for k in ks); break
            if done: continue
        if u12 is not None and u13 is not None and big(B, C, e0A, T23): brs.append(("big23", c12, c13)); st.append("b23"); continue
        if u23 is not None and u13 is not None and big(A, C, e0B, T12): brs.append(("big12", c13)); st.append("b12"); continue
        if u23 is not None and u12 is not None and big(A, B, e0C, T13): brs.append(("big13", c12)); st.append("b13"); continue
        return None, "branch %d u %s (direct kill tried)" % (m, "".join("01"[x is not None] for x in (u12, u13, u23)))
    ND["direct_squares"] += 1 if nd else 0; ND["sign_squares"] += 1 if ns else 0
    return dict(vC=vC, c23=c23, br=brs, st=st), None

_SG = "(TTRFar1.CL2.PatKill.sg TTRFar1.CL2.SgKill.e3 TTRFar1.CL2.SgKill.e3)"
_SS = "(TTRFar1.CL2.PatKill.sg (TTRFar1.CL2.SgKill.%s) (TTRFar1.CL2.SgKill.%s))"      # brackets: tells a sign-specific kill from the marker of the direct test
def fbr(b):
    if b[0] == "pats" and any(k == "sg" or isinstance(k, tuple) for k in b[4]):
        return "(TTRFar1.CL2.BrCert.pats %s %s %s %s)" % (_C.ftk(b[1]), _C.ftk(b[2]), _C.ftk(b[3]), " ".join(_SG if k == "sg" else (_SS % k if isinstance(k, tuple) else "TTRFar1.CL2.PatKill." + k) for k in b[4]))
    return _orig_fbr(b)

_last = dict(d=False, s=False)
def leaf_lean(L, nid, nm, rows=5):
    T = _orig_ll(L, nid, nm, rows); _last["d"] = any("PatKill.sg" in x for x in T["defs"]); _last["s"] = any("PatKill.sg (" in x for x in T["defs"])
    if _last["d"]:
        n0 = sum(c[1].count("TTRRow5.C2.checkC2Tree ") for c in T["checks"]); assert n0 >= 1 and T["term"].count("TTRRow5.C2.disc_of2 ") == n0, "text anchors of ttrRow5a's leaf changed"
        T["checks"] = [(a, b.replace("TTRRow5.C2.checkC2Tree ", "C41T1.C2S.checkC2TreeS " if _last["s"] else "C41T1.C2D.checkC2TreeD "), c) for a, b, c in T["checks"]]; T["term"] = T["term"].replace("TTRRow5.C2.disc_of2 ", "C41T1.C2S.disc_of2S " if _last["s"] else "C41T1.C2D.disc_of2D ")
    return _parts(L, nid, nm, T)

SQPART = int(os.environ.get("C41_SQPART", "60"))
def _cnt(t): return 1 if t[0] == "kill" else (sum(_cnt(x) for x in t[1]) if t[0] == "split" else 0)
def _parts(L, nid, nm, T):
    """discs with many squares: one check per quarter (recursively), joined in the term of the Final"""
    x = "c2x_%s" % nid; _last["p"] = False
    for i, t in enumerate(L["trees"]):
        if _cnt(t) <= SQPART or t[0] != "split": continue
        full = next(c for c in T["checks"] if c[0] == "%s_d%d" % (x, i)); chk = full[1].split(" ")[0]; tail = " TTRFar1.CL3.pt0 %d %s_t%d = true" % (L["facs"][i]["R"], x, i); assert full[1].endswith(tail), "text of a disc check changed"
        head = full[1][:-len(tail)]; spl = {"TTRRow5.C2.checkC2Tree": "C41T1.C2D.split2", "C41T1.C2D.checkC2TreeD": "C41T1.C2D.splitD", "C41T1.C2S.checkC2TreeS": "C41T1.C2D.splitS"}[chk]; defs, new = [], []
        def rec(u, z, h, name):
            if _cnt(u) <= SQPART or u[0] != "split":
                tn = "%s_t%d_%s" % (x, i, name); cn = "%s_d%d_r%s" % (x, i, name); defs.append("def %s : TTRFar1.CL2.CellTree := %s" % (tn, _C.ftree(u))); new.append((cn, "%s %s %d %s = true" % (head, z, h, tn), "by decide +kernel")); return cn
            assert h % 2 == 0; h2 = h // 2
            return "(%s (h := %d) (h2 := %d) (by decide +kernel) (by decide +kernel) %s)" % (spl, h, h2, " ".join(rec(c, "(TTRFar1.CL2.ptSh %s %s %s %d)" % (z, a, b, h2), h2, name + str(k)) for k, (c, (a, b)) in enumerate(zip(u[1], (("false", "false"), ("false", "true"), ("true", "false"), ("true", "true"))))))
        e = rec(t, "TTRFar1.CL3.pt0", L["facs"][i]["R"], "q"); d0 = [d for d in T["defs"] if d.startswith("def %s_t%d : " % (x, i))]; assert len(d0) == 1 and T["term"].count("%s_d%d)" % (x, i)) == 1
        T["defs"] = [d for d in T["defs"] if d is not d0[0]] + defs; T["checks"] = [c for c in T["checks"] if c is not full] + new; T["term"] = T["term"].replace("%s_d%d)" % (x, i), e + ")"); _last["p"] = True
    return T

XD = 2; SQMAX = int(os.environ.get("C41_SQMAX", "300")); _SQ = [0]
def cell_tree(Kv, D0, bmC, org, R, z, h, vguess, depth, maxd):
    """text of _C.cell_tree with XD more levels and at most SQMAX squares"""
    if depth == 0: _SQ[0] = 0
    dx, dy = z[0] - z[1], z[2] - z[3]; ax, ay = max(abs(dx) - h, 0), max(abs(dy) - h, 0)
    if ax * ax + ay * ay >= R * R: return ("out",)
    c, why = cell_try(Kv, D0, bmC, org, z, h, vguess)
    if c is not None:
        _SQ[0] += 1; return ("kill", c) if _SQ[0] <= SQMAX else ("FAIL", "too many squares")
    if depth >= maxd + XD or h % 2: return ("FAIL", why)
    h2 = h // 2; ch = []
    for sx in (-1, 1):
        for sy in (-1, 1):
            re, im = dx + sx * h2, dy + sy * h2; t = cell_tree(Kv, D0, bmC, org, R, (max(re, 0), max(-re, 0), max(im, 0), max(-im, 0)), h2, vguess, depth + 1, maxd)
            if t[0] == "FAIL": return t
            ch.append(t)
    return ("split", ch)
_C.cell_try, _C.fbr, _C.leaf_lean, _C.cell_tree = cell_try, fbr, leaf_lean, cell_tree
#
import inspect, math
FW = float(os.environ.get("C41_FOLD_FW", "0.20")); FA = 1.35; _FOLD = dict(pairs=[], bad=[]); NF = dict(nodes=0, too_wide=0, tried=0, made=0, seconds=0.0)
def fold_pair(a, b):
    """two roots of ONE branch (same signs of u12, u13, u23, same cube root v) that lie near each other compared with their size"""
    if any(abs(a[m] - b[m]) > 0.5 * min(abs(a[m]), abs(b[m])) for m in (2, 3, 4)): return False
    return abs(a[0] - b[0]) < 0.35 * min(abs(a[0]), abs(b[0])) and abs(a[1] - b[1]) < 0.6 * min(abs(a[1]), abs(b[1]))
def _ev(bn, s, q):
    mp, G = _C.mp, _C.G; w = mp.cbrt(-(bn["mu2"] * bn["A2"] * s ** 3 + bn["mu3"] * bn["A3"])); v = min([w * G.W1C ** k for k in range(3)], key=lambda z: abs(z - q[0]))
    ew, dw, a, b, c = G.eval_num(s, v, bn["mu2"], bn["mu3"], bn["a2"], bn["a3"], bn["A2"], bn["A3"], bn["sg3"], q[1], q[2], q[3]); return ew, dw, (v, a, b, c)
def pair_solve(bn, c, d, q, it=40):
    """both zeros near c +- sqrt(d) by Newton for F1 = (f(+) + f(-)) / 2, F2 = (f(+) - f(-)) / (2 r), which are smooth in (c, d); q = (v, u12, u13, u23) near the pair"""
    mp = _C.mp
    for k in range(it):
        if d == 0: d = mp.mpf("1e-60")
        r = mp.sqrt(d); f1, g1, qa = _ev(bn, c + r, q); f2, g2, qb = _ev(bn, c - r, q); F1, F2 = (f1 + f2) / 2, (f1 - f2) / (2 * r)
        a11, a12, a21, a22 = (g1 + g2) / 2, (g1 - g2) / (4 * r), (g1 - g2) / (2 * r), (g1 + g2) / (4 * d) - (f1 - f2) / (4 * d * r); det = a11 * a22 - a12 * a21
        if det == 0: return None
        dc, dd = (F1 * a22 - F2 * a12) / det, (a11 * F2 - a21 * F1) / det; c, d = c - dc, d - dd; q = tuple((x + y) / 2 for x, y in zip(qa, qb))
        if abs(dc) < abs(c) * mp.mpf("1e-50") and abs(dd) < abs(c) ** 2 * mp.mpf("1e-60"):
            r = mp.sqrt(d); _, _, qa = _ev(bn, c + r, q); _, _, qb = _ev(bn, c - r, q); return c, d, q, (c + r,) + qa, (c - r,) + qb
    return None
def pair_vals(ra, rb, BN):
    """values of both roots at all grid points: continuation in (c, d) from the nearest grid point already done; None when a step does not converge"""
    mp, G = _C.mp, _C.G; n = len(G.GRID); done = {}; order_ = sorted(range(n), key=lambda g: G.GRID[g][0] ** 2 + G.GRID[g][1] ** 2)
    with mp.workdps(max(mp.mp.dps, 110)):
        st = ((ra[0] + rb[0]) / 2, ((ra[0] - rb[0]) / 2) ** 2, tuple((x + y) / 2 for x, y in zip(ra[1:5], rb[1:5])))
        for g in order_:
            if done: j = min(done, key=lambda k: (G.GRID[k][0] - G.GRID[g][0]) ** 2 + (G.GRID[k][1] - G.GRID[g][1]) ** 2); st = done[j][:3]
            x = pair_solve(BN[g], *st)
            if x is None: return None
            done[g] = x
    return [done[g][3] for g in range(n)], [done[g][4] for g in range(n)]
def _vals(b, rts, K, BN, tab):
    vals = [None] * len(rts); mp = _C.mp; inf = set(); bad = None
    for i, j in _FOLD["pairs"]:
        p = pair_vals(rts[i], rts[j], BN)
        if p is None: return vals, "pair follower"
        vals[i], vals[j] = p; inf |= {i, j}
    for k, q in enumerate(rts):
        if k in inf: continue
        ser = _C.series_root(b, q, K)
        if ser is None: return vals, "slope"
        v, w = _C.grid_root(ser, BN, tab); vals[k] = v
        if not w < mp.mpf(10) ** -20: return vals, "follower step %s" % mp.nstr(w, 3)
    return vals, None
def _anc_near(f, ancs, uc, vc):
    """distance from the middle of the pair to the nearest certified root (centre polynomials of the ancestors at the box centre)"""
    pv = _C.ptv; mp = _C.mp; m = mp.mpf(1)
    for a in ancs: m = min(m, abs(_C.poly_val(a[2], uc - pv(a[0]).real, vc - pv(a[1]).real) - f["c0"]))
    return m
def _isf(f): return tuple(sorted(f["idx"])) in _FOLD["pairs"]
def _nb_cap(f, ancs, uc, vc): return _anc_near(f, ancs, uc, vc) if _isf(f) else _C.mp.mpf("0.1")
def _rf(f, m): return max(FA * f["hd"], min(3 * f["hd"], m / 3), m / 40) if _isf(f) else min(max(3 * f["hd"], m / 40), m / 5)
def _off(f): return 2 * f["Rf"]
def _glist(hd, m): return [1.3, 1.5, 1.75, 2.1, 2.6] + ([g for g in (3.5, 5.0, 7.0, 10.0, 14.0, 20.0, 30.0, 45.0, 70.0, 110.0, 180.0) if g * hd <= float(m) / 3] if m else [])
def _plan(f, facs, ancs, uc, vc, hc):
    """disc radius and node offsets of a fold pair: the arrangement with the smallest bound of loc_cert (for this pair alone)"""
    mp = _C.mp; pv = _C.ptv; cc = _C.poly_val; P2 = _C.G.TWO_P; c = f["c0"]; Z = []; mv = 0.0; sh = float(abs(cc(f["c"], hc, 0) - cc(f["c"], 0, 0)) + abs(cc(f["c"], 0, hc) - cc(f["c"], 0, 0))); f["shift"] = sh
    for a in ancs:
        X, Y = uc - pv(a[0]).real, vc - pv(a[1]).real; z = cc(a[2], X, Y); Z.append((complex(z - c), float(abs(cc(a[2], X + hc, Y) - z) + abs(cc(a[2], X, Y + hc) - z)) + mv, float(mp.mpf(a[3]) / P2)))
    n = 3 if f is facs[-1] else 2; hd = float(mp.sqrt(mp.mpf(_C.up(f["D"], f["d"])) / P2)); hd = max(hd, float(f["hd"])); f["hu"] = hd; d0 = hd * hd; best = None; w = [complex(math.cos(2 * math.pi * k / 36), math.sin(2 * math.pi * k / 36)) for k in range(36)]
    for g in _glist(hd, f.get("m")):
        R = g * hd
        for r in (1.0, 1.2, 1.45, 1.8, 2.3, 3.0):
            for k in range(36 // n):
                o = [r * R * w[(k + 36 // n * i) % 36] for i in range(n)]; e = []
                for x in o: q = [(m, rd, max(abs(x - z), 1e-9)) for z, m, rd in Z]; ld = sum(m / t for m, _, t in q); e.append((sum(rd / t for _, rd, t in q) + ld ** 5 / 120 + 1e-7) * ((abs(x) + sh) ** 2 + d0))
                Q = sum(e[a] * math.prod((R + abs(o[b]) + sh) / abs(o[a] - o[b]) for b in range(n) if b != a) for a in range(n)) / (R * R - d0) / (R if n == 2 else 1.0)
                if best is None or Q < best[0]: best = (Q, g, o, Q)
        if best[0] < 0.25: break
    f["plan"] = best
def _rf2(f, facs, ancs, uc, vc, hc, m, D):
    if not _isf(f): return _rf(f, m)
    if not f["hd"] > 0: return m / 40
    f["D"] = D; f["m"] = m; _plan(f, facs, ancs, uc, vc, hc); return _C.mp.mpf(f["plan"][1] * f["hu"])
def _nodes(facs, nodes, ancs, uc, vc, hc):
    for f in facs:
        if not _isf(f) or f.get("plan") is None: continue
        for x, o in zip([x for x in nodes if x["f"] is f], f["plan"][2]): x["off"] = _C.ptv(_C.G.ptc(_C.mp.mpc(o))); x["load"] = f["plan"][3]
def _fixed(): return bool(_FOLD["pairs"])
def _nz(nd):
    """program text"""
    return _C.tkc(nd["f"]["c0"] + nd["off"]) if _fixed() else _C.add(nd["f"]["c"], _C.tkc(nd["off"]))
def _pairs(vals):
    """fold pairs as given, the other deferred roots by _C.pair_up"""
    fp = [(max(p), min(p)) for p in _FOLD["pairs"]]; rest = [k for k in range(len(vals)) if not any(k in p for p in fp)]; r = [tuple(rest[k] for k in p) for p in _C.pair_up([vals[k][0][0] for k in rest])] if rest else []; return fp + r
def _patch(fn, edits):
    src = inspect.getsource(fn)
    for a, b in edits:
        assert src.count(a) == 1, "anchor found %d times in %s: %r" % (src.count(a), fn.__name__, a[:70]); src = src.replace(a, b)
    exec(compile(src, _C.__file__ + ":" + fn.__name__ + "(fold patch)", "exec"), _C.__dict__)
_C.__dict__.update(_c41_vals=_vals, _c41_nb_cap=_nb_cap, _c41_rf=_rf, _c41_off=_off)
def _say(facs, nodes, log):
    mp = _C.mp; k = lambda x: mp.nstr(x, 3)
    if _FOLD["pairs"]: log("    [FOLD] " + "; ".join("pair %s s %s hd %s next root %s singular %s R %s node offset %s" % (f["idx"], mp.nstr(f["c0"], 5), k(f["hd"]), k(f["nb"]), k(f["sing"]), k(f["Rf"]), " ".join("%s(%.2g)" % (k(abs(n["off"])), n.get("load", -1)) for n in nodes if n["f"] is f)) for f in facs))
def _pp(D, PP):
    mp, G = _C.mp, _C.G; b = _C.to_xy(D, PP); return "node product (centre %s, error %s)" % (mp.nstr(abs(_C.ptv(b[:4])), 3), mp.nstr(mp.mpf(b[4]) / G.TWO_P, 3))
_C.__dict__.update(_c41_say=_say, _c41_pp=_pp, _c41_nodes=_nodes, _c41_rf2=_rf2, _c41_pairs=_pairs, _c41_nz=_nz, _c41_fixed=_fixed)
_patch(_C.node_row, [('return None, "node product"', 'return None, _c41_pp(D, PP)')])
_patch(_C.cluster_leaf, [('    for nd in nodes: nd["z"] = add(nd["f"]["c"], tkc(nd["off"]))\n', '    _c41_nodes(facs, nodes, ancs, uc, vc, hc)\n    for nd in nodes: nd["z"] = _c41_nz(nd)\n    _c41_say(facs, nodes, log)\n'), ('zc = [fg[g][0][0] for g in RG]', 'zc = [facs[0]["c0"] if _c41_fixed() else fg[g][0][0] for g in RG]'), ('nd["pp"] = [PPn(g, fg[g][fi][0] + nd["off"]) for g in RG]', 'nd["pp"] = [PPn(g, (nd["f"]["c0"] if _c41_fixed() else fg[g][fi][0]) + nd["off"]) for g in RG]'), ('if t[0] != "FAIL": break', 'if t[0] != "FAIL" or "many" in str(t[1]): break'), ('+ [mp.mpf("0.1")])', '+ [_c41_nb_cap(f, ancs, uc, vc)])'), ('f["Rf"] = min(max(3 * f["hd"], min(nb, sg) / 40), min(nb, sg) / 5)', 'f["Rf"] = _c41_rf2(f, facs, ancs, uc, vc, hc, min(nb, sg), D)'), ('prs = pair_up([v[0][0] for v in vals])', 'prs = _c41_pairs(vals)'), ('if f["two"] and f["Rf"] < 1.3 * f["hd"]:', 'if f["two"] and f["Rf"] < 1.29 * f["hd"]:'), ('off=ptv(G.ptc(2 * f["Rf"] * mp.exp(', 'off=ptv(G.ptc(_c41_off(f) * mp.exp(')])
_patch(_C.make_leaf, [("""            for q in rts:
                ser = series_root(b, q, K)
                if ser is None: bad = "slope"; break
                v, w = grid_root(ser, BN, tab); vals.append(v)
                if not w < mp.mpf(10) ** -20: bad = "follower step %s" % mp.nstr(w, 3); break
""", """            vals, bad = _c41_vals(b, rts, K, BN, tab)
""")])
_sign_pair = sign_pair
def sign_pair(a, b, sep=_B.SEP):      # used by the emitter wrapper (partner of a deferred root is deferred too): sign pairs as before, and fold pairs
    return _sign_pair(a, b, sep) or fold_pair(a, b)
_WHY = []; _ml = _C.make_leaf
def _make_leaf(*a, **k):
    L, why = _ml(*a, **k); _WHY[:] = why or []; return L, why
_C.make_leaf = _make_leaf
def pair_make(node):
    """as _B.make_cl2, but the pairs may be fold pairs too; a fold pair that is too wide for its surroundings costs only a few Newton steps at the corners"""
    E = sys.modules["emit_c41_tile_v1"]
    if _C.G is None: _C.attach(E.G)
    N["asked"] += 1; r = list(node["deferred"]); left = list(range(len(r))); folds = []; mp = _C.mp
    while left:
        i = left.pop(0); j = next((k for k in sorted(left, key=lambda k: abs(r[k][0] - r[i][0])) if _sign_pair(r[i], r[k]) or fold_pair(r[i], r[k])), None)
        if j is None: N["not_pairs"] += 1; return None
        left.remove(j)
        if not _sign_pair(r[i], r[j]): folds.append((i, j))
    _FOLD["pairs"] = folds
    if folds:
        import time; t0 = time.time(); NF["nodes"] += 1; uc, vc, hc = mp.mpf(node["uc"]), mp.mpf(node["vc"]), mp.mpf(node["hc"]); sg3, tv = bool(node["sg3"]), bool(node["use_tv"])
        with mp.workdps(max(mp.mp.dps, 110)):
            for i, j in folds:
                c0 = (r[i][0] + r[j][0]) / 2; st = (c0, ((r[i][0] - r[j][0]) / 2) ** 2, tuple((x + y) / 2 for x, y in zip(r[i][1:5], r[j][1:5]))); hd = mp.mpf(0); lim = min([mp.mpf(FW) * abs(c0)] + [mp.mpf("0.80") * w for w in _FOLD["bad"]]); ok = True
                for du, dv in ((0, 0), (1, 1), (1, -1), (-1, 1), (-1, -1)):
                    x = pair_solve(E.base_mode_num(uc + du * hc, vc + dv * hc, sg3, tv), *st)
                    if x is None: ok = False; break
                    hd = max(hd, abs(mp.sqrt(x[1])))
                    if hd > lim: ok = False; break
                if not ok: NF["too_wide"] += 1; NF["seconds"] += time.time() - t0; return None
        NF["tried"] += 1
    N["tried"] += 1; c = _C.make_cl2(node)
    if folds:
        NF["seconds"] += time.time() - t0; NF["made"] += c is not None
        if c is None and any("cell" in str(w) for w in _WHY): _FOLD["bad"].append(hd)      # the squares fail: a matter of the width of the pair, not of the box
    if c is not None: N["made"] += 1
    return c

def make_cl2(node):
    c = pair_make(node)
    if c is not None and _last.get("p"): c["final_imports"] = list(c["final_imports"]) + ["C41T1.C2D.SplitV1"]
    if c is not None and _last["d"]:
        ND["sign_leaves" if _last["s"] else "direct_leaves"] += 1; vv = "2" if _last["s"] else "1"
        c["imports"] = list(c["imports"]) + ["C41T1.C2D.OpsV" + vv]; c["final_imports"] = list(c["final_imports"]) + ["C41T1.C2D.LeafV" + vv]
    return c
# ---------------------------------------------------------------- root tracker
_FL = _B._F; NT = dict(tracked=0, failed=0, steps=0)
def _newton2(bn, q):
    """two Newton steps; returns (root, first step, second step) or None"""
    G, mp = _FL._S["G"], _FL.mp; s, v, a, b, c = q; st = []
    for _ in range(2):
        w = mp.cbrt(-(bn["mu2"] * bn["A2"] * s ** 3 + bn["mu3"] * bn["A3"])); v = min([w * G.W1C ** k for k in range(3)], key=lambda z: abs(z - v)); ew, dw, a, b, c = G.eval_num(s, v, bn["mu2"], bn["mu3"], bn["a2"], bn["a3"], bn["A2"], bn["A3"], bn["sg3"], a, b, c)
        if dw == 0: return None
        s = s - ew / dw; st.append(abs(ew / dw))
    return (s, v, a, b, c), st[0], st[1]
def _track(E, rt, uf, vf, ut, vt, sg3, tv, min_dt=2.0 ** -14):
    mp = _FL.mp; uf, vf, ut, vt = (mp.mpf(x) for x in (uf, vf, ut, vt)); t = 0.0; dt = 0.125; q = tuple(mp.mpc(x) for x in rt); old = None; n = 0
    while t < 1:
        t1 = min(1.0, t + dt); bn = E.base_mode_num(uf + (ut - uf) * t1, vf + (vt - vf) * t1, sg3, tv); g = q if old is None else tuple(x + (x - y) * ((t1 - t) / (t - old[0])) for x, y in zip(q, old[1])); r = _newton2(bn, g); n += 1
        ok = r is not None and (r[1] < 1e-3 * abs(q[0]) if r[1] < 1e-12 * abs(q[0]) else (r[2] < 0.05 * r[1] and r[1] < 0.02 * abs(q[0])))
        if ok and all(abs(x - y) < 0.3 * abs(y) for x, y in zip(r[0], g)): old = (t, q); q = r[0]; t = t1; dt = min(0.25, dt * 1.6)
        else:
            dt /= 2
            if dt < min_dt or n > 4000: NT["failed"] += 1; return None
    NT["tracked"] += 1; NT["steps"] += n; q, st = _FL.newton_num(E.base_mode_num(ut, vt, sg3, tv), q, mp.mpf("1e-45"), 8); return q if st < mp.mpf("1e-40") else None
def _children(s, u_from, v_from, u_to, v_to, sg3, use_tv, prev):
    """text of Follower.children (v4) with the tracker before the emitter's own steps"""
    E = s.E; sure = True; mp = _FL.mp
    with mp.workdps(max(mp.mp.dps, 75)):
        nd = s.node(E.base_mode_num(u_from, v_from, sg3, use_tv), None); out = []; bn = E.base_mode_num(u_to, v_to, sg3, use_tv); X, Y = mp.mpf(u_to) - mp.mpf(u_from), mp.mpf(v_to) - mp.mpf(v_from); same = lambda a, b: abs(a[0] - b[0]) < abs(a[0]) * mp.mpf("1e-20") and abs(a[1] - b[1]) < abs(a[1]) * mp.mpf("1e-20")
        for rt in prev:
            ser = s.series(nd, rt) if nd is not None else None; q = None
            if ser is not None:
                try:
                    pr = tuple(_FL._poly(f, X, Y) for f in ser); q, st = _FL.newton_num(bn, pr, mp.mpf("1e-45"), 8)
                    if not st < mp.mpf("1e-40"): q = None
                    elif abs(q[0] - pr[0]) > 0.02 * abs(pr[0] - rt[0]) + abs(q[0]) * mp.mpf("1e-12") or abs(q[1] - pr[1]) > 0.02 * abs(pr[1] - rt[1]) + abs(q[1]) * mp.mpf("1e-12"): q = None; NT["far"] = NT.get("far", 0) + 1
                except Exception as e: q = None; s.err("child", e)
            if q is not None and any(same(q, o) for o in out): q = None      # the series ran to a root that is taken already
            if q is None:
                try: q = _track(E, rt, u_from, v_from, u_to, v_to, sg3, use_tv)
                except Exception as e: q = None; s.err("track", e)
            if q is None: sure = False; s.n["own_root_step"] += 1; q = s.ref(u_from, v_from, u_to, v_to, sg3, use_tv, [rt])[0]
            out.append(q)
        if any(same(out[i], out[j]) for i in range(len(out)) for j in range(i)): sure = False
    if sure: s.n["nodes_followed"] += 1; s.kept[(mp.nstr(mp.mpf(u_to), 30), mp.nstr(mp.mpf(v_to), 30))] = out
    return out
_FL.Follower.children = _children
_E0 = sys.modules.get("emit_c41_tile_v1")
if _E0 is not None and getattr(_E0, "_C41_FOLLOWER", None) is not None: _E0.refine_roots_cont = _E0._C41_FOLLOWER.children
import atexit; atexit.register(lambda: print("[TRACK] %s" % NT, flush=True))
import atexit; atexit.register(lambda: print("[PAIR] direct kill: %s, fold pairs: %s" % (ND, NF), flush=True))
