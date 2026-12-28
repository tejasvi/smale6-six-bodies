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
    return T

XD = 2
def cell_tree(Kv, D0, bmC, org, R, z, h, vguess, depth, maxd):
    """text of _C.cell_tree with XD more levels"""
    dx, dy = z[0] - z[1], z[2] - z[3]; ax, ay = max(abs(dx) - h, 0), max(abs(dy) - h, 0)
    if ax * ax + ay * ay >= R * R: return ("out",)
    c, why = cell_try(Kv, D0, bmC, org, z, h, vguess)
    if c is not None: return ("kill", c)
    if depth >= maxd + XD or h % 2: return ("FAIL", why)
    h2 = h // 2; ch = []
    for sx in (-1, 1):
        for sy in (-1, 1):
            re, im = dx + sx * h2, dy + sy * h2; t = cell_tree(Kv, D0, bmC, org, R, (max(re, 0), max(-re, 0), max(im, 0), max(-im, 0)), h2, vguess, depth + 1, maxd)
            if t[0] == "FAIL": return t
            ch.append(t)
    return ("split", ch)
_C.cell_try, _C.fbr, _C.leaf_lean, _C.cell_tree = cell_try, fbr, leaf_lean, cell_tree
def make_cl2(node):
    c = _B.make_cl2(node)
    if c is not None and _last["d"]:
        ND["sign_leaves" if _last["s"] else "direct_leaves"] += 1; vv = "2" if _last["s"] else "1"
        c["imports"] = list(c["imports"]) + ["C41T1.C2D.OpsV" + vv]; c["final_imports"] = list(c["final_imports"]) + ["C41T1.C2D.LeafV" + vv]
    return c
import atexit; atexit.register(lambda: print("[PAIR] direct kill: %s" % ND, flush=True))
