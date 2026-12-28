#
# kill k2_e3d (Lean C41T1.C2D.FarOpsV1 / FarV1, checkNodeClassesFar / boxCovered_accept_far). Where E3d fails only by its rounding part, F = |r|^24 / w3^2 * E3d is tried (mirror of C41T1.FAR.evalFar).
# A class accepted by it carries far = True; the writer then prints the node with the Far names. A node without such a class keeps its text.
TK = E.TK
_FAR = dict(on=False, hold=False, used=False); _FARN = dict(tried=0, used=0, classes=0)
_o_e3, _o_ph = G.eval_E3dDF, E.eval_PolyHolderRed
def _far_val(K, D, bm, s, v, x, y, w, r):
    P = G.P; mul = lambda p, q: TK.tk_mul(P, K, D, p, q); sq = lambda p: TK.tk_mul(P, K, D, p, p); cu = lambda p: TK.tk_mul(P, K, D, p, TK.tk_mul(P, K, D, p, p)); add, sub = TK.tk_add, TK.tk_sub; one = TK.tk_cst(P, False, 1); A2, A3, a2, a3 = bm["A2"], bm["A3"], bm["a2"], bm["a3"]
    g = mul(r, s); z = mul(r, v); g2, z2 = sq(g), sq(z); C = add(mul(add(mul(bm["w1"], g2), mul(bm["w2"], z2)), sq(r)), mul(bm["w3"], mul(g2, z2)))
    h13 = mul(mul(A2, sub(one, A3)), cu(mul(a3, mul(s, y)))); h23 = mul(sub(A3, A2), cu(mul(mul(a2, a3), mul(s, w)))); h12 = mul(mul(A3, sub(one, A2)), cu(mul(a2, mul(s, x)))); H = sub(add(h13, h23), h12)
    g3 = mul(g, g2); d = mul(A2, mul(g3, sub(mul(z, z2), g3))); return mul(cu(C), mul(sq(H), sq(G.tk_conj(d))))
def _e3(K, D, bm, s, v, x, y, w):
    f = _o_e3(K, D, bm, s, v, x, y, w)
    if not _FAR["on"] or _FAR["hold"] or G.cb_notNonnegReal(TK.tk_toCB(G.P, D, f)): return f
    r = TK.tk_inv(G.P, K, D, (s[0], [], 0)); _FARN["tried"] += 1
    if r is None: return f
    q = _far_val(K, D, bm, s, v, x, y, w, r)
    if not G.cb_notNonnegReal(TK.tk_toCB(G.P, D, q)): return f
    _FAR["used"] = True; _FARN["used"] += 1; return q
def _ph(*a, **k):
    h = _FAR["hold"]; _FAR["hold"] = True
    try: return _o_ph(*a, **k)
    finally: _FAR["hold"] = h
G.eval_E3dDF = _e3; E.eval_PolyHolderRed = _ph
_bcp_near = E.build_class_cert_prod
def _bcp_far(Dc, bmc, bmDc, hc, rt, GB_f, b0, polish_bn_fn=None, cap_rad=True, sC_override=None):
    keep = dict(_FAR); _FAR.update(on=polish_bn_fn is not None and "v" in b0 and ("t" in b0 or "u" in b0), used=False)      # not in the swap12 chart: its Lean check is the kit's
    try: r = _bcp_near(Dc, bmc, bmDc, hc, rt, GB_f, b0, polish_bn_fn=polish_bn_fn, cap_rad=cap_rad, sC_override=sC_override)
    finally: u = _FAR["used"]; _FAR.update(keep)
    if r[0] is not None and u: r[0]["far"] = True; _FARN["classes"] += 1
    return r
E.build_class_cert_prod = _bcp_far
