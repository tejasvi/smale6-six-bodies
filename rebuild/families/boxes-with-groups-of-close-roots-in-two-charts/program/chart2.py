"""chart2.py: as chart1, both charts, with sharper tests of single roots."""
import inspect


def patch(k, sw=True):
    k.sw = sw
    g = k.g; TK = k.TK; G = k.G; P = k.P
    def base(Kv, Dc, x0, t0, bn):
        one = TK.tk_cst(P, False, 1); mul = lambda a, b: TK.tk_mul(P, Kv, Dc, a, b)
        x = TK.tk_add(TK.tk_ofPt(x0), G.tk_varX()); t = TK.tk_add(TK.tk_ofPt(t0), G.tk_varY()); x2 = G.tk_sq(Kv, Dc, x); x3 = G.tk_cube(Kv, Dc, x); t2 = G.tk_sq(Kv, Dc, t); t3 = G.tk_cube(Kv, Dc, t); t4 = G.tk_sq(Kv, Dc, t2); A2 = TK.tk_neg(x2)
        den = TK.tk_sub(one, mul(x3, t3)); invDen = G.make_inv_cand(Kv, Dc, den); iDen = G.cert_inv(Kv, Dc, den, invDen)
        if iDen is None: return None, None
        mu2 = mul(mul(TK.tk_neg(x), TK.tk_add(one, t3)), iDen); mu3h = mul(TK.tk_add(one, x3), iDen); S = TK.tk_add(TK.tk_add(one, mu2), mul(t2, mu3h)); invS = G.make_inv_cand(Kv, Dc, S); iS = G.cert_inv(Kv, Dc, S, invS)
        if iS is None: return None, None
        for f in (x, A2, TK.tk_sub(one, A2), TK.tk_add(one, t2), TK.tk_add(one, mul(A2, t2)), mu2, mu3h):
            if not G.cb_nz(g["to_cb_xy"](P, Dc, f)): return None, None
        return dict(x=x, t=t, t2=t2, t3=t3, t4=t4, A2=A2, mu2=mu2, mu3h=mu3h, w1=iS, w2=mul(mu2, iS), w3h=mul(mu3h, iS)), dict(invDen=invDen, invS=invS)
    g["eval_base_c1xt"] = base
    import group4 as V4
    def xkill(Kd, Dc, bmD, sD, vD, a, b, c, n3, n5, kp, kn):
        """the missing kill(s) of a class among reNeg / e3 / hol with q = N5 / N3 (Lean checkClassLeafX); None if one is still missing"""
        z = TK.cen(n3)
        if z[0] == z[1] and z[2] == z[3]: return None
        inv3 = G.make_inv_cand(Kd, Dc, n3); i3 = G.cert_inv(Kd, Dc, n3, inv3)
        if i3 is None: return None
        cb = lambda f: TK.tk_toCB(P, Dc, f); q = TK.tk_mul(P, Kd, Dc, n5, i3); kT = None; out = []
        for sg, have in ((1, kp), (-1, kn)):
            if have is not None: out.append(None); continue
            qq = q if sg > 0 else TK.tk_neg(q)
            if G.cb_reNeg(cb(qq)): out.append(("reNeg",)); continue
            if kT is None: kT = V4.cellK(k, Kd, Dc, bmD, sD, vD, a, b, c, i3)
            if G.cb_notNonnegReal(cb(kT)): out.append(("e3",)); continue
            if G.cb_notNonnegReal(cb(V4.cellG(k, Kd, Dc, bmD, kT, qq))): out.append(("hol",)); continue
            return None
        return dict(n3i=inv3, kp=out[0], km=out[1])
    g["XKILL"] = xkill
    src = inspect.getsource(g["build_c1_class_cert"]); a = "TK.tk_mul(P, Kd, Dc, sD, iv)"; assert src.count(a) == 1; src = src.replace(a, "iv") if sw else src
    a = '        if kp is None or kn is None:\n            return None, f"kill({kp},{kn})"\n'; assert src.count(a) == 1
    src = src.replace(a, """        if kp is None or kn is None:
            xx = XKILL(Kd, Dc, bmD, sD, vD, u12D, u13D, u23D, n3, n5, kp, kn)
            if xx is None: return None, f"kill({kp},{kn})"
            return dict(sC=sC, radS=radS, aInv=aInv, vCand=vCand, u12Cand=u12Cand, u13Cand=u13Cand, u23Cand=u23Cand, o11=oc, killPlus=kp or ("reNegN5N3",), killMinus=kn or ("reNegN5N3",), X=xx, _vB=vB, _sBox=sBox), "ok"
""")
    exec(compile(src, "build_c1_class_cert_sw2", "exec"), g)
