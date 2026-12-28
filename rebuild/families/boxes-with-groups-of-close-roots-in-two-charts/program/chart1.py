"""chart1.py: the certificates of module boxes in the exchanged chart: x1 = 1/t, t1 = 1/x, s1 = 1/s, v1 = v/s. Two places change: the base without the test
1 - t^12 mu3h^2 /= 0, and the test of a half plane looks at 1/v in place of s/v."""
import inspect


def patch(k):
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
    src = inspect.getsource(g["build_c1_class_cert"]); a = "TK.tk_mul(P, Kd, Dc, sD, iv)"; assert src.count(a) == 1; exec(compile(src.replace(a, "iv"), "build_c1_class_cert_sw", "exec"), g)
