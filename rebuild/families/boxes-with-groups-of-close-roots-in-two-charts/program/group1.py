"""group1.py: the same integers as the Lean checks of a group of roots (TTRFar1.CL.*), chart (x, t), in the same order of operations.
The functions at the end only propose numbers; the checks decide.
  mainXT     t^56 * main(s, v)                       nodeRow   N_j, scaled product P_j, W_j and the test for delta_j
  locOK      location inequality for one radii vector (nearest factor c)     cellOK  one square of the s-plane"""
import os, sys, fractions, itertools
HERE = os.path.dirname(os.path.abspath(__file__))
import boxes
F = fractions.Fraction


class Kit:
    def __init__(s):
        s.g = vars(boxes); s.mp = s.g["mp"]; s.G = s.g["G"]; s.E = s.g["E"]; s.TK = s.g["TK"]; s.K = s.g["K"]; s.P = s.g["P"]; s.ONE = 1 << s.P
        s.cb = lambda D, f: s.g["to_cb_xy"](s.P, D, f)
        from tra1_mirror import cb_up, cb_lo2
        s.up = lambda D, f: cb_up(s.cb(D, f)); s.lo2 = lambda D, f: cb_lo2(s.cb(D, f))
        s.one = s.TK.tk_cst(s.P, False, 1); s.two = s.TK.tk_cst(s.P, False, 2)
        s.omg = s.G.tk_omg(); s.omg2 = s.G.tk_omg2()

    def ops(s, Kv, D):
        TK = s.TK; P = s.P
        mul = lambda a, b: TK.tk_mul(P, Kv, D, a, b)
        return mul, TK.tk_add, TK.tk_sub, (lambda a: mul(a, a)), (lambda a: mul(a, mul(a, a))), TK.tk_neg


def mainXT(k, Kv, D, bm, s, v):
    mul, add, sub, sq, cu, neg = k.ops(Kv, D); one = k.one
    A2, t2, t4, mu2, mu3h = bm["A2"], bm["t2"], bm["t4"], bm["mu2"], bm["mu3h"]
    t6 = sq(bm["t3"]); s2 = sq(s); v2 = sq(v); A22 = sq(A2); ot = add(one, t2); at = mul(A2, t2); oa = add(one, at)
    k1 = mul(cu(mul(sub(mul(A2, s2), v2), sub(one, A2))), sq(mu3h))
    k2 = mul(cu(mul(add(one, mul(t2, v2)), A2)), mul(ot, sq(mu2)))
    k3 = mul(cu(add(one, mul(at, s2))), oa)
    t4v2 = mul(t4, v2)
    e1 = mul(mul(ot, mu2), sub(one, mul(mul(t4, A22), s2)))
    e2 = mul(A2, sub(sub(mul(ot, sub(mul(mu3h, t4v2), one)), mul(mul(ot, mul(mu2, A2)), t4v2)),
                     mul(add(add(one, mu2), mul(t2, mu3h)), sub(t4v2, one))))
    e3 = mul(mul(mul(mu2, mu3h), mul(oa, ot)), sub(mul(A22, s2), v2))
    B = mul(mul(k1, k3), sq(mul(mul(mu2, A2), e2))); A = mul(mul(k1, k2), sq(e1)); C = mul(mul(k2, k3), sq(e3))
    tB = mul(t6, B); tA = mul(t6, A); vC = mul(v2, C)
    return add(sub(sq(mul(v2, tB)), mul(mul(k.two, mul(s2, v2)), mul(tB, add(tA, vC)))), sq(mul(s2, sub(tA, vC))))


def er_parts(k, Kv, D, bm, s, u23):
    mul, add, sub, sq, cu, neg = k.ops(Kv, D)
    return mul(mul(s, mul(bm["t3"], cu(u23))), sub(k.one, mul(mul(k.G.tk_pow4(Kv, D, bm["x"]), bm["t4"]), sq(s))))


def er_b(k, Kv, D, bm, s, v, u12):
    mul, add, sub, sq, cu, neg = k.ops(Kv, D)
    return mul(mul(mul(v, s), cu(u12)), sub(mul(k.G.tk_pow4(Kv, D, bm["x"]), sq(s)), sq(v)))


def er_c(k, Kv, D, bm, v, u13):
    mul, add, sub, sq, cu, neg = k.ops(Kv, D)
    return mul(mul(mul(v, mul(bm["x"], bm["t3"])), cu(u13)), sub(k.one, mul(bm["t4"], sq(v))))


def tree_stat(t, st=None):
    st = {} if st is None else st
    if t[0] == "split":
        for c in t[1]: tree_stat(c, st)
    elif t[0] == "kill":
        st["kill"] = st.get("kill", 0) + 1
        for q in t[1]["stat"]: st[q] = st.get(q, 0) + 1
    else:
        st[t[0]] = st.get(t[0], 0) + 1
        if t[0] == "FAIL": st.setdefault("first", (t[1], t[2], t[3]))
    return st
