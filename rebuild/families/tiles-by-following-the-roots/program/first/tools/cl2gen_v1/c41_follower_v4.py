#!/usr/bin/env python3
"""program text"""
import os, sys, time
import mpmath as mp
_S = dict(E=None, G=None, TK=None)
D00 = (0, 0, [])


def _noE(f): return (f[0], f[1], 0)
def _ptv(a): return mp.mpc(a[0] - a[1], a[2] - a[3]) / _S["G"].ONE


class _Tab:
    """values of polynomials at the grid points"""
    def __init__(s, h, K): s.pw = [[[(gu * h) ** (d - j) * (gv * h) ** j for j in range(d + 1)] for d in range(K + 1)] for gu, gv in _S["G"].GRID]
    def at(s, f, gi):
        r = mp.mpc(0); pw = s.pw[gi]
        for d, row in enumerate(f[0]):
            for j, a in enumerate(row): r += _ptv(a) * pw[d][j]
        return r


def _poly(f, X, Y):
    r = mp.mpc(0)
    for d, row in enumerate(f[0]):
        for j, a in enumerate(row):
            if a != (0, 0, 0, 0): r += _ptv(a) * X ** (d - j) * Y ** j
    return r


def series_root(b, rt, K):
    """Taylor polynomials (s, v, u12, u13, u23) of order K of the root rt over the box with base models b (without error parts)"""
    G, TK = _S["G"], _S["TK"]; s0, v0, a0, b0, c0 = rt; s = TK.tk_ofPt(G.ptc(s0)); ords = [K]
    while ords[0] > 1: ords.insert(0, ords[0] // 2)
    def parts(Kv, s):
        v = _noE(G.make_cbrt_cand(Kv, _noE(G.eval_rhoS(Kv, D00, b, s)), v0))
        return v, [_noE(G.make_rsqrt_cand(Kv, _noE(T), x)) for T, x in ((G.eval_T12(Kv, D00, b, s, v), a0), (G.eval_T13(Kv, D00, b, v), b0), (G.eval_T23(Kv, D00, b, s), c0))]
    for Kv in ords:
        v, u = parts(Kv, s); dw = G.eval_EwSlope(Kv, D00, b, s, v, *u)
        if dw is None: return None
        s = _noE(TK.tk_sub(s, TK.tk_mul(G.P, Kv, D00, G.make_inv_cand(Kv, D00, _noE(dw)), _noE(G.eval_EwClean(Kv, D00, b, s, v, *u)))))
    v, u = parts(K, s); return (s, v, *u)


def newton_num(bn, q, tol, itmax):
    """Newton at one point (base numbers bn) until the step is below tol |s|; returns the root and the last relative step"""
    G = _S["G"]; s, v, a, b, c = q
    def near(s, v): u = mp.cbrt(-(bn["mu2"] * bn["A2"] * s ** 3 + bn["mu3"] * bn["A3"])); return min([u * G.W1C ** k for k in range(3)], key=lambda z: abs(z - v))
    for _ in range(itmax):
        v = near(s, v); ew, dw, a, b, c = G.eval_num(s, v, bn["mu2"], bn["mu3"], bn["a2"], bn["a3"], bn["A2"], bn["A3"], bn["sg3"], a, b, c); s = s - ew / dw; st = abs(ew / dw) / abs(s)
        if st < tol: break
    v = near(s, v); _, _, a, b, c = G.eval_num(s, v, bn["mu2"], bn["mu3"], bn["a2"], bn["a3"], bn["A2"], bn["A3"], bn["sg3"], a, b, c); return (s, v, a, b, c), st


class Follower:
    def __init__(s, E):
        s.E = E; s.nodes = {}; s.bcp, s.ref, s.res = E.build_class_cert_prod, E.refine_roots_cont, E.resync_missing_roots; s.kept = {}; s.cur = None; s.n = dict(classes=0, ok=0, own_centre_fit=0, nodes_followed=0, own_root_step=0, solves_saved=0, own_solves=0); s.sec = 0.0; s.why = {}; s.errs = {}
    def node(s, b0, hc, bmc=None):
        key = (mp.nstr(b0.get("t", b0.get("u")), 30), mp.nstr(b0["v"], 30))
        if key not in s.nodes:
            if bmc is None: return None
            for k in [k for k, v in s.nodes.items() if v["hc"] <= hc]: del s.nodes[k]      # the tree is walked depth first: nodes of this size or smaller are finished
            s.nodes[key] = dict(hc=hc, b={k: (_noE(v) if isinstance(v, tuple) else v) for k, v in bmc.items()}, BN=None, tab=_Tab(hc, _S["G"].K), ser={}, cc={}, key=key, t0=time.time())
            s.line(); s.cur = s.nodes[key]
        return s.nodes[key]
    def err(s, where, e):
        k = "%s: %s" % (where, repr(e)[:120]); s.errs[k] = s.errs.get(k, 0) + 1
        if s.errs[k] == 1 and len(s.errs) < 8: print("[FOLLOW] ERROR %s" % k, flush=True)
    def line(s):
        c = s.cur
        if c is not None and c["cc"]: ok = sum(1 for r in c["cc"].values() if r[0] is not None); print("[FOLLOW] node h 2^-%d (%s, %s): %d of %d classes, %.0fs" % (int(mp.nint(-mp.log(c["hc"], 2))), c["key"][0][:14], c["key"][1][:14], ok, len(c["cc"]), time.time() - c["t0"]), flush=True)
    def series(s, nd, rt):
        k = mp.nstr(rt[0], 25) + mp.nstr(rt[1], 12)
        if k not in nd["ser"]:
            try: nd["ser"][k] = series_root(nd["b"], tuple(mp.mpc(x) for x in rt), _S["G"].K)
            except Exception as e: nd["ser"][k] = None; s.err("series", e)
        return nd["ser"][k]
    def build(s, Dc, bmc, bmDc, hc, rt, GB_f, b0, polish_bn_fn=None, cap_rad=True, sC_override=None):
        if sC_override is not None or polish_bn_fn is None or "v" not in b0 or not ("t" in b0 or "u" in b0):      # (last two: swap12 chart) the original function
            return s.bcp(Dc, bmc, bmDc, hc, rt, GB_f, b0, polish_bn_fn=polish_bn_fn, cap_rad=cap_rad, sC_override=sC_override)
        G = _S["G"]; t0 = time.time(); sC = None; nd = s.node(b0, hc, bmc); ck = (mp.nstr(rt[0], 25), mp.nstr(rt[1], 12), bool(cap_rad), G.Kd)
        if ck in nd["cc"]: return nd["cc"][ck]
        s.n["classes"] += 1
        with mp.workdps(max(mp.mp.dps, int(G.P * 0.30103) + 35)):
            ser = s.series(nd, rt)
            if ser is not None:
                if nd["BN"] is None: nd["BN"] = [polish_bn_fn(gu, gv) for gu, gv in G.GRID]
                try:
                    vals = []
                    for gi in range(len(G.GRID)):
                        q, st = newton_num(nd["BN"][gi], tuple(nd["tab"].at(f, gi) for f in ser), mp.mpf("1e-22"), 4)
                        if not st < 1e-16: vals = None; break
                        vals.append(q[0])
                    if vals: sC = G.fit_tk(vals, hc)
                except Exception as e: sC = None; s.err("centre fit", e)
        s.sec += time.time() - t0
        if sC is None: s.n["own_centre_fit"] += 1; r = s.bcp(Dc, bmc, bmDc, hc, rt, GB_f, b0, polish_bn_fn=polish_bn_fn, cap_rad=cap_rad)
        else: r = s.bcp(Dc, bmc, bmDc, hc, rt, GB_f, b0, polish_bn_fn=polish_bn_fn, cap_rad=cap_rad, sC_override=sC)
        if r[0] is not None: s.n["ok"] += 1
        else: k = "h%d %s%s" % (int(mp.nint(-mp.log(hc, 2))), r[1], "" if sC is not None else " (own fit)"); s.why[k] = s.why.get(k, 0) + 1
        nd["cc"][ck] = r; return r
    def children(s, u_from, v_from, u_to, v_to, sg3, use_tv, prev):
        E = s.E; sure = True
        with mp.workdps(max(mp.mp.dps, 75)):
            nd = s.node(E.base_mode_num(u_from, v_from, sg3, use_tv), None); out = []; bn = E.base_mode_num(u_to, v_to, sg3, use_tv); X, Y = mp.mpf(u_to) - mp.mpf(u_from), mp.mpf(v_to) - mp.mpf(v_from)
            for rt in prev:
                ser = s.series(nd, rt) if nd is not None else None; q = None
                if ser is not None:
                    try:
                        q, st = newton_num(bn, tuple(_poly(f, X, Y) for f in ser), mp.mpf("1e-45"), 8)
                        if not st < mp.mpf("1e-40"): q = None
                    except Exception as e: q = None; s.err("child", e)
                if q is None: sure = False; s.n["own_root_step"] += 1; q = s.ref(u_from, v_from, u_to, v_to, sg3, use_tv, [rt])[0]      # this root only: the emitter's own steps
                out.append(q)
            if any(abs(out[i][0] - out[j][0]) < abs(out[i][0]) * mp.mpf("1e-20") and abs(out[i][1] - out[j][1]) < abs(out[i][1]) * mp.mpf("1e-20") for i in range(len(out)) for j in range(i)): sure = False
        if sure: s.n["nodes_followed"] += 1; s.kept[(mp.nstr(mp.mpf(u_to), 30), mp.nstr(mp.mpf(v_to), 30))] = out
        return out
    def resync(s, uc, vc, sg3, use_tv, ancs):
        k = (mp.nstr(mp.mpf(uc), 30), mp.nstr(mp.mpf(vc), 30))
        if k in s.kept: s.n["solves_saved"] += 1; return s.kept[k]
        s.n["own_solves"] += 1; return s.res(uc, vc, sg3, use_tv, ancs)
    def report(s): s.line(); print("[FOLLOW] %s, %.0fs in the follower; errors %s; refused classes by box size and reason: %s" % (s.n, s.sec, s.errs, dict(sorted(s.why.items(), key=lambda x: -x[1])[:24])), flush=True)


def install(E):
    if getattr(E, "_C41_FOLLOWER", None) is not None: return E._C41_FOLLOWER
    _S.update(E=E, G=E.G, TK=E.G.TK); f = Follower(E); E.build_class_cert_prod = f.build; E.refine_roots_cont = f.children; E.resync_missing_roots = f.resync; E._C41_FOLLOWER = f
    import atexit; atexit.register(f.report); print("[FOLLOW] series follower c41_follower_v4 installed (P %d, order %d)" % (E.G.P, E.G.K), flush=True); return f


def make_cl2(node): return None      # interface of c41_emit_cl2_v1.py: no cluster leaf


if os.environ.get("C41_FOLLOW") == "1" and "emit_c41_tile_v1" in sys.modules: install(sys.modules["emit_c41_tile_v1"])
