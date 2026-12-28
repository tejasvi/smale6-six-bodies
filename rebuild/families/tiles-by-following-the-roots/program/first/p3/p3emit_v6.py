#!/usr/bin/env python3
# The emitter emit_c41_tile_v1.py with two numerical parts replaced: the roots at the centre come from the Aberth iteration of c41_emit_aberth_v2.py, and a root
# is followed over a square and to the next one by its Taylor polynomials (c2kit_v1.py). Every certificate is computed by the code of the emitter itself.
import hashlib, importlib.util, math, os, sys, time
KIT = os.environ["P3_KIT"]; EMI = os.environ["P3_EMI"]; ABE = os.environ["P3_ABE"]; C2K = os.environ["P3_C2K"]
sys.path[:0] = [os.path.join(KIT, d) for d in ("pylib", "k6gen", "src")]
import mpmath as mp
import gen_c41_canary as G
TK = G.TK
def _sha16(path):
    with open(path, "rb") as fh:
        return hashlib.sha256(fh.read()).hexdigest()[:16]
hx = _sha16(EMI)
if hx not in ("5b3f1da5920ab7c5", "072d3166b386c9b1"):
    sys.exit("REFUSED: emitter sha256 prefix %s" % hx)
hc2 = _sha16(C2K)
if hc2 != "bcf60b8677cfefde":
    sys.exit("REFUSED: c2kit sha256 prefix %s" % hc2)
hab = _sha16(ABE)
if hab != "88d72770ca3603b2":
    sys.exit("REFUSED: Aberth file sha256 prefix %s" % hab)
spec = importlib.util.spec_from_file_location("emit_c41_tile_v1", EMI)
E = importlib.util.module_from_spec(spec); sys.modules["emit_c41_tile_v1"] = E; spec.loader.exec_module(E)
assert E.G is G
txt = open(ABE).read(); a = txt.index("def _poly_desc"); b = txt.index("def _patched")
ns = {"E": E, "G": G, "mp": mp, "math": math, "time": time}; exec(txt[a:b], ns)
_orig_roots = E._polyroots_at_bn
STATS = {"aberth": 0, "orig": 0, "series": 0, "series_fail": 0, "old_follower": 0, "cont_series": 0, "cont_old": 0}
def _roots(bn, use_tv=False):
    try:
        with mp.workdps(240):
            z = ns["_aberth"](ns["_poly_desc"](bn, use_tv))
        if z is not None:
            STATS["aberth"] += 1
            return z
    except Exception as e:
        print("[P3EMIT] Aberth failed (%s): partner function" % repr(e)[:120], flush=True)
    STATS["orig"] += 1
    return _orig_roots(bn, use_tv=use_tv)
E._polyroots_at_bn = _roots
spec2 = importlib.util.spec_from_file_location("c2kit_v1", C2K)
C = importlib.util.module_from_spec(spec2); spec2.loader.exec_module(C)
C.G = G; C.TK = TK; C.mp = mp
_orig_bccp = E.build_class_cert_prod
_node = {"fn": None, "k": 0, "t": None, "ok": 0, "bad": 0, "why": {}, "desc": ""}
T_START = time.time()
def _flush_node():
    if _node["fn"] is not None:
        print("[P3EMIT] node %d %s: classes ok %d, failed %d %s, %.0fs" % (_node["k"], _node["desc"], _node["ok"], _node["bad"],
              dict(sorted(_node["why"].items())), time.time() - T_START), flush=True)
SERCACHE = {}
def _ckey(t, v):
    return (mp.nstr(mp.mpf(t), 40), mp.nstr(mp.mpf(v), 40))
def _skey(rt):
    z = mp.mpc(rt[0])
    return (mp.nstr(z.real, 30), mp.nstr(z.imag, 30))
def _node_data(bmc, hc, polish_bn_fn):
    if _node["fn"] is not polish_bn_fn or _node["bmc"] is not bmc:
        _flush_node()
        bc = polish_bn_fn(0, 0)
        key = None
        if "t" in bc and "v" in bc:
            hf = float(hc)
            for k in [k for k, e in SERCACHE.items() if e["h"] <= hf * (1 + 1e-9)]:
                del SERCACHE[k]          # depth first: nodes at this level or deeper are finished
            key = _ckey(bc["t"], bc["v"])
            SERCACHE.setdefault(key, {"h": hf, "ser": {}})
        _node.update(fn=polish_bn_fn, bmc=bmc, b=C.bm0(bmc), tab=C.PolyTab(hc, G.K), key=key,
                     BN=[polish_bn_fn(gu, gv) for gu, gv in G.GRID], k=_node["k"] + 1, ok=0, bad=0, why={},
                     desc="(%.7f, %.7f) h 2^-%d" % (float(bc.get("t", bc.get("u", -9))), float(bc.get("v", -9)), int(round(-math.log(float(hc), 2)))))
        print("[P3EMIT] start node %d %s, %.0fs" % (_node["k"], _node["desc"], time.time() - T_START), flush=True)
    return _node["b"], _node["tab"], _node["BN"]
_orig_rrc = E.refine_roots_cont
def rrc_series(u_from, v_from, u_to, v_to, sg3, use_tv, prev_roots):
    """continuation of the parent's roots to a child centre: the parent's series (cached from its class pass) as predictor at the
    child centre, then three Newton steps there (c2kit_v1.newton_num); roots without a cached series go through the emitter's own."""
    ent = SERCACHE.get(_ckey(u_from, v_from)) if use_tv else None
    if ent is None:
        STATS["cont_old"] += len(prev_roots)
        return _orig_rrc(u_from, v_from, u_to, v_to, sg3, use_tv, prev_roots)
    bn = E.base_mode_num(u_to, v_to, sg3, use_tv)
    X = mp.mpf(u_to) - mp.mpf(u_from); Y = mp.mpf(v_to) - mp.mpf(v_from)
    out = [None] * len(prev_roots); miss = []
    for i, rt in enumerate(prev_roots):
        ser = ent["ser"].get(_skey(rt))
        if ser is None:
            miss.append(i); continue
        try:
            q = tuple(C.poly_val(f, X, Y) for f in ser)
            q2, st = C.newton_num(bn, q, it=3)
            out[i] = q2
        except Exception:
            miss.append(i)
    if miss:
        old = _orig_rrc(u_from, v_from, u_to, v_to, sg3, use_tv, [prev_roots[i] for i in miss])
        for i, r in zip(miss, old):
            out[i] = r
    STATS["cont_series"] += len(prev_roots) - len(miss); STATS["cont_old"] += len(miss)
    return out
E.refine_roots_cont = rrc_series
def _count(res):
    cc, wy = res
    if cc is None:
        _node["bad"] += 1; _node["why"][wy] = _node["why"].get(wy, 0) + 1
    else:
        _node["ok"] += 1
    return res
def bccp_series(Dc, bmc, bmDc, hc, rt, GB_f, b0, polish_bn_fn=None, cap_rad=True, sC_override=None):
    if sC_override is None and polish_bn_fn is not None:
        try:
            bb, tab, BN = _node_data(bmc, hc, polish_bn_fn)
            ser = C.series_root(bb, rt, G.K)
            if ser is not None:
                if _node.get("key") is not None and _node["key"] in SERCACHE:
                    SERCACHE[_node["key"]]["ser"][_skey(rt)] = ser
                vals, st = C.grid_root(ser, BN, tab)
                sC = G.fit_tk([q[0] for q in vals], hc)
                STATS["series"] += 1
                return _count(_orig_bccp(Dc, bmc, bmDc, hc, rt, GB_f, b0, polish_bn_fn=polish_bn_fn, cap_rad=cap_rad, sC_override=sC))
        except Exception as e:
            print("[P3EMIT] series follower failed (%s): old follower" % repr(e)[:120], flush=True)
        STATS["series_fail"] += 1
        if sC_override is None:
            STATS["old_follower"] += 1
        return _count(_orig_bccp(Dc, bmc, bmDc, hc, rt, GB_f, b0, polish_bn_fn=polish_bn_fn, cap_rad=cap_rad, sC_override=None))
    if sC_override is None:
        STATS["old_follower"] += 1
    return _orig_bccp(Dc, bmc, bmDc, hc, rt, GB_f, b0, polish_bn_fn=polish_bn_fn, cap_rad=cap_rad, sC_override=sC_override)
E.build_class_cert_prod = bccp_series
print("[P3EMIT] p3emit_v4: emitter %s (%s) unchanged; kit P %d (%s); root solve Aberth first; class follower = c2kit_v1 series (%s); continuation = cached series" % (EMI, hx, G.P, KIT, hc2), flush=True)
# v6: a top box that lies wholly where R2 > 1 or N1 <= 0 (check_outside_R2N1_lean, the emitter's own pruning test, checked again in Lean) needs no root
# solve: the root solve is skipped (it can hang on exact double roots there) and the emitter's first node prunes the box as always.
import argparse as _ap
_p = _ap.ArgumentParser(add_help=False); _p.add_argument("--u0"); _p.add_argument("--v0"); _p.add_argument("--hexp", type=int); _p.add_argument("--sg3", type=int); _p.add_argument("--use-tv", type=int)
_a, _ = _p.parse_known_args(sys.argv[1:])
try:
    _u0 = E.parse_frac(_a.u0); _v0 = E.parse_frac(_a.v0); _h0 = mp.mpf(2) ** (-_a.hexp); _dx = G.fx(_h0)
    _out = E.check_outside_R2N1_lean(bool(_a.use_tv), bool(_a.sg3), E.pt_of_mpf(_u0), E.pt_of_mpf(_v0), (_dx, _dx, []))
except Exception as _e:
    print("[P3EMIT] top outside test failed (%s): normal run" % repr(_e)[:100], flush=True); _out = False
if _out:
    print("[P3EMIT] v6: top box wholly outside (R2 > 1 or N1 <= 0): no root solve, the first node prunes it", flush=True)
    E.find_all_roots_universal = lambda bn, use_tv=False: []
t0 = time.time()
try:
    E.main()
finally:
    _flush_node()
    print("[P3EMIT] stats %s, nodes with classes %d, %.1fs" % (STATS, _node["k"], time.time() - t0), flush=True)
