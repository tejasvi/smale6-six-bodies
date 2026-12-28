#!/usr/bin/env python3
#
# it replaces build_class_cert_prod, refine_roots_cont and resync_missing_roots of the loaded emitter module; emitter FILE and Lean checkers unchanged). follow_v1 text follows.
import os as _os
_HERE = _os.path.dirname(_os.path.abspath(__file__))
for _k, _v in (("C41_CL2_GEN", _os.path.join(_HERE, "c41_follower_v4.py")), ("C41_CL2_GEN_SHA16", "b2868b4af5a9856a"), ("C41_CL2_KMAX", "0"), ("C41_FOLLOW", "1")):
    _os.environ.setdefault(_k, _v)
#
# through a generator named in env C41_CL2_GEN (+ C41_CL2_GEN_SHA16). Without C41_CL2_GEN the output is the partner emitter's (regression test e5cl2r).
# Run it like the emitter, through tools/c41_emit_launch_v1.py (kit module path). Lines below up to the CL2 part are c41_emit_aberth_v2.py lines 16-162.
import hashlib, importlib.util, math, os, signal, sys, time
EM = _os.path.join(_HERE, "emit_c41_tile_v1.py")
with open(EM, "rb") as fh:
    hx = hashlib.sha256(fh.read()).hexdigest()[:16]
if hx != "5b3f1da5920ab7c5":
    sys.exit("REFUSED: emitter sha256 prefix %s, expected 5b3f1da5920ab7c5" % hx)
spec = importlib.util.spec_from_file_location("emit_c41_tile_v1", EM)
E = importlib.util.module_from_spec(spec)
sys.modules["emit_c41_tile_v1"] = E
spec.loader.exec_module(E)
G = E.G; mp = E.mp
PR_LIMIT = int(os.environ.get("C41_PR_LIMIT", "150"))
_orig = E._polyroots_at_bn
STATS = {"calls": 0, "polyroots": 0, "aberth": 0, "orig": 0, "sticky": 0}
STICKY = [False]

class _PRTimeout(Exception):
    pass

def _alarm(sig, frm):
    raise _PRTimeout()

def _poly_desc(bn, use_tv):
    sg3 = bn["sg3"]; exp_n = 120 if sg3 else 108
    if use_tv:
        bn_hp = G.base_tv_num(mp.mpf(bn["t"]), mp.mpf(bn["v"]), sg3)
    else:
        bn_hp = G.base_uv_num(mp.mpf(bn["u"]), mp.mpf(bn["v"]), sg3)
    mu2, mu3, a2, a3, A2, A3 = bn_hp["mu2"], bn_hp["mu3"], bn_hp["a2"], bn_hp["a3"], bn_hp["A2"], bn_hp["A3"]
    w1 = mp.exp(2j * mp.pi / 3); Nfft = 128; R = mp.mpf("1.0")
    vals = []; pts = []
    for k in range(Nfft):
        sk = R * mp.exp(2j * mp.pi * k / Nfft); pts.append(sk)
        rho = -(mu2 * A2 * sk ** 3 + mu3 * A3); v0 = mp.cbrt(rho)
        vals.append(E.main_homog_val(A2, A3, mu2, mu3, sk, v0) * E.main_homog_val(A2, A3, mu2, mu3, sk, w1 * v0) *
                    E.main_homog_val(A2, A3, mu2, mu3, sk, w1 * w1 * v0))
    coeffs = []
    for j in range(121):
        acc = mp.mpc(0)
        for k in range(Nfft):
            acc += vals[k] * (pts[k] ** (-j))
        coeffs.append(acc / Nfft)
    p_desc = list(reversed(coeffs))
    if not sg3:
        r0 = a3 / a2
        for step in range(12):
            q = [p_desc[0]]
            for c in p_desc[1:]:
                q.append(c + q[-1] * r0)
            rem = q.pop()
            assert abs(rem) < mp.mpf("1e-80") * max(abs(x) for x in p_desc), f"PP12 div step {step} rem={abs(rem)}"
            p_desc = q
    assert len(p_desc) == exp_n + 1
    return p_desc

def _starts(p_desc):
    n = len(p_desc) - 1; inc = list(reversed(p_desc))
    lg = [float(mp.log10(abs(c))) if c != 0 else -1e300 for c in inc]
    hull = []
    for j in range(n + 1):
        if lg[j] < -1e299: continue
        while len(hull) >= 2 and (hull[-1][1] - hull[-2][1]) * (j - hull[-2][0]) <= (lg[j] - hull[-2][1]) * (hull[-1][0] - hull[-2][0]):
            hull.pop()
        hull.append((j, lg[j]))
    z0 = []; off = 0.37
    for (j1, l1), (j2, l2) in zip(hull[:-1], hull[1:]):
        cnt = j2 - j1; r = 10 ** ((l1 - l2) / cnt)
        for i in range(cnt):
            ang = 2 * math.pi * i / cnt + off
            z0.append(mp.mpc(r * math.cos(ang), r * math.sin(ang)))
        off += 0.71
    return z0

def _aberth_pass(cd, z, maxit, tol, freeze_tol):
    dd = [cd[i] * (len(cd) - 1 - i) for i in range(len(cd) - 1)]
    m = len(z); live = [True] * m; mx = mp.mpf(1)
    for it in range(1, maxit + 1):
        mx = mp.mpf(0)
        for k in range(m):
            if not live[k]: continue
            pv = mp.polyval(cd, z[k])
            if pv == 0:
                live[k] = False; continue
            w = pv / mp.polyval(dd, z[k])
            s = mp.fsum(1 / (z[k] - z[j]) for j in range(m) if j != k)
            corr = w / (1 - w * s)
            z[k] -= corr
            rel = abs(corr) / max(abs(z[k]), mp.mpf("1e-30"))
            if rel > mx: mx = rel
            if freeze_tol is not None and rel < freeze_tol: live[k] = False
        if mx < tol or not any(live): return z, it, mx
    return z, maxit, mx

def _aberth(p_desc):
    t0 = time.time()
    with mp.workdps(50):
        cd = [mp.mpc(c) for c in p_desc]
        z, it1, mx1 = _aberth_pass(cd, _starts(p_desc), 120, mp.mpf("1e-25"), mp.mpf("1e-30"))
    with mp.workdps(240):
        cd = [mp.mpc(c) for c in p_desc]
        z = [mp.mpc(x) for x in z]
        z, it2, mx2 = _aberth_pass(cd, z, 60, mp.mpf("1e-200"), None)
        ok = mx2 < mp.mpf("1e-150")
        if ok:
            dmin = min(abs(z[i] - z[j]) for i in range(len(z)) for j in range(i + 1, len(z)))
            ok = dmin > mp.mpf("1e-120")
        else:
            dmin = mp.mpf(0)
    print("[ABERTH] dps50 %d its (max rel corr %s), dps240 %d its (max rel corr %s), min distance %s, %.1fs: %s" %
          (it1, mp.nstr(mx1, 3), it2, mp.nstr(mx2, 3), mp.nstr(dmin, 3), time.time() - t0, "ACCEPT" if ok else "REJECT"), flush=True)
    return z if ok else None

def _patched(bn, use_tv=False):
    STATS["calls"] += 1
    t0 = time.time()
    try:
        with mp.workdps(240):
            p_desc = _poly_desc(bn, use_tv)
            if STICKY[0]:
                STATS["sticky"] += 1
                z = _aberth(p_desc)
                if z is not None:
                    STATS["aberth"] += 1
                    return z
                raise RuntimeError("sticky Aberth rejected")
            old = signal.signal(signal.SIGALRM, _alarm); signal.alarm(PR_LIMIT)
            try:
                r = mp.polyroots(p_desc, maxsteps=2500, extraprec=180)
                signal.alarm(0); signal.signal(signal.SIGALRM, old)
                STATS["polyroots"] += 1
                return r
            except (_PRTimeout, mp.libmp.libhyper.NoConvergence) as e:
                signal.alarm(0); signal.signal(signal.SIGALRM, old)
                if isinstance(e, _PRTimeout): STICKY[0] = True
                print("[ABERTH] polyroots %s after %.1fs at (%s, %s): Aberth solve" % ("timed out" if isinstance(e, _PRTimeout) else "did not converge",
                      time.time() - t0, mp.nstr(bn.get("t", bn.get("u")), 10), mp.nstr(bn["v"], 10)), flush=True)
            z = _aberth(p_desc)
            if z is not None:
                STATS["aberth"] += 1
                return z
    except Exception as e:
        signal.alarm(0)
        print("[ABERTH] own path failed (%s): partner function" % repr(e)[:160], flush=True)
    STATS["orig"] += 1
    return _orig(bn, use_tv=use_tv)

E._polyroots_at_bn = _patched

# ---------------------------------------------------------------------------------------------------------------------------------------
#
# Generator: env C41_CL2_GEN = path of a Python file (loaded read-only; env C41_CL2_GEN_SHA16 must match its sha256 prefix) with a function
#   make_cl2(node: dict) -> None | dict(defs=[lean lines], checks=[(name, statement, proof)], leaf=<lean term>, imports=[modules], opens=str, w=int)
# called at every node right before the emitter's final split (rec, "hc2 = hc / 2 / children = [] / for du ..."), when 1 <= deferred <= C41_CL2_KMAX
# (default 12) and depth >= C41_CL2_DMIN (default 1). A dict makes the node an "accept_split" node with no children and the marker "cl2":
# the Lean writer then writes the node's class checks as for any accept_split node and, in place of boxCovered_split,
#   private theorem cl2_N : BoxCovered tP tv sg3 u0 v0 dx dy n4' n9' (anc_a ++ .. ++ anc_N) := <leaf>
#   cov_N := boxCovered_accept_red chk_st_N cl_all_N cl2_N
# with the data defs in a module <prefix>_CL<N> and every check (name : statement := proof) in a part module. Without C41_CL2_GEN nothing
# changes (the hook returns None; output byte-identical to the partner emitter). The emitter FILE is never changed: the two functions are
# re-compiled from its own source text with asserted, unique insertions (each insertion is listed below).
import inspect, json
CL2_KMAX = int(os.environ.get("C41_CL2_KMAX", "12"))
CL2_DMIN = int(os.environ.get("C41_CL2_DMIN", "1"))
CL2_STATS = {"calls": 0, "made": 0, "none": 0, "errors": 0}
_GEN = None
_gp = os.environ.get("C41_CL2_GEN", "")
if _gp:
    sys.path.append(os.path.dirname(os.path.abspath(_gp)))
    with open(_gp, "rb") as fh:
        _gh = hashlib.sha256(fh.read()).hexdigest()[:16]
    if _gh != os.environ.get("C41_CL2_GEN_SHA16", ""):
        sys.exit("REFUSED: generator %s sha256 prefix %s != C41_CL2_GEN_SHA16" % (_gp, _gh))
    _gs = importlib.util.spec_from_file_location("c41_cl2_gen", _gp)
    _GEN = importlib.util.module_from_spec(_gs); _gs.loader.exec_module(_GEN)
    print("[CL2] generator %s (sha256 %s), kmax %d, dmin %d" % (_gp, _gh, CL2_KMAX, CL2_DMIN), flush=True)


def _cl2_node_input(L):
    return dict(nid=L["nid"], depth=L["depth"], uc=L["uc"], vc=L["vc"], hc=L["hc"], sg3=L["sg3"], use_tv=L["use_tv"], P=G.P, K=G.K, Kd=G.Kd,
                s3h=G.SQRT3_HALF, u0=L["u0p"], v0=L["v0p"], dx=L["dx"], dy=L["dy"], bc=L["bcc"], new_ancs=list(L["new_ancs"]),
                new_anc_ids=list(L["new_anc_ids"]), anc_node_ids=list(L["anc_node_ids"]), passed=list(L["passed_ccs"]),
                deferred=list(L["deferred"]), fail_whys=dict(L["fail_whys"]))


def _CL2_HOOK(L):
    if _GEN is None:
        return None
    nd = len(L["deferred"])
    if nd < 1 or nd > CL2_KMAX or L["depth"] < CL2_DMIN:
        return None
    CL2_STATS["calls"] += 1
    try:
        r = _GEN.make_cl2(_cl2_node_input(L))
    except Exception as e:
        CL2_STATS["errors"] += 1
        print("  [CL2] nid=%d depth=%d generator raised %s: split" % (L["nid"], L["depth"], repr(e)[:200]), flush=True)
        return None
    if r is None:
        CL2_STATS["none"] += 1
        return None
    CL2_STATS["made"] += 1
    print("  [CL2] nid=%d depth=%d (%+.6f,%+.6f) %d deferred, %d accepted: cluster leaf" % (L["nid"], L["depth"], float(L["uc"]), float(L["vc"]),
          nd, len(L["new_ancs"])), flush=True)
    return dict(nid=L["nid"], kind="accept_split", kd=L["kd_here"], u0=L["u0p"], v0=L["v0p"], dx=L["dx"], dy=L["dy"], dx2=L["dx"] // 2,
                dy2=L["dy"] // 2, need_d4=L["need_d4"], need_d9=L["need_d9"], do_d4=L["do_d4"], d9=L["d9_cert"], bc=L["bcc"],
                passed=L["passed_ccs"], anc_ids=list(L["anc_node_ids"]), has_children=True, children=[], cl2=r,
                cl2_anc_ids=list(L["new_anc_ids"]))


def _patch_src(fn, edits):
    src = inspect.getsource(fn)
    for (anchor, new, mode) in edits:
        n = src.count(anchor)
        assert n == 1, "CL2 patch anchor found %d times in %s: %r" % (n, fn.__name__, anchor[:80])
        if mode == "before":
            src = src.replace(anchor, new + anchor)
        elif mode == "after":
            src = src.replace(anchor, anchor + new)
        else:
            src = src.replace(anchor, new)
    code = compile(src, E.__file__ + ":" + fn.__name__ + "(c41_cl2 patched)", "exec")
    exec(code, E.__dict__)


# (1) tree: the hook right before the final split of rec.
_patch_src(E.solve_adaptive_tile, [(
    "        hc2 = hc / 2\n        children = []\n        for du in (-1, +1):\n            for dv in (-1, +1):\n                u_c, v_c = uc + du * hc2, vc + dv * hc2\n                if len(deferred) == 2",
    "        _cl2 = _CL2_HOOK(locals())\n        if _cl2 is not None:\n            return _cl2\n", "before")])
E._CL2_HOOK = _CL2_HOOK


def _cl2_mod(mod_prefix, nid):
    return f"{mod_prefix}_CL{nid}"


def _cl2_write_data(nd, mod_prefix, ns, out_dir):
    nid = nd["nid"]; c = nd["cl2"]; m = _cl2_mod(mod_prefix, nid)
    L = [f"/- {m}.lean - cluster-leaf data of node {nid} (ttrRow5a TTRRow5.C2; written by c41tiles1 tools/c41_emit_cl2_v1.py). -/",
         "import C41PfaffTreeOps_v1"] + [f"import {x}" for x in c.get("imports", [])] + [f"import {mod_prefix}_Anc", f"namespace {ns}CL{nid}",
         f"open TTR41CX.T1 Smale6AllMasses.C41PfaffOps Smale6AllMasses.C41PfaffTreeOps {ns}Anc " + c.get("opens", "")]
    L += list(c["defs"])
    L.append(f"end {ns}CL{nid}")
    t = "\n".join(L) + "\n"
    assert all(ord(ch) < 128 for ch in t)
    with open(f"{out_dir}/{m}.lean", "w") as f:
        f.write(t)
    return m


E._cl2_write_data = _cl2_write_data
E._cl2_mod = _cl2_mod

# (2) Lean writer: the cl2 node's own classes are ancestors of its leaf; data module; check units in parts; Final import + leaf term.
_patch_src(E.emit_lean_tile, [
    ("        for aid in nd.get(\"orig_anc_ids\", []):\n            used_anc_nids.add(aid)\n",
     "        for aid in nd.get(\"cl2_anc_ids\", []):\n            used_anc_nids.add(aid)\n", "after"),
    ("    # Re-build clean task list: small nodes are atomic",
     "    for nd in all_nodes:\n        if nd.get(\"cl2\"):\n            big_data_mods[\"cl%d\" % nd[\"nid\"]] = _cl2_write_data(nd, mod_prefix, ns, out_dir)\n", "before"),
    ("    part_lists = []\n    cur = []; cw = 0\n",
     "    for nd in all_nodes:\n        if nd.get(\"cl2\"):\n            for (cname, cstmt, cproof) in nd[\"cl2\"][\"checks\"]:\n                work_units.append((nd[\"cl2\"].get(\"w\", 4), \"cl2_chk\", (nd, cname, cstmt, cproof)))\n", "before"),
    ("            elif uk in (\"big_cls_chunk\", \"sw_cls_chunk\"):\n                need_dmods.add(big_data_mods[pl[0][\"nid\"]])\n",
     "            elif uk == \"cl2_chk\":\n                need_dmods.add(big_data_mods[\"cl%d\" % pl[0][\"nid\"]])\n", "after"),
    ("        plines.append(opens)\n        plines.append(\"\")\n",
     "        for _uk, _pl in plist:\n            if _uk == \"cl2_chk\" and _pl[0][\"cl2\"].get(\"opens\", \"\") and _pl[0][\"cl2\"][\"opens\"] not in opens:\n                opens += \" \" + _pl[0][\"cl2\"][\"opens\"]\n", "before"),
    ("            elif uk == \"sw_cls_chunk\":\n",
     "            elif uk == \"cl2_chk\":\n                _nd, _cn, _cs, _cp = pl\n                plines.append(f\"theorem {_cn} : {_cs} := {_cp}\")\n", "before"),
    ("    flines.append(f\"namespace {ns}Final\")\n",
     "    for _x in sorted({_m for _nd in all_nodes if _nd.get(\"cl2\") for _m in _nd[\"cl2\"].get(\"final_imports\", [])}):\n        flines.append(f\"import {_x}\")\n", "before"),
    ("    flines.append(opens)\n    flines.append(\"\")\n\n    # Emit bottom-up",
     "    for _o in sorted({_nd[\"cl2\"].get(\"final_opens\", \"\") for _nd in all_nodes if _nd.get(\"cl2\")}):\n        if _o:\n            opens += \" \" + _o\n", "before"),
    ("            else:\n                c00, c01, c10, c11 = nd[\"children\"]\n                flines.append(sig)\n",
     "            elif nd.get(\"cl2\"):\n                n4n = \"false\" if nd[\"do_d4\"] else n4_s\n                n9n = \"false\" if nd[\"d9\"] is not None else n9_s\n                flines.append(f\"private theorem cl2_{nid} : BoxCovered tP {tv_s} {sg3_s} {u0_s} {v0_s} {dx} {dy} {n4n} {n9n} ({anc_expr(nd['cl2_anc_ids'])}) :=\")\n                flines.append(\"  \" + nd[\"cl2\"][\"leaf\"])\n                flines.append(sig)\n                flines.append(f\"  boxCovered_accept_red chk_st_{nid} {cl_thm} cl2_{nid}\")\n", "before"),
])
print("[CL2] c41_cl2 hooks installed (generator %s)" % (_gp or "none: partner output unchanged"), flush=True)
print("[ABERTH] c41_emit_cl2_v1 = Aberth v2 (sticky) + CL2 hooks: partner emitter %s (sha256 %s)" % (EM, hx), flush=True)
_SWH = int(os.environ.get("C41S_SWAPH", "0"))
if _SWH:
    _sw0 = E.try_swap12_leaf
    def _sw1(uc, vc, hc, *a, **k): return _sw0(uc, vc, hc, *a, **k) if hc <= mp.mpf(2) ** (-_SWH) * mp.mpf("1.01") else None
    E.try_swap12_leaf = _sw1
    print("[RR2] swap12 leaf only for half widths <= 2^-%d" % _SWH, flush=True)
_FRH = int(os.environ.get("C41S_FRESHH", "0"))
if _FRH:
    for _n in ("try_cauchy4_fresh_leaf", "try_fold1_fresh_leaf"):
        def _mk(_f0):
            def _f1(uc, vc, hc, *a, **k): return _f0(uc, vc, hc, *a, **k) if hc <= mp.mpf(2) ** (-_FRH) * mp.mpf("1.01") else None
            return _f1
        setattr(E, _n, _mk(getattr(E, _n)))
    print("[RR2] fresh Cauchy4 / fold1 leaves only for half widths <= 2^-%d" % _FRH, flush=True)
try:
    E.main()
    _hs = importlib.util.spec_from_file_location("rr2_nc_hook", _os.path.join(_os.path.dirname(_HERE), "emit_c41_tile_v1.py"))
    _hm = importlib.util.module_from_spec(_hs); _hs.loader.exec_module(_hm); _hm._mark_noncomputable_out_dir()
finally:
    print("[ABERTH] root solves: %s" % STATS, flush=True)
    print("[CL2] %s" % CL2_STATS, flush=True)
