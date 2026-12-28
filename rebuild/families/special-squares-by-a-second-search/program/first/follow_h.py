import os as _os
for _k, _v in (("C41_CL2_KMAX", "6"), ("C41_FOLLOW", "1")): _os.environ.setdefault(_k, _v)
HERE = _os.path.dirname(_os.path.abspath(__file__))
import hashlib, importlib.util, math, os, signal, sys, time
EM = HERE + "/../base/emit_c41_tile_v1.py"
spec = importlib.util.spec_from_file_location("emit_c41_tile_v1", EM)
E = importlib.util.module_from_spec(spec)
sys.modules["emit_c41_tile_v1"] = E
spec.loader.exec_module(E)
G = E.G; mp = E.mp
PR_LIMIT = int(os.environ.get("C41_PR_LIMIT", "12"))
_orig = E._polyroots_at_bn
STATS = {"calls": 0, "polyroots": 0, "aberth": 0, "orig": 0, "sticky": 0}
STICKY = [True]      # the first run gave mpmath's polyroots twelve seconds, which were never enough, and then went this way; here it is taken at once: the speed of the machine must not decide on the order of the roots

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
        cnt = j2 - j1; r = cpow(10.0, (l1 - l2) / cnt)
        for i in range(cnt):
            ang = 2 * math.pi * i / cnt + off
            z0.append(mp.mpc(r * math.cos(ang), r * math.sin(ang)))
        off += 0.71
    return z0

def _aberth_pass(cd, z, maxit, tol, freeze_tol, soft=None):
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
        if soft is not None and it >= soft[0] and mx < soft[1]: return z, it, mx
    return z, maxit, mx

def _aberth(p_desc):
    t0 = time.time()
    with mp.workdps(50):
        cd = [mp.mpc(c) for c in p_desc]
        z, it1, mx1 = _aberth_pass(cd, _starts(p_desc), 60, mp.mpf("1e-25"), mp.mpf("1e-30"))
    with mp.workdps(240):
        cd = [mp.mpc(c) for c in p_desc]
        z = [mp.mpc(x) for x in z]
        z, it2, mx2 = _aberth_pass(cd, z, 300, mp.mpf("1e-200"), None, (4, mp.mpf("1e-90")))
        ok = mx2 < mp.mpf("1e-90")
        if ok:
            dmin = min(abs(z[i] - z[j]) for i in range(len(z)) for j in range(i + 1, len(z)))
            ok = dmin > mp.mpf("1e-60") if mx2 > mp.mpf("1e-150") else dmin > mp.mpf("1e-120")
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

import inspect, json
CL2_KMAX = int(os.environ.get("C41_CL2_KMAX", "12"))
CL2_DMIN = int(os.environ.get("C41_CL2_DMIN", "1"))
CL2_STATS = {"calls": 0, "made": 0, "none": 0, "errors": 0}
_GEN = None
_gp = HERE + "/folds.py"
if _gp:
    sys.path.append(HERE)
    _gs = importlib.util.spec_from_file_location("c41_cl2_gen", _gp)
    _GEN = importlib.util.module_from_spec(_gs); _gs.loader.exec_module(_GEN)

def _cl2_node_input(L):
    return dict(nid=L["nid"], depth=L["depth"], uc=L["uc"], vc=L["vc"], hc=L["hc"], sg3=L["sg3"], use_tv=L["use_tv"], P=G.P, K=G.K, Kd=G.Kd,
                s3h=G.SQRT3_HALF, u0=L["u0p"], v0=L["v0p"], dx=L["dx"], dy=L["dy"], bc=L["bcc"], new_ancs=list(L["new_ancs"]),
                new_anc_ids=list(L["new_anc_ids"]), anc_node_ids=list(L["anc_node_ids"]), passed=list(L["passed_ccs"]),
                deferred=list(L["deferred"]), fail_whys=dict(L["fail_whys"]))

_C2F = {}
def _CL2_HOOK(L):
    if _GEN is None:
        return None
    nd = len(L["deferred"])
    if nd < 1 or nd > CL2_KMAX or L["depth"] < CL2_DMIN:
        return None
    _f = _C2F.setdefault(L["depth"], [0, 0])
    if nd >= 3 and _f[0] >= 2:
        _f[1] += 1
        if _f[1] % 8: CL2_STATS["skipped"] = CL2_STATS.get("skipped", 0) + 1; return None
    CL2_STATS["calls"] += 1
    try:
        r = _GEN.make_cl2(_cl2_node_input(L))
    except Exception as e:
        CL2_STATS["errors"] += 1
        print("  [CL2] nid=%d depth=%d generator raised %s: split" % (L["nid"], L["depth"], repr(e)[:200]), flush=True)
        return None
    if r is None:
        CL2_STATS["none"] += 1
        if nd >= 3: _f[0] += 1
        return None
    _f[0] = _f[1] = 0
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
        n = src.count(anchor); want = 1
        if mode.startswith("all:"): want = int(mode[4:])
        assert n == want, "CL2 patch anchor found %d times in %s: %r" % (n, fn.__name__, anchor[:80])
        if mode == "before":
            src = src.replace(anchor, new + anchor)
        elif mode == "after":
            src = src.replace(anchor, anchor + new)
        else:
            src = src.replace(anchor, new)
    code = compile(src, E.__file__ + ":" + fn.__name__ + "(c41_cl2 patched)", "exec")
    exec(code, E.__dict__)

def _C41_PAIR(deferred, accepted, fw):
    n = len(deferred); used = set()
    for _, i, j in sorted((abs(deferred[i][0] - deferred[j][0]), i, j) for i in range(n) for j in range(i) if _GEN.sign_pair(deferred[i], deferred[j])):
        if i not in used and j not in used: used |= {i, j}
    for i in range(n):
        if i in used: continue
        c = [(abs(accepted[k][0][0] - deferred[i][0]), k) for k in range(len(accepted)) if _GEN.sign_pair(accepted[k][0], deferred[i])]
        if not c: continue
        ra = accepted.pop(min(c)[1])[0]; deferred.append(ra); fw["peer"] += 1; CL2_STATS["paired"] = CL2_STATS.get("paired", 0) + 1
    again = True
    while again and deferred:
        again = False
        for k in range(len(accepted) - 1, -1, -1):
            r0, c0 = accepted[k]; lim = 4 * mp.mpf(c0["radS"]) / G.ONE
            if any(abs(r0[0] - rd[0]) < lim for rd in deferred): accepted.pop(k); deferred.append(r0); fw["peer"] += 1; CL2_STATS["touch"] = CL2_STATS.get("touch", 0) + 1; again = True
    for test in ((lambda r: abs(r[0]) > 4),) + (((lambda r: abs(r[1]) < 0.25),) if G.P >= 256 else ()):
        fd = [r for r in deferred if test(r)]; fa = [k for k in range(len(accepted)) if test(accepted[k][0])]
        if fd and fa and (len(fd) == len(deferred) or G.P >= 256) and len(fd) + len(fa) == 4:
            for k in reversed(fa): deferred.append(accepted.pop(k)[0]); fw["peer"] += 1
            CL2_STATS["four"] = CL2_STATS.get("four", 0) + 1; break
E._C41_PAIR = _C41_PAIR

_patch_src(E.solve_adaptive_tile, [(
    "        hc2 = hc / 2\n        children = []\n        for du in (-1, +1):\n            for dv in (-1, +1):\n                u_c, v_c = uc + du * hc2, vc + dv * hc2\n                if len(deferred) == 2",
    "        _cl2 = _CL2_HOOK(locals())\n        if _cl2 is not None:\n            return _cl2\n", "before")
    ,("        kd_here = 3 if depth <= 1 else 2\n        G.Kd = kd_here\n", "        kd_here = 3 if depth <= 1 else 2\n        if (_C41_HINT.get((\"kd\", depth - 1)) or 0) > kd_here: kd_here = _C41_HINT[(\"kd\", depth - 1)]\n        G.Kd = kd_here\n", "replace")
    ,("    def rec(uc, vc, hc, rts, ancs, anc_node_ids, need_d4, need_d9, depth):\n", "    def rec(uc, vc, hc, rts, ancs, anc_node_ids, need_d4, need_d9, depth, _low=False):\n", "replace")
    ,("        # 4. Try remaining classes (with automatic 1-shot resync", """        _sv = 1 <= len(rts) <= 4 and _C41_SVALL(rts, b0)
        if _sv and depth < max_depth and _C41_SVBIG(rts, b0, hc):
            _C41_SVSTAT["split"] += 1; hc2 = hc / 2; children = []
            for du in (-1, +1):
                for dv in (-1, +1):
                    u_c, v_c = uc + du * hc2, vc + dv * hc2
                    children.append(rec(u_c, v_c, hc2, refine_roots_cont(uc, vc, u_c, v_c, sg3, use_tv, rts), ancs, anc_node_ids, need_d4, need_d9, depth + 1))
            return dict(nid=nid, kind="split", u0=u0p, v0=v0p, dx=dx, dy=dy, dx2=dx // 2, dy2=dy // 2, need_d4=need_d4, need_d9=need_d9, anc_ids=list(anc_node_ids), children=children)
        if _C41_KHI[0] and G.P >= 256 and (_sv or _C41_SVMIX(rts, b0, hc) or (not _low and depth >= 1 and 5 <= len(rts) <= 24)):
            _hi = _c41_high_pass(uc, vc, hc, sg3, use_tv, rts, ancs, depth, need_d4, need_d9)
            if _hi is not None and _hi[0]:
                _pl, _dfd, _bl, _kdh, _c4, _d4h, _d9h, _na1 = _hi
                stats["leaves"] += len(_pl); stats["by_depth"][depth] += len(_pl)
                for cc in _pl:
                    kp, kn = cc["killPos"][0], cc["killNeg"][0]; stats["verdicts"][kp if kp == "imNzN5N3" else f"{kp}/{kn}"] += 1
                _n4 = False if _d4h else need_d4; _n9 = False if _d9h is not None else need_d9
                if _sv and not _dfd and _c4 is None:
                    return dict(nid=nid, kind="accept_done", kd=_kdh, K4=_C41_KHI[0], u0=u0p, v0=v0p, dx=dx, dy=dy, need_d4=need_d4, need_d9=need_d9, do_d4=_d4h, d9=_d9h, done_nod49=bool(_n4 or _n9), bc=_bl, passed=_pl, anc_ids=list(anc_node_ids), has_children=False)
                _nd = dict(nid=nid, kd=_kdh, K4=_C41_KHI[0], u0=u0p, v0=v0p, dx=dx, dy=dy, need_d4=need_d4, need_d9=need_d9, do_d4=_d4h, d9=_d9h, bc=_bl, passed=_pl, anc_ids=list(anc_node_ids), has_children=True)
                if _c4 is not None:
                    _cid = next_id(); _c4.update(nid=_cid, need_d4=_n4, need_d9=_n9, anc_ids=list(anc_node_ids) + [nid]); stats["fold2_leaves"] += 1; stats["by_depth"][f"c4_largeS_{depth}"] += 1; stats["verdicts"]["c4:largeS"] += 1
                    return dict(_nd, kind="accept_fold2", children=[_c4])
                hc2 = hc / 2; _ch = []
                for du in (-1, +1):
                    for dv in (-1, +1):
                        u_c, v_c = uc + du * hc2, vc + dv * hc2
                        _ch.append(rec(u_c, v_c, hc2, refine_roots_cont(uc, vc, u_c, v_c, sg3, use_tv, _dfd), list(ancs) + _na1, list(anc_node_ids) + [nid], _n4, _n9, depth + 1))
                return dict(_nd, kind="accept_split", dx2=dx // 2, dy2=dy // 2, children=_ch)
            if _sv and depth < max_depth:
                _C41_SVSTAT["split"] += 1; hc2 = hc / 2; children = []
                for du in (-1, +1):
                    for dv in (-1, +1):
                        u_c, v_c = uc + du * hc2, vc + dv * hc2
                        children.append(rec(u_c, v_c, hc2, refine_roots_cont(uc, vc, u_c, v_c, sg3, use_tv, rts), ancs, anc_node_ids, need_d4, need_d9, depth + 1))
                return dict(nid=nid, kind="split", u0=u0p, v0=v0p, dx=dx, dy=dy, dx2=dx // 2, dy2=dy // 2, need_d4=need_d4, need_d9=need_d9, anc_ids=list(anc_node_ids), children=children)
""", "before")
    ,("        # 4. Try remaining classes (with automatic 1-shot resync", """        if not _low: _C41_HINT[("low", depth)] = min(1.0, 1.2 * _C41_HINT.get(("low", depth - 1), 1.0))
        if _C41_KLOW[0] and not _low and len(rts) >= _C41_KLOW[1] and _C41_HINT.get(("low", depth - 1), 1.0) >= 0.4:
            _lw = _c41_low_pass(uc, vc, hc, sg3, use_tv, rts, ancs, depth, kd_here)
            _C41_HINT[("low", depth)] = 0.0 if _lw is None else len(_lw[0]) / max(1, len(rts))
            if _C41_LOWN[0] < 0.05 * len(rts) and len(rts) >= 60 and depth < max_depth:
                hc2 = hc / 2; children = []; _C41_LOWN[1] += 1
                for du in (-1, +1):
                    for dv in (-1, +1):
                        u_c, v_c = uc + du * hc2, vc + dv * hc2
                        children.append(rec(u_c, v_c, hc2, refine_roots_cont(uc, vc, u_c, v_c, sg3, use_tv, rts), ancs, anc_node_ids, need_d4, need_d9, depth + 1))
                return dict(nid=nid, kind="split", u0=u0p, v0=v0p, dx=dx, dy=dy, dx2=dx // 2, dy2=dy // 2, need_d4=need_d4, need_d9=need_d9, anc_ids=list(anc_node_ids), children=children)
            if _lw is not None:
                _pl, _dfd, _bl = _lw
                stats["leaves"] += len(_pl); stats["by_depth"][depth] += len(_pl)
                for cc in _pl:
                    kp, kn = cc["killPos"][0], cc["killNeg"][0]; stats["verdicts"][kp if kp == "imNzN5N3" else f"{kp}/{kn}"] += 1
                _na = list(ancs) + [(u0p, v0p, cc["sC"], cc["radS"], cb_grow(TK.tk_toCB(G.P, Dc, cc["sC"]), cc["radS"])) for cc in _pl]
                _ch = rec(uc, vc, hc, _dfd, _na, list(anc_node_ids) + [nid], need_d4, need_d9, depth, True)
                return dict(nid=nid, kind="accept_fold2", kd=kd_here, K4=_C41_KLOW[0], u0=u0p, v0=v0p, dx=dx, dy=dy, need_d4=need_d4, need_d9=need_d9, do_d4=False, d9=None, bc=_bl, passed=_pl,
                            anc_ids=list(anc_node_ids), has_children=True, children=[_ch])
""", "before")
    ,("        if depth >= 1 and len(deferred) > 0 and (\n", "        if depth >= 1 and len(deferred) > 0 and not _big and (\n", "replace")
    ,("        accepted, deferred, fail_whys = run_pass(rts)\n        # Detect genuine continuation / Vieta-pair collision or drift", "        accepted, deferred, fail_whys = run_pass(rts)\n        _d0 = len(deferred); _k0 = kd_here; _o11 = any(_k.startswith(\"o11_\") for _k in fail_whys)\n        _big = len(rts) >= 40 and 2 * len(deferred) > len(rts)\n        if _C41_KD3[0] and deferred and not _big and not do_d4 and d9_cert is None:\n            for _kd in range(kd_here + 1, 5):\n                if not any(_k.startswith(\"o11_\") for _k in fail_whys): break\n                _sv = (accepted, deferred, fail_whys, kd_here); kd_here = _kd; G.Kd = _kd; bmDc = G.drop_base(Dc, bmc)\n                accepted, deferred, fail_whys = run_pass(rts); _C41_KD3[1] += 1\n                if len(deferred) >= len(_sv[1]):\n                    accepted, deferred, fail_whys, kd_here = _sv; G.Kd = kd_here; bmDc = G.drop_base(Dc, bmc)\n                else:\n                    _C41_KD3[2] += 1\n        _C41_HINT[(\"kd\", depth)] = max(kd_here, 3) if (_o11 or _C41_HINT.get((\"kd\", depth - 1))) else None\n        for _q in [_q for _q in _C41_HINT if _q[1] > depth]: del _C41_HINT[_q]\n        # Detect genuine continuation / Vieta-pair collision or drift", "replace")
    ,("                rts = resync_missing_roots(uc, vc, sg3, use_tv, ancs)\n                accepted, deferred, fail_whys = run_pass(rts)\n", "                _ro = rts; rts = resync_missing_roots(uc, vc, sg3, use_tv, ancs)\n                if _C41_SAME(_ro, rts): rts = _ro\n                else: accepted, deferred, fail_whys = run_pass(rts)\n", "replace")
    ,("        # If a single deferred root only collided with one newly-accepted peer, pair them for fold2!\n", "        if deferred and accepted:\n            _C41_PAIR(deferred, accepted, fail_whys)\n", "before")
    ])
E._CL2_HOOK = _CL2_HOOK
E._C41_KHI = [int(os.environ.get("C41_KHIGH", "10")), {}]
def _c41_high_pass(uc, vc, hc, sg3, use_tv, rts, ancs, depth, need_d4, need_d9):
    from collections import Counter
    TK = E.TK; C = _GEN._C; t0 = time.time(); KH = E._C41_KHI[0]; best = None; hx = int(-mp.log(hc, 2)); old = G.Kd
    if C.G is None: C.attach(G)
    try:
        with C.order(KH):
            try: u0p, v0p, dx, dy, Dc, bcc, bmc = (G.build_base_tv if use_tv else G.build_base_uv)(uc, vc, hc, sg3)
            except AssertionError: return None
            b0 = E.base_mode_num(uc, vc, sg3, use_tv); uf, vf, hf = float(uc), float(vc), float(hc)
            GB_f = [E.base_mode_f(uf + float(gu) * hf, vf + float(gv) * hf, sg3, use_tv) for gu, gv in G.GRID]; pf = lambda gu, gv: E.base_mode_num(uc + gu * hc, vc + gv * hc, sg3, use_tv)
            big = [r for r in rts if abs(r[0]) > 1000]; big = big if len(big) == 4 else []; near = [r for r in rts if not any(r is b for b in big)]; acc = []; opn = list(near); fw = Counter()
            for kd in (4, 6):
                G.Kd = kd; bmDc = G.drop_base(Dc, bmc); a1, d1, f1 = [], [], Counter()
                for rt in near:
                    cc, why = E.build_class_cert_prod(Dc, bmc, bmDc, hc, rt, GB_f, b0, polish_bn_fn=pf, cap_rad=False)
                    if cc is not None and not sg3 and not G.cb_nz(TK.tk_toCB(G.P, Dc, TK.tk_sub((cc["sC"][0], [], cc["radS"]), bmc["a3OverA2"]))): cc, why = None, "pp12"
                    if cc is not None and not all(E.check_class_vs_anc_lean(Dc, u0p, v0p, cc, anc)[0] for anc in ancs): cc, why = None, "anc"
                    if cc is not None and not all(cc["radS"] + c2["radS"] < G.distInf(TK.cen(cc["sC"]), TK.cen(c2["sC"])) - TK.cbRad(G.P, Dc, TK.tk_sub(cc["sC"], c2["sC"])) for _, c2 in a1): cc, why = None, "peer"
                    if cc is None: d1.append(rt); f1[why] += 1
                    else: a1.append((rt, cc))
                if best is None or len(a1) > len(best[0]): best = (a1, d1, f1, kd)
                if not d1 or len(a1) < len(near) // 2: break
            acc, opn, fw, kd = best; fo = getattr(E, "_C41_FOLLOWER", None)
            if fo is not None: fo.nodes.pop((mp.nstr(b0.get("t", b0.get("u")), 30), mp.nstr(b0["v"], 30)), None)
            G.Kd = kd; bmDc = G.drop_base(Dc, bmc); d4 = bool(need_d4 and G.check_degen4(Dc, bmDc)); d9 = None
            if need_d9:
                try: d9 = G.build_degen9(Dc, bmDc, b0)
                except AssertionError: d9 = None
            na = [(u0p, v0p, cc["sC"], cc["radS"], E.cb_grow(TK.tk_toCB(G.P, Dc, cc["sC"]), cc["radS"])) for _, cc in acc]; c4 = None; k4 = None
            if acc and not opn and big and len(ancs) + len(na) == (116 if sg3 else 104):
                for k4 in (2, 3, 4, 6):
                    c4 = E.try_cauchy4_largeS_leaf(uc, vc, hc, sg3, use_tv, list(ancs) + na, big, kd_c4=k4)
                    if c4 is not None: c4["K4"] = KH; break
        print("  [HIGH] depth %d h 2^-%d (%s, %s) K %d Kd %d: %d of %d classes, refused %s, four-root leaf %s, %.0fs" % (depth, hx, mp.nstr(uc, 10), mp.nstr(vc, 10), KH, kd, len(acc), len(near), dict(fw), "not asked" if k4 is None else ("PASS Kd %d R %s" % (k4, c4["R_f"]) if c4 is not None else "NO"), time.time() - t0), flush=True)
        if not acc: return None
        return [cc for _, cc in acc], opn + big, bcc, kd, c4, d4, d9, na
    finally: G.Kd = old
E._c41_high_pass = _c41_high_pass
def _C41_SAME(old, new):
    if len(old) != len(new): CL2_STATS["resync_new"] = CL2_STATS.get("resync_new", 0) + 1; return False
    ok = all(any(all(abs(x - y) < mp.mpf("1e-20") * (1 + abs(y)) for x, y in zip(a[:5], b[:5])) for b in old) for a in new)
    k = "resync_same" if ok else "resync_new"; CL2_STATS[k] = CL2_STATS.get(k, 0) + 1; return ok
E._C41_SAME = _C41_SAME
_LOW = dict(boxes=0, asked=0, passed=0, seconds=0.0); KLTOL = float(os.environ.get("C41_KLTOL", "1e-6"))
E._C41_KLOW = [int(os.environ.get("C41_KLOW", "4")), int(os.environ.get("C41_KLMIN", "10"))]
def _c41_low_pass(uc, vc, hc, sg3, use_tv, rts, ancs, depth, kd):
    from collections import Counter
    TK = E.TK; C = _GEN._C; t0 = time.time(); acc, defd = [], []; _LOW["asked"] += len(rts)
    if C.G is None: C.attach(G)
    with C.order(E._C41_KLOW[0]):
        try: u0p, v0p, dx, dy, Dc, bcc, bmc = (G.build_base_tv if use_tv else G.build_base_uv)(uc, vc, hc, sg3)
        except AssertionError: return None
        G.Kd = kd; bmDc = G.drop_base(Dc, bmc); b0 = E.base_mode_num(uc, vc, sg3, use_tv); uf, vf, hf = float(uc), float(vc), float(hc)
        GB_f = [E.base_mode_f(uf + float(gu) * hf, vf + float(gv) * hf, sg3, use_tv) for gu, gv in G.GRID]; pf = lambda gu, gv: E.base_mode_num(uc + gu * hc, vc + gv * hc, sg3, use_tv)
        E._C41_LOWN[0] = 0
        for rt in rts:
            cc, why = E.build_class_cert_prod(Dc, bmc, bmDc, hc, rt, GB_f, b0, polish_bn_fn=pf, cap_rad=(depth < 3)); E._C41_LOWN[0] += cc is not None
            ok = cc is not None and mp.mpf(cc["radS"]) / G.ONE <= KLTOL * min(abs(rt[0]), 1)
            if ok and not sg3: ok = G.cb_nz(TK.tk_toCB(G.P, Dc, TK.tk_sub((cc["sC"][0], [], cc["radS"]), bmc["a3OverA2"])))
            if ok: ok = all(E.check_class_vs_anc_lean(Dc, u0p, v0p, cc, anc)[0] for anc in ancs)
            if ok: ok = all(cc["radS"] + c2["radS"] < G.distInf(TK.cen(cc["sC"]), TK.cen(c2["sC"])) - TK.cbRad(G.P, Dc, TK.tk_sub(cc["sC"], c2["sC"])) for _, c2 in acc)
            if ok: acc.append((rt, cc))
            else: defd.append(rt)
    fo = getattr(E, "_C41_FOLLOWER", None)
    if fo is not None and E._C41_LOWN[0] >= 0.05 * len(rts): fo.nodes.pop((mp.nstr(b0.get("t", b0.get("u")), 30), mp.nstr(b0["v"], 30)), None)
    _C41_PAIR(defd, acc, Counter()); _LOW["boxes"] += 1; _LOW["seconds"] += time.time() - t0
    if len(acc) < 6: return None
    _LOW["passed"] += len(acc); return [c for _, c in acc], defd, bcc
E._c41_low_pass = _c41_low_pass
E._C41_HINT = {}; E._C41_LOWN = [10 ** 6, 0]
E._C41_KD3 = [os.environ.get("C41_KD3", "1") == "1", 0, 0]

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

def _c41_far(nd): return any(cc.get("far") for cc in (nd.get("passed") or []) if isinstance(cc, dict))
def _c41_cnc(nd): return "C41T1.FAR.checkNodeClassesFar" if _c41_far(nd) else "checkNodeClassesRed"
def _c41_acc(nd): return "C41T1.FAR.boxCovered_accept_far" if _c41_far(nd) else "boxCovered_accept_red"
def _c41_part_far(plist): return any(_c41_far(x) for x in (pl if isinstance(pl, dict) else pl[0] for _, pl in plist) if isinstance(x, dict))
def _c41_marker(mod_prefix, ns, out_dir):
    m = f"{mod_prefix}_CL99999"
    with open(f"{out_dir}/{m}.lean", "w") as f: f.write(f"/- {m}.lean - marker (c41tiles1): this piece uses the shared modules C41T1.C2D.FarOpsV1 / FarV1 (class check with the well-conditioned kill). -/\nimport C41T1.C2D.FarOpsV1\n")
    return m
def _c41_k(nd): return str(nd["K4"]) if nd.get("K4") else "tK"
for _n in ("_c41_k", "_c41_far", "_c41_cnc", "_c41_acc", "_c41_part_far", "_c41_marker"): E.__dict__[_n] = globals()[_n]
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
    ("checkNodeClassesRed tP tK", "{_c41_cnc(nd)} tP {_c41_k(nd)}", "all:5"),
    ("checkCauchy4LargeSHold tP tK {kd_s}", "checkCauchy4LargeSHold tP {_c41_k(nd)} {kd_s}", "replace"),
    ("checkNodeStruct tP tK {kd_s}", "checkNodeStruct tP {_c41_k(nd)} {kd_s}", "all:2"),
    ("(checkNodeClassesRed_append tP tK", "({_c41_cnc(nd)}_append tP {_c41_k(nd)}", "replace"),
    ("boxCovered_accept_red chk_st_{nid}", "{_c41_acc(nd)} chk_st_{nid}", "all:8"),
    ("            plines.append(f\"import {dm}\")\n", "        if _c41_part_far(plist):\n            plines.append(\"import C41T1.C2D.FarOpsV1\")\n", "after"),
    ("    flines.append(f\"namespace {ns}Final\")\n", "    if any(_c41_far(_nd) for _nd in all_nodes):\n        flines.append(\"import C41T1.C2D.FarV1\"); flines.append(\"import \" + _c41_marker(mod_prefix, ns, out_dir))\n", "before"),
])
_fresh = E.try_cauchy4_fresh_leaf; _FR = dict(fail={}, asked=0, skipped=0, made=0)
def _fresh_limited(uc, vc, hc, sg3, use_tv, new_ancs, deferred, c4_mode, kd_c4=2, **k):
    hx = int(mp.nint(-mp.log(hc, 2))); f = _FR["fail"].get(c4_mode)
    if f is not None and hx < f + 2:
        _FR["skipped"] += 1; return None
    _FR["asked"] += 1; r = _fresh(uc, vc, hc, sg3, use_tv, new_ancs, deferred, c4_mode, kd_c4=kd_c4, **k)
    if r is not None: _FR["made"] += 1; _FR["fail"].pop(c4_mode, None)
    elif kd_c4 >= 4: _FR["fail"][c4_mode] = hx
    return r
E.try_cauchy4_fresh_leaf = _fresh_limited
_fp = HERE + "/../first/far.py"
with open(_fp, "rb") as fh: _ft = fh.read()
exec(compile(_ft, _fp, "exec")); print("[FAR] class check with the well-conditioned kill installed", flush=True)
import types
_SV = types.ModuleType("small_v"); exec(compile(r'''import os

RATIO = float(os.environ.get("C41_SVR", "0.0170"))
STAT = dict(fits=0, fail=0, moved=0, move_fail=0, split=0)
_CACHE = {}

def small(r, bn=None):
    if bn is not None and "N1" not in bn: return False
    return abs(r[1]) < (0.25 if bn is None else min(0.25, 12 * abs(float(bn["N1"]))))

def follow(E, G, b0, r, b1, sg3):
    mp = E.mp; s, v, a, c, d = r; v = v * b1["N1"] / b0["N1"]; w = mp.expjpi(mp.mpf(2) / 3); k2, k3 = b1["mu2"] * b1["A2"], b1["mu3"] * b1["A3"]
    q = mp.cbrt(-(v ** 3 + k3) / k2); f = min([q, q * w, q * w * w], key=lambda x: abs(x - s)) / q
    def of(v):
        q = mp.cbrt(-(v ** 3 + k3) / k2) * f; return min([q, q * w, q * w * w], key=lambda x: abs(x - s))
    for _ in range(40):
        s1 = of(v); ew, dew, a, c, d = G.eval_num(s1, v, b1["mu2"], b1["mu3"], b1["a2"], b1["a3"], b1["A2"], b1["A3"], sg3, a, c, d); st = ew / (dew * (-v ** 2 / (k2 * s1 ** 2))); v -= st
        if abs(st) < abs(v) * mp.mpf(10) ** (-30): break
    else: raise ValueError("follow: no convergence")
    s1 = of(v)
    if abs(v) > 0.3 or abs(v / b1["N1"] - r[1] / b0["N1"]) > 0.6 * abs(r[1] / b0["N1"]): raise ValueError("follow: another root")
    ew, dew, a, c, d = G.eval_num(s1, v, b1["mu2"], b1["mu3"], b1["a2"], b1["a3"], b1["A2"], b1["A3"], sg3, a, c, d)
    return (s1, v, a, c, d)

def _pinv(E, n, deg):
    mp = E.mp; key = ("p", n, deg)
    if key not in _CACHE:
        X = [mp.cos((2 * i + 1) * mp.pi / (2 * n)) if 2 * i + 1 != n else mp.mpf(0) for i in range(n)]; mono = [(d - j, j) for d in range(deg + 1) for j in range(d + 1)]
        A = mp.matrix([[X[i] ** a * X[j] ** b for a, b in mono] for i in range(n) for j in range(n)]); _CACHE[key] = (X, mono, (A.T * A) ** -1 * A.T)
    return _CACHE[key]

def fit(E, G, hc, rt, bnf, sg3, KAP=3):
    mp = E.mp; K = G.K; b0 = bnf(mp.mpf(0), mp.mpf(0)); m = KAP + 2; Xk, mk, Pk = _pinv(E, m, KAP); val = []
    for i in range(m):
        for j in range(m): b1 = bnf(Xk[i], Xk[j]); val.append(follow(E, G, b0, rt, b1, sg3)[1] / b1["N1"])
    kap = Pk * mp.matrix(val); n = K + 2; X, mono, Pi = _pinv(E, n, K); w = mp.expjpi(mp.mpf(2) / 3); y = []
    key = ("b", mp.nstr(b0["mu2"], 40), mp.nstr(b0["mu3"], 40), mp.nstr(hc, 20), n)
    if key not in _CACHE:
        for k in [k for k in _CACHE if k[0] == "b"]: del _CACHE[k]
        _CACHE[key] = [bnf(X[i], X[j]) for i in range(n) for j in range(n)]
    B = _CACHE[key]
    for i in range(n):
        for j in range(n):
            b1 = B[i * n + j]; v = b1["N1"] * mp.fsum(kap[l] * X[i] ** a * X[j] ** b for l, (a, b) in enumerate(mk)); q = mp.cbrt(-(v ** 3 + b1["mu3"] * b1["A3"]) / (b1["mu2"] * b1["A2"])); y.append(min([q, q * w, q * w * w], key=lambda x: abs(x - rt[0])))
    c = Pi * mp.matrix(y); T = mp.mpf(G.ONE); rows = []; l = 0
    for d in range(K + 1):
        row = []
        for j in range(d + 1): z = c[l] / hc ** d * T; x, y_ = int(mp.nint(mp.re(z))), int(mp.nint(mp.im(z))); row.append((max(x, 0), max(-x, 0), max(y_, 0), max(-y_, 0))); l += 1
        rows.append(row)
    return (rows, [], 0)

def install(E, G):
    old_b, old_r = E.build_class_cert_prod, E.refine_roots_cont

    def build(Dc, bmc, bmDc, hc, rt, GB_f, b0, polish_bn_fn=None, cap_rad=True, sC_override=None, **kw):
        if sC_override is not None or polish_bn_fn is None or not small(rt, b0): return old_b(Dc, bmc, bmDc, hc, rt, GB_f, b0, polish_bn_fn=polish_bn_fn, cap_rad=cap_rad, sC_override=sC_override, **kw)
        if G.K < 8: return (None, "vC") if float(hc) > 0.004 * abs(float(b0["N1"])) else old_b(Dc, bmc, bmDc, hc, rt, GB_f, b0, polish_bn_fn=polish_bn_fn, cap_rad=cap_rad, **kw)
        sg3 = bool(b0["sg3"])
        try: sC = fit(E, G, hc, rt, polish_bn_fn, sg3); STAT["fits"] += 1
        except Exception as e: STAT["fail"] += 1; print("  [SMALLV] fit failed: %s" % e, flush=True); return old_b(Dc, bmc, bmDc, hc, rt, GB_f, b0, polish_bn_fn=polish_bn_fn, cap_rad=cap_rad, **kw)
        return old_b(Dc, bmc, bmDc, hc, rt, GB_f, b0, polish_bn_fn=None, cap_rad=False, sC_override=sC, **kw)

    def move(uc, vc, u_c, v_c, sg3, use_tv, rts, *a, **kw):
        b0 = E.base_mode_num(uc, vc, sg3, use_tv)
        I = [i for i, r in enumerate(rts) if small(r, b0)]; J = [i for i in range(len(rts)) if i not in I]
        if not I: return old_r(uc, vc, u_c, v_c, sg3, use_tv, rts, *a, **kw)
        try:
            b1 = E.base_mode_num(u_c, v_c, sg3, use_tv); A = [follow(E, G, b0, rts[i], b1, sg3) for i in I]; STAT["moved"] += len(A)
            if any(abs(A[i][1] - A[j][1]) < abs(A[i][1]) * E.mp.mpf("1e-4") for i in range(len(A)) for j in range(i)): raise ValueError("two late roots became one")
            if not J: return A
            B = list(old_r(uc, vc, u_c, v_c, sg3, use_tv, [rts[i] for i in J], *a, **kw)); STAT["mixed"] = STAT.get("mixed", 0) + 1
            if len(B) != len(J): return A + B
            out = dict(zip(I, A)); out.update(zip(J, B)); return [out[i] for i in range(len(rts))]
        except Exception as e: STAT["move_fail"] += 1; print("  [SMALLV] continuation failed: %s" % e, flush=True); return old_r(uc, vc, u_c, v_c, sg3, use_tv, rts, *a, **kw)

    E.build_class_cert_prod, E.refine_roots_cont = build, move
    E._C41_SVALL = lambda rts, b0: 1 <= len(rts) <= 4 and all(small(r, b0) for r in rts)
    E._C41_SVBIG = lambda rts, b0, hc: float(hc) > RATIO * abs(float(b0["N1"]))
    E._C41_SVMIX = lambda rts, b0, hc: 2 <= len(rts) <= 4 and any(small(r, b0) for r in rts) and not all(small(r, b0) for r in rts) and float(hc) <= RATIO * abs(float(b0["N1"]))
    E._C41_SVSTAT = STAT
''', "small_v", "exec"), _SV.__dict__); _SV.install(E, G)
print("[SMALLV] centre fit in v for the four roots with small v installed (order %d at half width <= %s N1)" % (E._C41_KHI[0], _SV.RATIO), flush=True)
try:
    E.main()
finally:
    print("[SMALLV] %s" % _SV.STAT, flush=True)
    print("[LOW] order %d first: %s" % (E._C41_KLOW[0], _LOW), flush=True)
    print("[FAR] %s, second pass with Kd 3: %d boxes, better in %d" % (_FARN, E._C41_KD3[1], E._C41_KD3[2]), flush=True)
    print("[ABERTH] root solves: %s" % STATS, flush=True)
    print("[CL2] %s" % CL2_STATS, flush=True); print("[FRESH] %s" % _FR, flush=True)
