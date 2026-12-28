import hashlib, importlib.util, math, os, signal, sys, time
EM = (__import__("os").environ["TILES_FIRST"] + "/pykit_v1/emit_v2/emit_c41_tile_v1.py")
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
print("[ABERTH] c41_emit_aberth_v2 (sticky after the first polyroots time-out): partner emitter %s (sha256 %s) with the root solve of _polyroots_at_bn replaced (polyroots limit %d s, then Aberth)" % (EM, hx, PR_LIMIT), flush=True)
try:
    E.main()
finally:
    print("[ABERTH] root solves: %s" % STATS, flush=True)
