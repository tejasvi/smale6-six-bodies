"""edition 8 of the writer: as edition 7; the path tracker takes its tangent from a difference of 1e-8 (roots 1e-4 beside a pole are not lost any more)."""
import argparse, concurrent.futures, fractions, json, math, os, sys, time
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
import group8 as CL
from boxes import abs, root, sum
F = fractions.Fraction
k = CL.Kit(); SW = "--orig-chart" not in sys.argv; SWS = "true" if SW else "false"; CL.chart2.patch(k, SW); g = k.g; mp = k.mp; G = k.G; E = k.E; K = k.K; P = k.P; TK = k.TK; T = mp.mpf(2) ** P; KC = 1
CLMAX = F(1, int(os.environ.get("CLM", "170"))); CLMAXX = CLMAX * 2; MAXCELLS = 1500
DEBUG = False
_fa, _ct = g["find_all_120_roots_c1"], g["continue_120_roots_c1"]


def _same_tup(p, q):
    """equal root tuples up to the global sign of (u12, u13, u23)"""
    if abs(p[0] - q[0]) > 1e-9 * (1 + abs(p[0])) or abs(p[1] - q[1]) > 1e-9 * (1 + abs(p[1])): return False
    sc = 1 + max(abs(p[i]) for i in (2, 3, 4)); return max(abs(p[i] - q[i]) for i in (2, 3, 4)) < 1e-5 * sc or max(abs(p[i] + q[i]) for i in (2, 3, 4)) < 1e-5 * sc


W1C = complex(-0.5, math.sqrt(3.0) / 2.0); W2C = W1C * W1C


def evw(bf, s, v, a, b, c):
    """value and s-derivative of the reduced equation of the chart (x, t) in floating point on the branch next to (v, u12, u13, u23) = (v, a, b, c) -> f, df, v, a, b, c (formulas of the kit's _polish_root_f)"""
    x, _, t, A2, _, mu2, mu3h = bf; x3 = x * x * x; x4 = x3 * x; t2 = t * t; t3 = t2 * t; t4 = t2 * t2; s2 = s * s; s3 = s2 * s
    rho = mu3h - mu2 * A2 * s3; r = abs(rho) ** (1.0 / 3.0); an = math.atan2(rho.imag, rho.real) / 3.0; vc = r * complex(math.cos(an), math.sin(an)); v = min((vc, W1C * vc, W2C * vc), key=lambda z: abs(z - v)); v2 = v * v; v3 = v2 * v
    c12 = -(1.0 - A2); c13 = 1.0 + t2; c23 = 1.0 + A2 * t2; A2t2 = A2 * t2; T12 = c12 * (A2 * s2 - v2); T13 = c13 * (1.0 + t2 * v2); T23 = -(c23 * (1.0 + A2t2 * s2))
    q = 1.0 / root(T12); a = q if abs(q - a) <= abs(q + a) else -q; q = 1.0 / root(T13); b = q if abs(q - b) <= abs(q + b) else -q; q = 1.0 / root(T23); c = q if abs(q - c) <= abs(q + c) else -q
    a3 = a * a * a; b3 = b * b * b; c3 = c * c * c; dv = -(mu2 * A2 * s2) / v2; P1 = v3 * a3 - t3 * c3; Q1 = x4 * s2 - v2; P2 = v3 * b3 - x3 * s3 * c3; Q2 = 1.0 - t4 * v2
    da = -0.5 * a3 * c12 * (2.0 * A2 * s - 2.0 * v * dv); db = -0.5 * b3 * c13 * t2 * 2.0 * v * dv; dc = 0.5 * c3 * c23 * A2t2 * 2.0 * s
    dP1 = 3.0 * v2 * dv * a3 + 3.0 * v3 * a * a * da - 3.0 * t3 * c * c * dc; dQ1 = 2.0 * x4 * s - 2.0 * v * dv; dP2 = 3.0 * v2 * dv * b3 + 3.0 * v3 * b * b * db - x3 * (3.0 * s2 * c3 + 3.0 * s3 * c * c * dc); dQ2 = -2.0 * t4 * v * dv
    return s * P1 * Q1 - x * t3 * P2 * Q2, (P1 * Q1 + s * (dP1 * Q1 + P1 * dQ1)) - x * t3 * (dP2 * Q2 + P2 * dQ2), v, a, b, c


def track(bfn, st, hmin=1e-7):
    """one root tuple along bfn(lam), lam from 0 to 1: tangent predictor, Newton corrector, own step length; a step counts only if Newton converges next to the prediction and v, u12, u13, u23 change by less than 40 per cent"""
    s, v, a, b, c = [complex(z) for z in st]; lam = 0.0; h = 0.5
    try:
        f0, d0, v, a, b, c = evw(bfn(0.0), s, v, a, b, c)
        while lam < 1.0:
            h = min(h, 1.0 - lam); dl = 1e-8 if lam < 0.5 else -1e-8; f1 = evw(bfn(lam + dl), s, v, a, b, c)[0]; f0, d0 = evw(bfn(lam), s, v, a, b, c)[:2]; sd = -(f1 - f0) / dl / d0; ok = False; bf = bfn(1.0 if lam + h >= 1.0 else lam + h); p = z = s + h * sd
            if abs(h * sd) < 0.1 * (0.2 + abs(s)):
                w = (v, a, b, c)
                for it in range(8):
                    f, d, w0, w1, w2, w3 = evw(bf, z, *w); w = (w0, w1, w2, w3); e = f / d; z -= e
                    if abs(e) < 1e-12 * (1 + abs(z)): ok = True; break
                    if abs(e) > 0.1 * (0.2 + abs(z)): break
                if ok: ok = abs(z - p) <= 0.35 * abs(h * sd) + 1e-7 * (1 + abs(s)) and all(abs(n - o) < 0.4 * abs(o) for n, o in zip(w, (v, a, b, c)))
            if ok:
                lam = 1.0 if lam + h >= 1.0 else lam + h; s = z; v, a, b, c = w; h = h * 2.5 if it <= 4 else h
            else:
                h /= 3.0
                if h < hmin: return None
    except (ZeroDivisionError, OverflowError, ValueError): return None
    return s, v, a, b, c


def basec(x, t):
    """base data of the chart (x, t) for complex parameters (as the kit's _base_f_c1)"""
    x3 = x * x * x; t3 = t * t * t; den = 1.0 - x3 * t3
    return (x, 0.0, t, -x * x, 0.0, -x * (1.0 + t3) / den, (1.0 + x3) / den)


DETOUR = (0.0, 0.01, -0.013, 0.03, -0.04, 0.08, -0.1)


def cont2(chart, x0, t0, x1, t1, rts):
    """all 120 tuples from (x0, t0) to (x1, t1) with track, multiprecision polish at the end; first along the real segment, then along arcs through complex parameters (around the curves where two roots merge); None when a root is lost or two tuples are equal
    (close roots of different sign patterns are allowed)"""
    X0, T0, dX, dT = float(x0), float(t0), float(x1 - x0), float(t1 - t0)
    for ep in DETOUR:
        ex, et = ep * (abs(dX) + 0.1 * abs(dT) + 0.02 * abs(X0)) / (0.1 if abs(dX) + abs(dT) < 0.02 else 1.0) * 1j, ep * (abs(dT) + 0.1 * abs(dX) + 0.02 * abs(T0)) / (0.1 if abs(dX) + abs(dT) < 0.02 else 1.0) * 1.3j
        base = (lambda l: basec(X0 + l * dX, T0 + l * dT)) if ep == 0.0 else (lambda l: basec(X0 + l * dX + ex * math.sin(math.pi * l), T0 + l * dT + et * math.sin(math.pi * l)))
        out = _all120(chart, base, x1, t1, rts)
        if out is not None: return out
    return None


def _all120(chart, base, x1, t1, rts):
    out = []
    with mp.workdps(80):
        bn = g["base_num_c1"](chart, x1, t1)
        for rt in rts:
            cur = track(base, rt)
            if cur is None: return None
            r = g["polish_root_c1"](chart, bn, tuple(mp.mpc(z.real, z.imag) for z in cur), steps=6)
            if abs(g["eval_ew_num"](chart, bn, *r)) > mp.mpf("1e-30") or not abs(r[0] - mp.mpc(cur[0].real, cur[0].imag)) < 1e-6 * (1 + abs(cur[0])): return None
            out.append(r)
    fl = sorted((tuple(complex(z) for z in r) for r in out), key=lambda z: z[0].real)
    for i in range(120):
        j = i + 1
        while j < 120 and fl[j][0].real - fl[i][0].real < 1e-8 * (1 + abs(fl[i][0])):
            if _same_tup(fl[i], fl[j]): return None
            j += 1
    return out


def _near(chart, x, t):
    """start points: first those of the environment SEEDS = "x:t,x:t", then points further and further away"""
    for z in [q for q in os.environ.get("SEEDS", "").split(",") if q]: yield mp.mpf(F(z.split(":")[0]).numerator) / F(z.split(":")[0]).denominator, mp.mpf(F(z.split(":")[1]).numerator) / F(z.split(":")[1]).denominator
    for d in ("0.00137", "0.0113", "0.027", "0.044"):
        d = mp.mpf(d)
        for a, b in ((1, 1), (-1, 1), (1, -1), (-1, -1)): yield x + a * d, t + b * d * mp.mpf("0.73") * max(1, abs(t))


def find_all(chart, x, t):
    if not os.environ.get("SEEDS"):
        try: return _fa(chart, x, t)
        except AssertionError as e: err = e
    for x2, t2 in _near(chart, x, t):
        ck = (chart, mp.nstr(x2, 25), mp.nstr(t2, 25))
        if ck not in _SEED:
            try: _SEED[ck] = _fa(chart, x2, t2)
            except AssertionError: _SEED[ck] = None
        r = _SEED[ck]
        if r is None: continue
        q = cont2(chart, x2, t2, x, t, r)
        if q is not None: print("start point", mp.nstr(x2, 8), mp.nstr(t2, 8), "followed to", mp.nstr(x, 8), mp.nstr(t, 8), flush=True); return q
        print("start point", mp.nstr(x2, 8), mp.nstr(t2, 8), "could not be followed to", mp.nstr(x, 8), mp.nstr(t, 8), flush=True)
    raise AssertionError("no start point leads to (%s, %s)" % (mp.nstr(x, 10), mp.nstr(t, 10)))


def cont120(chart, c1a, c2a, c1b, c2b, rts):
    """the kit's continuation parent box -> child box; when it gives up (a lost root, or two roots closer than 1e-7) the adaptive one"""
    try: r = _ct(chart, c1a, c2a, c1b, c2b, rts)
    except (ZeroDivisionError, OverflowError): r = None
    return r if r is not None else cont2(chart, c1a, c2a, c1b, c2b, rts)


_SEED = {}
g["find_all_120_roots_c1"] = find_all
g["continue_120_roots_c1"] = cont120


FITSTAT = Counter()


def fit_sC2(chart, c1, c2, r1, r2, rt, bf_grid):
    """as the kit's fit_sC_c1 (Chebyshev Taylor fit of the root path over the box), but the fitted polynomial is compared with the grid values: when the 2-step continuation has lost the root (residual), the grid is followed again in 8, 32, 128 steps"""
    GF = g["GRID_F"]; PI = g["PINV_F"]; pol = g["_polish_root_f"]; bfn = g["_base_f_c1"]; n = len(GF); c1f, c2f, r1f, r2f = float(c1), float(c2), float(r1), float(r2); best = None
    for ns in (0,):
        per = [None] * n; per[0] = tuple(complex(z) for z in rt); lost = False
        for gi in range(1, n):
            gu, gv = GF[gi]; jn = min(range(gi), key=lambda j: (GF[j][0] - gu) ** 2 + (GF[j][1] - gv) ** 2); ju, jv = GF[jn]; cur = per[jn]
            if ns == 0:
                cur = track(lambda l: bf_grid[gi] if l == 1.0 else bfn(chart, c1f + (ju + l * (gu - ju)) * r1f, c2f + (jv + l * (gv - jv)) * r2f), cur)
                if cur is None: lost = True; break
            else:
                for m in range(1, ns + 1):
                    fr = m / ns; bf = bf_grid[gi] if m == ns else bfn(chart, c1f + (ju + fr * (gu - ju)) * r1f, c2f + (jv + fr * (gv - jv)) * r2f); cur = pol(chart, bf, cur[0], cur[1], cur[2], cur[3], cur[4], steps=8)
            per[gi] = cur
        if lost: continue
        vals = [p[0] for p in per]; co = []; idx = 0; cf = []
        for d in range(K + 1):
            row = []
            for j in range(d + 1):
                c = sum(PI[idx][q] * vals[q] for q in range(n)); cf.append((d - j, j, c)); idx += 1
                row.append(E.pt_of_mpc(rt[0]) if d == 0 else E.pt_of_mpc(mp.mpc(c.real, c.imag) / (mp.mpf(r1f) ** (d - j) * mp.mpf(r2f) ** j)))
            co.append(row)
        res = max(abs(sum(c * u ** i * v ** j for i, j, c in cf) - vals[q]) for q, (u, v) in enumerate(GF)) / (1 + abs(vals[0]))
        if best is None or res < best[0]: best = (res, co)
        if res < 1e-7 or (ns == 0 and res < 1e-2): break
    FITSTAT[ns] += 1
    return (best[1], [], 0) if best else ([[E.pt_of_mpc(rt[0])]], [], 0)      # root lost = a point where two roots merge lies in or next to the box: the class fails


g["fit_sC_c1"] = fit_sC2
val = lambda p: mp.mpc(p[0] - p[1], p[2] - p[3]) / T


BLK = 10
MAXBAD = int(os.environ.get("MAXBAD", "16"))


def try_cluster(args):
    """(chart, c1, c2, r1, r2, kd, parent) -> (leaf or None, why, rts_pack); origin moves with the first factor"""
    chart, c1_f, c2_f, r1_f, r2_f, kd, parent = args; G.Kd = kd; t0 = time.time()
    with mp.workdps(60):
        q = [mp.mpf(z.numerator) / z.denominator for z in (c1_f, c2_f, r1_f, r2_f)]; c1, c2, r1, r2 = q; D = (G.fx(r1), G.fx(r2), [])
        bn0 = g["base_num_c1"]("XT", c1, c2); x0 = E.pt_of_mpf(c1); y0 = E.pt_of_mpf(c2); bm, bc = g["eval_base_c1xt"](K, D, x0, y0, bn0)
        if bm is None: return None, "c_base", None
        bmD = g["drop_base_c1xt"](kd, D, bm); bmC = g["drop_base_c1xt"](KC, D, bm)
        d4 = not g["check_degen4_xt"](kd, D, bmD); s0T = None
        if d4:                                              # box at the degen4 curve: the four roots next to s0 = 1 / (A2 t^2) go into the cluster, their disc is killed by squares (Lean: checkD4W)
            mu_, ad_, su_, sq_, cu_, ne_ = k.ops(kd, D); A22 = sq_(bmD["A2"]); q3 = mu_(mu_(sq_(bmD["t3"]), bmD["mu3h"]), A22); nz = lambda f: G.cb_nz(g["to_cb_xy"](P, D, f))
            s0T = TK.tk_inv(P, K, D, TK.tk_mul(P, K, D, bm["A2"], bm["t2"]))
            if s0T is None or not (nz(ad_(ad_(A22, bmD["mu2"]), q3)) and nz(su_(su_(A22, bmD["mu2"]), q3))): return None, "c_degen4", None
        dc = g["build_degen9_xt"](kd, D, bmD, bn0)
        if dc is None: return None, "c_degen9", None
        bf = [g["_base_f_c1"]("XT", float(c1) + gx * float(r1), float(c2) + gy * float(r2)) for (gx, gy) in g["GRID_F"]]; rts = None
        if parent is not None: rts = g["continue_120_roots_c1"]("XT", parent[0], parent[1], c1, c2, parent[2])
        if rts is None: rts = g["find_all_120_roots_c1"]("XT", c1, c2)
        pack = (c1, c2, rts); cls = []; bad = []; why_of = {}; wbad = Counter()
        for i, rt in enumerate(rts):
            cc, why = g["build_c1_class_cert"]("XT", kd, D, bm, bmD, c1, c2, r1, r2, rt, bn0, bf)
            if cc is None:
                w0 = why.split("(")[0]; bad.append(i); why_of[i] = w0; wbad[w0] += 1
                if len(bad) > MAXBAD:
                    if DEBUG: print("c_many", dict(wbad), "of", i + 1, flush=True)
                    return None, "c_many", pack
            else: cc["i"] = i; cls.append(cc)
        meet = set(); cb = lambda f: g["to_cb_xy"](P, D, f)
        for a in range(len(cls)):
            for b in range(a + 1, len(cls)):
                if not G.cb_nz(cb(TK.tk_sub(cls[a]["_sBox"], cls[b]["_sBox"]))) and not G.cb_nz(cb(TK.tk_sub(cls[a]["_vB"], cls[b]["_vB"]))): meet |= {a, b}
        if meet:
            for a in meet: why_of[cls[a]["i"]] = "meet"
            bad += [cls[a]["i"] for a in meet]; cls = [c for a, c in enumerate(cls) if a not in meet]
        grp4 = []; s0f = lambda x, t: -1 / (x * t) ** 2
        if d4:
            s0n = s0f(c1, c2); o = sorted(range(120), key=lambda i: abs(rts[i][0] - s0n)); grp4 = o[:4]
            if not abs(rts[o[3]][0] - s0n) * 3 < abs(rts[o[4]][0] - s0n): return None, "c_d4gap", pack
            bad = [i for i in bad if i not in grp4]; cls = [c for c in cls if c["i"] not in grp4]
        if (not bad and not grp4) or len(bad) + len(grp4) > MAXBAD: return None, "c_nopair%d" % len(bad), pack
        zero = sorted([i for i in bad if abs(rts[i][0]) < mp.mpf("0.06")], key=lambda i: abs(rts[i][0])) if SW else []     # roots that pass s1 = 0 together: pairs +-a, by modulus
        if len(zero) % 2 or len(zero) > 4: zero = []
        rest = [i for i in bad if i not in zero]; zprs = [(zero[j], zero[j + 1]) for j in range(0, len(zero), 2)]
        sing = [i for i in rest if why_of[i].startswith(("o11_m1", "o11_m2", "kill"))]; left = [i for i in rest if i not in sing]; prs = []
        while len(left) > 1:                                # closest pairs first; roots that are far apart (or left over) become single factors
            a, b = min(((a, b) for n, a in enumerate(left) for b in left[n + 1:]), key=lambda p: abs(rts[p[0]][0] - rts[p[1]][0]) + abs(rts[p[0]][1] - rts[p[1]][1]))
            if abs(rts[a][0] - rts[b][0]) / (1 + abs(rts[a][0])) > mp.mpf("0.6"): break
            left.remove(a); left.remove(b); prs.append((a, b))
        cro = [i for i in sing if why_of[i].startswith(("o11_m1", "o11_m2"))]                       # two tuples with (nearly) the same s and v' = omega v cross here: one pair factor for both
        while len(cro) > 1:
            a, b = min(((a, b) for n, a in enumerate(cro) for b in cro[n + 1:]), key=lambda p: abs(rts[p[0]][0] - rts[p[1]][0]))
            if abs(rts[a][0] - rts[b][0]) / (1 + abs(rts[a][0])) > mp.mpf("0.25"): break
            cro.remove(a); cro.remove(b); sing.remove(a); sing.remove(b); prs.append((a, b))
        sing += left; gpr = [(grp4[0], grp4[1]), (grp4[2], grp4[3])] if grp4 else []; i4 = 0 if grp4 else None
        near = [(True, mp.mpc(s0f(c1, c2))) for _ in gpr] + [(True, mp.mpc(0)) for _ in zprs] + [(True, (rts[a][0] + rts[b][0]) / 2) for a, b in prs] + [(False, rts[i][0]) for i in sing]
        fns = [s0f] * len(gpr) + [lambda x, t: mp.mpf(0)] * len(zprs) + [None] * (len(prs) + len(sing)); prs = gpr + zprs + prs
        cls.sort(key=lambda c: "X" in c); g0 = near[0][1]; wts = [G.ptc(1 / (g0 - val(TK.cen(c["sC"])))) for c in cls]; t1 = time.time(); best = None; whys = []
        for moving in (True, False):
            try: r = finish(k, D, c1, c2, r1, r2, bm, bmC, cls, wts, near, moving, wbad, fns, s0T, i4)
            except (ValueError, ZeroDivisionError, OverflowError) as e: r = (None, "c_exc")
            whys.append(r[1])
            if r[0] is not None and (best is None or r[0]["ncells"] < best["ncells"]): best = r[0]
            if best is not None and best["ncells"] <= 60: break
        if DEBUG: print("classes %.0f s rest %.0f s" % (t1 - t0, time.time() - t1), whys, flush=True)
        if best is None: return None, whys[0] if whys[0] == whys[1] else whys[0] + "/" + whys[1], pack
        for c in cls: c.pop("_vB", None); c.pop("_sBox", None)
        return dict(best, kind="cluster", chart="XT", c1=c1_f, c2=c2_f, r1=r1_f, r2=r2_f, x0_pt=x0, y0_pt=y0, dx=D[0], dy=D[1], bc=bc, dc=dc, classes=cls, wts=wts, npairs=len(prs)), "ok", pack


KCS = (1, 3)


def finish(k, D, c1, c2, r1, r2, bm, bmC0, cls, wts, near, moving, wbad, fns=None, s0T=None, i4=None):
    facs, nus, cons, info = CL.fit6(k, c1, c2, r1, r2, cls, wts, near, [max(mp.mpf("0.3"), abs(c) * mp.mpf("0.05")) for _, c in near], BLK, moving, fns)
    hm = [mp.sqrt(mp.mpf(k.up(D, f["d"])) / T) if f["two"] else mp.mpf(0) for f in facs]; mu = [mp.mpf(k.up(D, TK.tk_sub(f["c"], f["g"]))) / T for f in facs]
    dbg = ["%s bad %s hm %s mu %s a %s Nc %s" % ("MOV" if moving else "FIX", dict(wbad), [mp.nstr(z, 3) for z in hm], [mp.nstr(z, 2) for z in mu], mp.nstr(info["a"], 3), mp.nstr(info["Nc"], 3))]
    if any(h > 3 + abs(val(TK.cen(f["g"]))) / 2 for h, f in zip(hm, facs)): return None, "c_wide"
    out = None; cf = [dict(two=f["two"], g=TK.cen(f["g"])) for f in facs]; hx = max(hm)
    low = [0] * len(facs)
    if i4 is not None: low[i4] = k.up(D, TK.tk_sub(s0T, facs[i4]["g"])) * 103 // 100 + G.fx(mp.mpf("0.0002"))     # s0(x, t) must lie in this disc
    for rad in sorted({max(hx * mp.mpf("1.3"), mp.mpf("0.002")), max(hx * mp.mpf("0.6"), mp.mpf("0.006")), mp.mpf("0.02"), mp.mpf("0.06"), mp.mpf("0.15"), mp.mpf("0.3"), mp.mpf("0.6")}):
        if rad > mp.mpf("2") or rad < hx * mp.mpf("0.25"): continue
        npt = CL.choose_nodes(k, cf, cls, rad); nn = sum(2 if f["two"] else 1 for f in facs) + 1
        if len(npt) != nn: continue
        nodes = []                                                # node = origin of the nearest factor + constant
        for z in npt:
            f = min(facs, key=lambda f: abs(val(z) - val(TK.cen(f["g"])))); nodes.append(CL.shift(k, f["g"], G.ptc(val(z) - val(TK.cen(f["g"])))))
        cands = []; dls = []; invs = []
        for zT in nodes:
            rho = g["eval_rho_xt"](K, D, bm, zT); vc = G.make_cbrt_cand(K, rho, mp.cbrt(val(TK.cen(rho)))); N = CL.nodeN5(k, D, bm, zT, vc)
            if N is None: break
            PP = CL.nodeP5(k, D, zT, cls, wts, nus); iv = G.make_inv_cand(K, D, PP); dl = CL.nodeRow6(k, D, zT, N, PP, cons, facs, iv)
            if dl is None or not G.cb_nz(g["to_cb_xy"](P, D, TK.tk_mul(P, K, D, CL.mulAll(k, D, cons, N), iv))): break
            cands.append(vc); dls.append(dl); invs.append(iv)
        if len(dls) < len(nodes): dbg.append("rad %s: node %d fails" % (mp.nstr(rad, 3), len(dls))); continue
        dbg.append("rad %s delta %s" % (mp.nstr(rad, 3), [mp.nstr(mp.mpf(d) / T, 2) for d in dls])); best = None
        for flo in ("0.0003", "0.001", "0.003", "0.01", "0.02", "0.04", "0.08", "0.16", "0.3", "0.5", "0.8"):
            for fac in ("1.03", "1.1", "1.25"):
                R = [max(G.fx((h + m) * mp.mpf(fac)), G.fx(mp.mpf(flo)), lo) for h, m, lo in zip(hm, mu, low)]; Rvs = []; ok = True
                for c in range(len(facs)):
                    Rv = [R[f] if f == c else max(R[f], CL.dist6(k, D, facs[c]["g"], facs[f]["g"])[1] // 2) for f in range(len(facs))]; Rvs.append(Rv)
                    ok = ok and CL.locOK6(k, D, nodes, dls, facs, Rv)[0]
                    if not ok: break
                if ok: best = (R, Rvs); break
            if best: break
        if best and (out is None or sum(best[0]) < sum(out[0])): out = (best[0], best[1], nodes, cands, dls, invs)
    if DEBUG: print("; ".join(dbg), "centres", [mp.nstr(val(TK.cen(f["g"])), 5) for f in facs], flush=True)
    if out is None: return None, "c_loc"
    R, Rvs, nodes, cands, dls, invs = out; lss = [[CL.dist6(k, D, z, w)[1] for n2, w in enumerate(nodes) if n2 != n1] for n1, z in enumerate(nodes)]; cld = dict(facs=facs, nodes=nodes, dls=dls, lss=lss); why = None
    for kc in KCS:
        trees = []; tot = 0; bud = [2 * MAXCELLS if kc == 1 else 400]; t2 = time.time(); bmK = g["drop_base_c1xt"](kc, D, bm); fail = None
        for fi, (f, Rf) in enumerate(zip(facs, R)):
            h = 1; bmK["org"] = G.drop_order(kc, D, f["g"])
            while h < Rf: h *= 2
            t = CL.cell_tree6(k, kc, D, bmK, Rf, (0, 0, 0, 0), h, 0, 7, k3from=1, budget=bud, cl=None if fi == i4 else cld); st = CL.tree_stat(t); tot += st.get("kill", 0)
            if DEBUG: print("  kc", kc, "disc", mp.nstr(val(TK.cen(f["g"])), 4), "R", mp.nstr(mp.mpf(Rf) / T, 4), "h", mp.nstr(mp.mpf(h) / T, 4), {a: b for a, b in st.items() if a != "first"}, (st["first"][0], mp.nstr(val(st["first"][1]), 5), mp.nstr(mp.mpf(st["first"][2]) / T, 3)) if "FAIL" in st else "", "%.0f s" % (time.time() - t2), flush=True)
            if "FAIL" in st: fail = "c_cell(%s)" % st["first"][0].split(" ")[0]; break
            if tot > MAXCELLS: fail = "c_cells"; break
            trees.append((h, t, st.get("kill", 0)))
        if fail is None: return dict(facs=facs, R=R, Rvs=Rvs, nodes=nodes, cands=cands, dls=dls, invs=invs, lss=lss, trees=trees, ncells=tot, nus=nus, nT=cons, kc=kc, i4=i4, mode="mov" if moving else "fix"), "ok"
        why = fail
    return None, why


def nodes_ok(lf):
    """last test of Lean checkNodeW at every node of a stored cluster leaf"""
    with mp.workdps(60):
        c1, c2, r1, r2 = [mp.mpf(z.numerator) / z.denominator for z in (lf["c1"], lf["c2"], lf["r1"], lf["r2"])]; D = (G.fx(r1), G.fx(r2), []); bm, _ = g["eval_base_c1xt"](K, D, lf["x0_pt"], lf["y0_pt"], g["base_num_c1"]("XT", c1, c2))
        return [G.cb_nz(g["to_cb_xy"](P, D, TK.tk_mul(P, K, D, CL.mulAll(k, D, lf["nT"], CL.nodeN5(k, D, bm, zT, vc)), iv))) for zT, vc, iv in zip(lf["nodes"], lf["cands"], lf["invs"])]


# ------------------------------------------------------------------------------------------------ Lean writer
fpt = E.fmt_pt_c; ftk = E.fmt_tk_c


def ftks(f):
    if not f[1]: return ftk((f[0], [], 0))
    return "(TK.mk [" + ",".join("[" + ",".join(fpt(a) for a in r) + "]" for r in f[0]) + "] [" + ",".join(fpt(a) for a in f[1]) + "] 0)"


def fsg(s): return {"reNeg": "SgKill.reNeg", "e3": "SgKill.e3", "hol": "SgKill.hol"}.get(s[0]) or "(SgKill.ball %s)" % g["fmt_c1_sk"]("XT", s)


def fpat(p): return {"ew": "PatKill.ew", "im": "PatKill.im"}.get(p[0]) or "(PatKill.sg %s %s)" % (fsg(p[1]), fsg(p[2]))


def fbr(b):
    if b[0] == "negSV": return "(BrCert.negSV %s)" % ftks(b[1])
    if b[0] in ("big12", "big13"): return "(BrCert.%s %s)" % (b[0], ftks(b[1]))
    if b[0] == "big23": return "(BrCert.big23 %s %s)" % (ftks(b[1]), ftks(b[2]))
    return "(BrCert.pats %s %s %s %s)" % (ftks(b[1]), ftks(b[2]), ftks(b[3]) if b[3] is not None else "(tk0 [[(p00 0 0)]])", " ".join(fpat(p) for p in b[4]))


def tree_defs(t, nm, out, cnt):
    """Lean term of a quad tree; squares become separate defs nm_k<n>"""
    if t[0] == "out": return "CellTree.out"
    if t[0] == "outQ": return "CellTree.outQ"
    if t[0] == "kill":
        c = t[1]; n = "%s_k%d" % (nm, cnt[0]); cnt[0] += 1
        out.append("def %s : CellCert := CellCert.mk %s %s %s" % (n, ftks(c["vC"]), ("(some %s)" % ftks(c["c23"]) if c["c23"] is not None else "none"), " ".join(fbr(b) for b in c["br"]))); return "(CellTree.kill %s)" % n
    return "(CellTree.split %s)" % " ".join(tree_defs(c, nm, out, cnt) for c in t[1])


def emit(tile, kd, tree, od, chunk=12, orig=None):
    os.makedirs(od, exist_ok=True); mpx = "TWC_" + tile; ns = "TTRFar1.CWC." + tile; fr = g["fmt_frac_lean"]; w = lambda n, L: open(os.path.join(od, n + ".lean"), "w").write(("\n".join(L) + "\n").replace("@SW@", SWS))
    w(mpx + "_Anc", ["import C41Case1XTOps_v1", "namespace " + ns, "open TTR41CX.T1 Smale6AllMasses.C41PfaffOps Smale6AllMasses.C41Case1Ops", "abbrev c1P : Nat := %d" % P, "abbrev c1K : Nat := %d" % K,
       "abbrev c1Kd : Nat := %d" % kd, "abbrev c1Kc : Nat := %d" % KC, "abbrev c1S3h : Nat := %d" % g["SQRT3_HALF"], "def p00 (rp ip : Nat) : Pt := Pt.mk rp 0 ip 0", "def p01 (rp iq : Nat) : Pt := Pt.mk rp 0 0 iq",
       "def p10 (rq ip : Nat) : Pt := Pt.mk 0 rq ip 0", "def p11 (rq iq : Nat) : Pt := Pt.mk 0 rq 0 iq", "def tk0 (co : List (List Pt)) : TK := TK.mk co [] 0", "end " + ns])
    leaves = []; exts = []
    def assign(n):
        if n["leaf"] is not None and n["leaf"]["kind"] == "ext": n["leaf_idx"] = "x%d" % len(exts); exts.append((n["leaf_idx"], n["leaf"]))
        elif n["leaf"] is not None: n["leaf_idx"] = n.get("leaf_no", len(leaves)); leaves.append((n["leaf_idx"], n["leaf"]))
        else: assign(n["children"][0]); assign(n["children"][1])
    assign(tree); leaves.sort(key=lambda p: p[0]); assert [p[0] for p in leaves] == list(range(len(leaves))); parts = []; fin = []; opens = "open TTR41CX.T1 Smale6AllMasses.C41PfaffOps Smale6AllMasses.C41Case1Ops Smale6AllMasses.C41Case1XTOps TTRFar1.SW " + ns + "\nopen TTRFar1.CL2 (SgKill PatKill BrCert CellCert CellTree ptSh)\nopen TTRFar1.CL3 (PairFac NodeCert ClusterCert pt0 checkCLLoc)"; box = "c1P c1K c1Kd c1S3h x0 y0 dx dy bc"; boxn = "c1P c1K c1S3h x0 y0 dx dy bc"
    anyx = False
    for li, lf in leaves:
        lp = "%s.L%d" % (ns, li); clu = lf["kind"] == "cluster"; cl = sorted(lf["classes"], key=lambda c: "X" in c); n = len(cl); nW = sum(1 for c in cl if "X" not in c); nch = (nW + chunk - 1) // chunk; xch = max(2, chunk * 2 // 3); nxc = (n - nW + xch - 1) // xch; anyx = anyx or nxc > 0; Dm = "%s_L%d_D" % (mpx, li)
        d = ["import C41Case1XTOps_v1", "import TTRFar1.SW.OpsW" + ("\nimport TTRFar1.SW.OpsX" if nxc else ""), "import %s_Anc" % mpx, "namespace " + lp, opens, "def x0 : Pt := %s" % fpt(lf["x0_pt"]), "def y0 : Pt := %s" % fpt(lf["y0_pt"]), "def dx : Nat := %d" % lf["dx"],
             "def dy : Nat := %d" % lf["dy"], "def bc : BaseCertC1XT := BaseCertC1XT.mk %s %s" % (ftk(lf["bc"]["invDen"]), ftk(lf["bc"]["invS"])), "def dc : Degen9Cert := " + E.fmt_d9_c(lf["dc"])]
        d += ["def c%d : C1XTClassCert := %s" % (i, g["fmt_c1_cls"]("XT", c)) for i, c in enumerate(cl)]
        d += ["def cls%d : List C1XTClassCert := [%s]" % (ci, ", ".join("c%d" % i for i in range(ci * chunk, min(nW, (ci + 1) * chunk)))) for ci in range(nch)]
        fo = lambda z: "none" if z is None else "(some %s)" % fsg(z); d += ["def x%d : ClassX := ClassX.mk c%d %s %s %s" % (i, i, ftk((cl[i]["X"]["n3i"][0], [], 0)), fo(cl[i]["X"]["kp"]), fo(cl[i]["X"]["km"])) for i in range(nW, n)]
        d += ["def cx%d : List ClassX := [%s]" % (j, ", ".join("x%d" % i for i in range(nW + xch * j, min(n, nW + xch * j + xch)))) for j in range(nxc)] + ["def clsAll : List C1XTClassCert := " + " ++ ".join(["cls%d" % ci for ci in range(nch)] + ["cx%d.map ClassX.cc" % j for j in range(nxc)])]
        if clu:
            m = len(lf["facs"]); nn = len(lf["nodes"])
            d += ["def f%d : PairFac := PairFac.mk %s %s %s %s %d" % (i, "true" if f["two"] else "false", ftk(f["g"]), ftk(f["c"]), ftk(f["d"]), R) for i, (f, R) in enumerate(zip(lf["facs"], lf["R"]))]
            d += ["def n%d : NodeCert := NodeCert.mk %s %s %s %d" % (i, ftk(z), ftk((v[0], [], 0)), ftk((iv[0], [], 0)), dl) for i, (z, v, iv, dl) in enumerate(zip(lf["nodes"], lf["cands"], lf["invs"], lf["dls"]))]
            d += ["def h%d : Nat := %d" % (i, t[0]) for i, t in enumerate(lf["trees"])]
            d += ["def kc : Nat := %d" % lf["kc"], "def nus : List (Option TK) := [%s]" % ", ".join("none" if v is None else "some " + ftk(v) for v in lf["nus"])]
            d += ["def k%d : List TK := [%s]" % (i, ", ".join(ftk(f) for f in lf.get("pre", ([], [], []))[i])) for i in range(3)]
            d += ["def wts : List Pt := [%s]" % ", ".join(fpt(a) for a in lf["wts"]), "def cl : ClusterCert := ClusterCert.mk wts nus %s %s %d [%s] [%s] [%s] [%s]" % (ftk(k.one), "[" + ", ".join(ftk(f) for f in lf["nT"]) + "]", 1 << P, ", ".join("f%d" % i for i in range(m)),
                  ", ".join("n%d" % i for i in range(nn)), ", ".join("[%s]" % ", ".join(map(str, a)) for a in lf["lss"]), ", ".join("[%s]" % ", ".join(map(str, a)) for a in lf["Rvs"]))]
        w(Dm, d + ["end " + lp]); hd = ["import " + Dm, "namespace " + lp, opens]
        def thm(tag, stmt, tw):
            w("%s_L%d_%s" % (mpx, li, tag), ["import TTRFar1.%s" % {"TwL": "CL3.TwinV3", "TwS4": "SW.Twin4W", "TwX": "SW.TwinX"}.get(tw, "SW.TwinW")] + hd + ["theorem ok%s : %s = true := TTRFar1.%s.%s.ok (by decide +kernel)" % (tag, stmt, "CL3" if tw == "TwL" else "SW", tw), "end " + lp]); parts.append("%s_L%d_%s" % (mpx, li, tag))
        i4 = lf.get("i4") if clu else None
        if i4 is not None: thm("S", "checkCLStruct4W %s dc clsAll cl f%d" % (box, i4), "TwS4")
        else: thm("S", ("checkCLStructW %s dc clsAll cl" if clu else "checkStructW %s dc clsAll") % box, "TwS" if clu else "TwK")
        for ci in range(nch): thm("P%d" % ci, "checkClassesW %s %s cls%d" % (SWS, box, ci), "TwC")
        for j in range(nxc): thm("X%d" % j, "checkClassesX %s %s cx%d" % (SWS, box, j), "TwX")
        cur = "%s.okP0" % lp
        for ci in range(1, nch): cur = "(TTRFar1.SW.checkClassesW_append (sw := @SW@) c1P c1K c1Kd c1S3h %s.x0 %s.y0 %s.dx %s.dy %s.bc _ _ %s %s.okP%d)" % (lp, lp, lp, lp, lp, cur, lp, ci)
        rfl = "(rfl : %s.x0.ip = %s.x0.iq) (rfl : %s.y0.ip = %s.y0.iq)" % (lp, lp, lp, lp); CW = "C" if nxc else "W"
        if nxc:
            cur = "(clsOK_of_W (sw := %s) (by decide) hq3 %s %s)" % (SWS, rfl, cur)
            for j in range(nxc): cur = "(clsOK_append %s (clsOK_of_X (sw := %s) (by decide) hq3 %s %s.okX%d))" % (cur, SWS, rfl, lp, j)
        if clu:
            thm("L", "checkCLLoc c1P dx dy cl", "TwL")
            for i in range(nn): thm("N%d" % i, "checkCLNodesW %s clsAll cl k0 k1 k2 [n%d]" % (boxn, i), "TwN")
            nod = "%s.okN%d" % (lp, nn - 1)
            for i in range(nn - 2, -1, -1): nod = "(nodes_cons %s.okN%d %s)" % (lp, i, nod)
            dis = []
            for i, (h, t, nk) in enumerate(lf["trees"]):
                # big trees: the four subtrees as separate theorems, joined by tree_split
                chk, twt = ("checkCLTree0W", "TwT0") if i == i4 else ("checkCLTreeW", "TwT")
                split = nk > 120 and t[0] == "split"; subs = t[1] if split else [t]; nms = []; hx = ["import " + Dm, "import TTRFar1.SW.%s" % ("Twin4W" if i == i4 else "TwinW")]
                for j, st in enumerate(subs):
                    nm = "t%d_%d" % (i, j) if split else "t%d" % i; out = []; term = tree_defs(st, nm, out, [0]); sx, sy = ("true" if j >= 2 else "false"), ("true" if j % 2 else "false")
                    zz = "(ptSh pt0 %s %s (Nat.shiftRight h%d 1)) (Nat.shiftRight h%d 1)" % (sx, sy, i, i) if split else "pt0 h%d" % i; tag = "T%d_%d" % (i, j) if split else "T%d" % i
                    w("%s_L%d_%s" % (mpx, li, tag), hx + ["namespace " + lp, opens] + out + ["def %s : CellTree := %s" % (nm, term), "theorem ok%s : %s %s c1P c1K kc c1S3h x0 y0 dx dy bc cl f%d.g f%d.R %s %s = true := TTRFar1.SW.%s.ok (by decide +kernel)" % (tag, chk, SWS, i, i, zz, nm, twt)]
                      + (["theorem okR%d : Nat.ble f%d.R h%d = true := by decide +kernel" % (i, i, i), "theorem okH%d : Nat.beq (Nat.add (Nat.shiftRight h%d 1) (Nat.shiftRight h%d 1)) h%d = true := by decide +kernel" % (i, i, i, i)] if j == 0 else []) + ["end " + lp])
                    parts.append("%s_L%d_%s" % (mpx, li, tag)); nms.append("%s.ok%s" % (lp, tag))
                tr = "(tree_split%s %s.okH%d %s)" % ("0" if i == i4 else "", lp, i, " ".join(nms)) if split else nms[0]
                if i == i4:
                    fin.append("private theorem d4_%d : exists h : Nat, %s.f%d.R <= h /\\ SqKill0 @SW@ c1P %s.x0 %s.y0 %s.dx %s.dy %s.f%d.g %s.f%d.R pt0 h := disc0_of (by decide) hq3 %s %s.okR%d %s" % (li, lp, i, lp, lp, lp, lp, lp, i, lp, i, rfl, lp, i, tr)); dis.append("(disc_weak d4_%d)" % li)
                else: dis.append("(disc_of (by decide) hq3 %s %s.okR%d %s)" % (rfl, lp, i, tr))
            fin += ["private theorem disc_%d : forall f, Membership.mem %s.cl.facs f -> exists h : Nat, f.R <= h /\\ SqKill @SW@ c1P %s.x0 %s.y0 %s.dx %s.dy %s.cl f.g f.R pt0 h :=" % (li, lp, lp, lp, lp, lp, lp),
                    "  forall_mem_of [%s] (%s)" % (", ".join("%s.f%d" % (lp, i) for i in range(m)), "⟨%s⟩" % ", ".join(dis + ["trivial"]) if m == 0 else (dis[0] if m == 1 else "⟨%s⟩" % ", ".join(dis)))]
            bx = "boxCovered" + CW + "_of_cluster (k0 := %s.k0) (k1 := %s.k1) (k2 := %s.k2) %s %s.okS %s %s.okL %s disc_%d" % (lp, lp, lp, rfl, lp, cur, lp, nod, li)
            if i4 is not None: bx = bx.replace("_of_cluster (", "_of_cluster4 (f4 := %s.f%d) (" % (lp, i4)) + " d4_%d" % li
        else: bx = "boxCovered" + CW + "_of_classes %s %s.okS %s" % (rfl, lp, cur)
        fin += ["private theorem leaf_%d : BoxCoveredW @SW@ %s %s %s %s := by" % (li, fr(lf["c1"]), fr(lf["c2"]), fr(lf["r1"]), fr(lf["r2"])), "  have h := " + bx,
                "  exact box_of_eq h (by norm_num [%s.x0, p00, p01, p10, p11, Pt.val, dv, c1P]) (by norm_num [%s.y0, p00, p01, p10, p11, Pt.val, dv, c1P]) (by norm_num [%s.dx, c1P]) (by norm_num [%s.dy, c1P])" % (lp, lp, lp, lp)]
    for xi, lf in exts:
        fin += ["private theorem leaf_%s : BoxCoveredW @SW@ %s %s %s %s :=" % (xi, fr(lf["c1"]), fr(lf["c2"]), fr(lf["r1"]), fr(lf["r2"])), "  box_of_eq %s (by norm_num) (by norm_num) (by norm_num) (by norm_num)" % lf["thm"]]
    f = ["import C41Case1XT_v1", "import TTRFar1.SW.Box4W" + ("\nimport TTRFar1.SW.ClassX" if anyx else "") + ("\nimport TTRFar1.SW.LeafXY" if "--xy" in sys.argv else ""), "import %s_Anc" % mpx] + ["import " + m_ for m_ in parts] + ["import " + lf["mod"] for _, lf in exts] + ["set_option maxRecDepth 100000", "namespace %s.Final" % ns,
         "open TTR41CX.T1 R147KTTRW.C1NKB Smale6AllMasses.C41PfaffOps Smale6AllMasses.C41Case1XTOps TTRFar1.SW " + ns, "open TTRFar1.CL3 (PairFac NodeCert ClusterCert pt0)", "", "private theorem hq3 : checkSqrt3Half c1P c1S3h = true := by decide +kernel", ""] + fin; glue = []; cnt = [0]
    def nm(n):
        if n["leaf"] is not None: return "leaf_%s" % n["leaf_idx"]
        a, b = nm(n["children"][0]), nm(n["children"][1]); c = "cov_%d" % cnt[0]; cnt[0] += 1; e4 = "(by norm_num) (by norm_num) (by norm_num) (by norm_num)"
        glue.append("private theorem %s : BoxCoveredW @SW@ %s %s %s %s :=\n  %s (box_of_eq %s %s) (box_of_eq %s %s)" % (c, fr(n["c1"]), fr(n["c2"]), fr(n["r1"]), fr(n["r2"]), "split_x" if n["split"] == "x" else "split_y", a, e4, b, e4)); return c
    root = nm(tree); th = "tile_%s_covered" % tile; thw = th + "W"
    end = ["", "theorem %s : BoxCoveredW @SW@ %s %s %s %s :=" % (thw, fr(tree["c1"]), fr(tree["c2"]), fr(tree["r1"]), fr(tree["r2"])), "  " + root]
    XY = "--xy" in sys.argv
    if orig is not None and XY: end += ["", "theorem %s : BoxCovered1 C1Chart.XY %s %s %s %s :=" % ((th,) + tuple(fr(z) for z in orig)), "  %s %s (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)" % ("boxCovered1XY_of_W_swap" if SW else "boxCovered1XY_of_W", thw)]
    elif orig is not None: end += ["", "theorem %s : BoxCovered1 C1Chart.XT %s %s %s %s :=" % ((th,) + tuple(fr(z) for z in orig)), "  boxCovered1_of_W_swap %s (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)" % thw if SW else "  boxCovered1_of_W %s" % thw]
    else: th = thw
    w(mpx + "_Final", f + glue + end + ["", "end %s.Final" % ns, "", "#print axioms %s.Final.%s" % (ns, th)])
    ncl = sum(1 for _, l in leaves if l["kind"] == "cluster")
    json.dump(dict(tile_id=tile, chart="XT", kd=kd, leaves=len(leaves), cluster_leaves=ncl, degen4_leaves=sum(1 for _, l in leaves if l.get("i4") is not None), squares=sum(l.get("ncells", 0) for _, l in leaves), anc_mod=mpx + "_Anc", data_mods=["%s_L%d_D" % (mpx, i) for i in range(len(leaves))], part_mods=parts,
                   ext_mods=[lf["mod"] for _, lf in exts], final_mod=mpx + "_Final", final_thm="%s.Final.%s" % (ns, th)), open(os.path.join(od, mpx + "_plan.json"), "w"), indent=1)
    tot = 0
    for fn in sorted(os.listdir(od)):
        if fn.endswith(".lean"):
            L = open(os.path.join(od, fn)).read().split("\n"); O = []
            for ln in L:
                if ln.startswith("def "): ln = "noncomputable " + ln; tot += 1
                O.append(ln)
            open(os.path.join(od, fn), "w").write("\n".join(O))
    print("[CL EMIT DONE] %s: %d leaves (%d cluster), %d part modules, %d noncomputable defs -> %s" % (mpx, len(leaves), ncl, len(parts), tot, od), flush=True)
