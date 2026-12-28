"""start points for boxes beside a curve on which two solutions run together: the classes near the root, four of them in a chart of their own"""
import os, sys, json, subprocess, math, cmath
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import mm_esc_probe_v1 as E

def centre(BASE, p0, p1, p2):
    if BASE == "Ka":
        tau = p0; eps = tau ** 3; h = p1 * eps ** 3
    elif BASE == "Kh":
        tau = p0; eps = tau ** 3; h = p1
    elif BASE == "MC":
        tau = p0 * p1; eps = tau ** 3; h = p1 ** 9
    elif BASE == "N":
        tau = p0; eps = tau ** 3; h = 1 - eps - 2 * p1
    else:
        raise ValueError(BASE)
    m2 = (1 - eps - h) / 2
    return tau, eps, h, m2, p2

def to_W(zm, eps, m2):
    m3 = 1 - eps - m2
    H = (m3 - m2) + eps ** 3
    U2, U3, Xh, dh, C12, C13, Ch = zm
    return np.array([U2, U3, H / Xh, dh / Xh, C12, C13, Ch / Xh], dtype=complex)

def rows_W_np(z, eps, m2, t):
    import rows_w as KP
    m3 = 1 - eps - m2
    return KP.rows_W(list(z), eps, m2, m3, t ** 3 + 1j, t ** 3 - 1j)

def to_M(wX, eps, m2):
    U2, U3, X, Y, C12, C13, C23 = wX
    m3 = 1 - eps - m2
    H = (m3 - m2) + eps ** 3
    Xh = H * X
    return np.array([U2, U3, Xh, (H * Y - Xh) / eps ** 3, C12, C13, H * C23], dtype=complex)

def main():
    BASE, ref = sys.argv[1], sys.argv[2]
    global XYCHART
    XYCHART = os.environ.get("XYCHART", "W" if BASE == "N" else "M")
    pq = [Fr(x) for x in sys.argv[3:6]]
    outp = sys.argv[6]
    ht = sys.argv[7] if len(sys.argv) > 7 else "0"
    htrk_min = float(os.environ.get("HTRK", "3e-3"))
    tau, eps, h, m2c, t = centre(BASE, *[float(q) for q in pq])
    htrk = max(htrk_min, h)
    m2t = (1 - eps - htrk) / 2
    raw = outp + ".track.json"
    cmd = [sys.executable, "-I", os.path.join(HERE, "lp1_seedcont_v4.py"), "track", ref, repr(tau), repr(m2t), repr(t), raw, ht]
    r = subprocess.run(cmd, capture_output=True, text=True, timeout=1500)
    print("base %s centre tau %.6g h %.4g m2 %.10g t %.6g | h_trk %.4g | seedcont rc %d | %s" % (
        BASE, tau, h, m2c, t, htrk, r.returncode, r.stdout.strip().replace("\n", " | ")[:500]), flush=True)
    if r.returncode not in (0, 4) or not os.path.exists(raw):
        print(r.stderr[-1500:], flush=True)
        sys.exit(4)
    d = json.load(open(raw))
    worst_kept = 0.0
    SR = set(x.strip() for x in os.environ.get("SEEDROOTS", "").split(",") if x.strip())
    roots_used = [(rn, R) for rn, R in d["roots"].items() if not SR or rn[1:] in SR]
    for rn, R in roots_used:
        if R.get("bad", 1) != 0 or not R.get("check", {}).get("umatch", False):
            print("seedcont root %s incomplete: bad %s check %s" % (rn, R.get("bad"), R.get("check")), flush=True)
            sys.exit(4)
        for c in R["L"]:
            worst_kept = max(worst_kept, c.get("res", 0.0))
        for c in R["X"]:
            z = [complex(a, b) for a, b in c["z"]]
            if abs(z[2] / z[3] - 1) >= 0.05:
                worst_kept = max(worst_kept, c.get("res", 0.0))
    print("seedcont kept-class max residual %.2e" % worst_kept, flush=True)
    if worst_kept > 1e-8:
        sys.exit(4)
    bcut = float(os.environ.get('BCUT', '0.3'))
    bforce = set(x.strip() for x in os.environ.get('BFORCE', '').split(',') if x.strip())
    refB = eps ** (-2.0 / 3)
    out = dict(base=BASE, pins=[str(q) for q in pq], tau=tau, h=h, m2=m2c, t=t, d2=d["d2"], d3=d["d3"], htrk=htrk, roots={}, seeds=[], bcut=bcut)
    cnt = {}
    for rn, R in roots_used:
        lab = rn[1:]
        sign = 1 if lab == "1" else -1
        U2, U3, zz = E.uroot(eps, m2c, t, sign)
        (u2r, u2i), (u3r, u3i) = R["u"]
        if abs(U2 - complex(u2r, u2i)) > 0.05 * max(1, abs(U2)):
            print("WARNING root %s: centre U2 %s vs tracked %s" % (lab, U2, complex(u2r, u2i)), flush=True)
        out["roots"][lab] = dict(u2=[U2.real, U2.imag], u3=[U3.real, U3.imag], U2=[U2.real, U2.imag])
        k = 0
        xy = []
        for c in R["X"]:
            z = [complex(a, b) for a, b in c["z"]]
            if abs(z[2] / z[3] - 1) < 0.05:
                xy.append(np.array(z))
                continue
            out["seeds"].append(dict(fam="X", cls=k, root=int(lab), z=c["z"])); k += 1
        for c in R["L"]:
            z = [complex(a, b) for a, b in c["z"]]
            if abs(z[6]) > bcut * refB or ('%s:%d' % (lab, k)) in bforce:
                u2, u3, x, y = z[0], z[1], z[2], z[3]
                be = (u2 * u2 * y * y - u3 * u3 * x * x) / tau ** 4
                zb = z[:6] + [z[6] * tau ** 2, be]
                out["seeds"].append(dict(fam="B", cls=k, root=int(lab), z=[[v.real, v.imag] for v in zb]))
            else:
                out["seeds"].append(dict(fam="L", cls=k, root=int(lab), z=c["z"]))
            k += 1
        starts = []
        if os.environ.get("E2MODE", "auto") == "only":
            pass
        elif htrk == h and len(xy) == 4:
            starts = [("trk", to_M(z, eps, m2t)) for z in xy]
        else:
            for s1 in (1, -1):
                for s2 in (1, -1):
                    z0, zzc = E.seed_M(eps, m2c, t, sign, s1, s2, 1)
                    starts.append(("asy(%d,%d)" % (s1, s2), z0))
        ms = []
        for how, z0 in starts:
            zm, cond = E.newton(E.rows_M, z0, (eps, m2c, zz))
            if zm is None:
                print("root %s chart M seed %s: Newton FAILED at the centre" % (lab, how), flush=True)
                continue
            if any(float(np.max(np.abs(zm - q))) < 1e-8 * max(1.0, float(np.max(np.abs(q)))) for q in ms):
                print("root %s chart M seed %s: DUPLICATE" % (lab, how), flush=True)
                continue
            ms.append(zm)
            if XYCHART == "W":
                zw0 = to_W(zm, eps, m2c)
                zw, condw = E.newton(rows_W_np, zw0, (eps, m2c, t))
                if zw is None:
                    print("root %s chart W seed %s: Newton FAILED at the centre" % (lab, how), flush=True)
                    continue
                out["seeds"].append(dict(fam="W", cls=k, root=int(lab), z=[[v.real, v.imag] for v in zw], how=how, cond=condw,
                                         xi=abs(zw[2]))); k += 1
            else:
                out["seeds"].append(dict(fam="M", cls=k, root=int(lab), z=[[v.real, v.imag] for v in zm], how=how, cond=cond)); k += 1
        dmin = min([float(np.max(np.abs(a - b))) for i, a in enumerate(ms) for b in ms[i + 1:]] or [float("nan")])
        print("root %s: %d X = Y X-classes dropped, %d chart M classes (min pairwise dist %.3e, max|Xh| %.3e)" % (
            lab, len(xy), len(ms), dmin, max([abs(z[2]) for z in ms] or [float("nan")])), flush=True)
    for s in out["seeds"]:
        key = (s["root"], s["fam"])
        cnt[key] = cnt.get(key, 0) + 1
    out["counts"] = {"%d%s" % kk: v for kk, v in sorted(cnt.items())}
    json.dump(out, open(outp, "w"))
    print("counts", out["counts"], flush=True)

if __name__ == "__main__":
    main()
