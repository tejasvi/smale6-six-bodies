"""solutions of the limit equations, third form"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
os.environ.setdefault("OMP_NUM_THREADS", "1"); os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import math, time
import numpy as np
import lp1_census_v2 as C2
import lp1_homotopy_v4 as HT
import lp1_census_v5 as C5

def x_monomials(P):
    U2, U3, e, m2, m3 = P["u2"], P["u3"], P["eps"], P["m2"], P["m3"]
    k1 = e ** 2 * U2 ** 2 - 1; k2 = e ** 2 * U3 ** 2 - 1
    A = U3 ** 2 - U2 ** 2
    P1x = U3 ** 2 * (e ** 3 * U2 ** 2 + m2)
    return [
        [(k1, (2, 0, 2, 0, 0)), (-k1 * e ** 4 * U2 ** 2, (0, 0, 2, 0, 0)), (-U2 ** 2, (2, 0, 0, 0, 0))],
        [(k2, (0, 2, 0, 2, 0)), (-k2 * e ** 4 * U3 ** 2, (0, 0, 0, 2, 0)), (-U3 ** 2, (0, 2, 0, 0, 0))],
        [(A * U2 ** 2, (0, 2, 0, 0, 2)), (-A * U3 ** 2, (2, 0, 0, 0, 2)), (-U2 ** 2 * U3 ** 2, (2, 2, 0, 0, 0))],
        [(e ** 6 * U2 ** 2 * U3 ** 2, (0, 0, 0, 0, 0)), (m2 * U3 ** 2, (3, 0, 0, 0, 0)), (m3 * U2 ** 2, (0, 3, 0, 0, 0))],
        [(P1x * e ** 6 * U2 ** 4, (0, 2, 3, 0, 0)), (-P1x, (2, 2, 3, 0, 0)),
         (m3 * U2 ** 2 * e ** 6 * U3 ** 4, (2, 0, 0, 3, 0)), (-m3 * U2 ** 2, (2, 2, 0, 3, 0)),
         (m3 * U2 ** 6, (0, 2, 0, 0, 3)), (-m3 * U2 ** 2 * U3 ** 4, (2, 0, 0, 0, 3))],
    ]

def x_to_lp1(zX, e):
    return np.array([zX[0] / e ** 2, zX[1] / e ** 2, zX[2], zX[3], zX[4] / e ** 2], dtype=complex)

def run_chart(monos, P, rng, tries):
    H = HT.homog(monos)
    ends = []
    for trial in range(tries):
        Z, F, JF, failed, reached, steps = HT.track(H, rng)
        for (q, z) in HT.affine_solutions(Z, F, JF, reached, zmin=1e-12):
            ends.append(z)
    return ends

def census_root(P, rng, tries=2):
    e = P["eps"]
    out = []
    for z in run_chart(HT.lp1_monomials(P), P, rng, tries):
        zp, rel, cond = C5.polish(z, P)
        if not np.all(np.isfinite(zp)) or rel > 1e-9:
            continue
        big = max(1.0, float(np.max(np.abs(zp))))
        if min(abs(zp[0]), abs(zp[1])) < 1e-8 * big or float(np.max(np.abs(zp))) > 1.0 / e:
            continue
        zc = C2.canon(zp)
        if not any(np.max(np.abs(zc - c) / np.maximum(np.abs(c), 1e-12)) < 1e-6 for c, _ in out):
            out.append((zc, "L"))
    nL = len(out)
    for zX in run_chart(x_monomials(P), P, rng, tries):
        if not np.all(np.isfinite(zX)) or min(abs(zX[0]), abs(zX[1])) < e:
            continue
        z = x_to_lp1(zX, e)
        zp, rel, cond = C5.polish(z, P)
        if not np.all(np.isfinite(zp)) or rel > 1e-9:
            continue
        zc = C2.canon(zp)
        if not any(np.max(np.abs(zc - c) / np.maximum(np.abs(c), 1e-12)) < 1e-6 for c, _ in out):
            out.append((zc, "X"))
    return out, nL

def main():
    pts, outf = sys.argv[1], sys.argv[2]
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    which = sys.argv[4] if len(sys.argv) > 4 else "12"
    tries = int(os.environ.get("TRIES", "2"))
    rng = np.random.default_rng(seed)
    rows = []
    with open(pts) as f:
        for line in f:
            if line.strip() and not line.startswith("#"):
                p = line.split()
                rows.append((p[0],) + tuple(float(v) for v in p[1:7]))
    with open(outf, "w") as fo, open(outf + ".summary", "w") as fs:
        fo.write("tag\troot\tk\tchart\txt\tyt\tc12t\tc13t\tc23t\tabs_m5\tim_m5_rel\tre_MT\tim_MT\tkapeff_re\tkapeff_im\tT3rel\ttest4\tm5t_abs\n")
        for (tag, m1, m2, m3, t, d2, d3) in rows:
            zz2, zz3 = C2.zzT(t, 1.0, d2), C2.zzT(t, 1.0, d3)
            near, rts = C2.near_roots(m1, m2, m3, zz2, zz3, m1, 1.0)
            kT = C2.kapT(t)
            for ri, ((u2, u3), dev) in enumerate(near):
                if str(ri + 1) not in which:
                    continue
                t0 = time.time()
                P = dict(u2=u2, u3=u3, eps=m1, mu=1.0, m2=m2, m3=m3)
                cls, nL = census_root(P, rng, tries)
                cnt = dict(real=0, light=0, negMT=0, t4=0)
                minim_L = math.inf; minT3_L = math.inf
                for k, (z, ch) in enumerate(cls):
                    dv = C2.derived(z, P)
                    m5 = dv["m5"]; MT = dv["MT"]; ke = dv["kapeff"]
                    imrel = abs(m5.imag) / max(abs(m5), 1e-300)
                    T3rel = abs(ke - kT) / kT
                    t4 = int(abs(ke) < 9)
                    if imrel < 1e-6: cnt["real"] += 1
                    if abs(MT) < 1e-3: cnt["light"] += 1
                    if MT.real < 0: cnt["negMT"] += 1
                    cnt["t4"] += t4
                    if ch == "L":
                        minim_L = min(minim_L, imrel); minT3_L = min(minT3_L, T3rel)
                    fo.write("%s\tN%d\t%d\t%s\t%.8g%+.8gj\t%.8g%+.8gj\t%.8g%+.8gj\t%.8g%+.8gj\t%.8g%+.8gj\t%.4e\t%.4e\t%.4e\t%.4e\t%.6g\t%.6g\t%.4e\t%d\t%.4e\n" % (
                        tag, ri + 1, k, ch, z[0].real, z[0].imag, z[1].real, z[1].imag, z[2].real, z[2].imag, z[3].real, z[3].imag,
                        z[4].real, z[4].imag, abs(m5), imrel, MT.real, MT.imag, ke.real, ke.imag, T3rel, t4, abs(dv["m5t"])))
                fs.write("%s\tm1=%g m2=%g m3=%g t=%g d=(%g,%g)\tN%d\tu2t=%.6g%+.6gj\tclasses=%d (L %d, X %d)\treal_m5=%d\tabsMT<1e-3=%d\tReMT<0=%d\ttest4=%d\tL:min_im_rel=%.3e min_T3rel=%.3e\tsec=%.1f\n" % (
                    tag, m1, m2, m3, t, d2, d3, ri + 1, u2.real, u2.imag, len(cls), nL, len(cls) - nL, cnt["real"], cnt["light"],
                    cnt["negMT"], cnt["t4"], minim_L, minT3_L, time.time() - t0))
                fs.flush(); fo.flush()

if __name__ == "__main__":
    main()
