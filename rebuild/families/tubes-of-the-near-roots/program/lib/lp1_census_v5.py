import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
os.environ.setdefault('OMP_NUM_THREADS', '1')
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import math, time
import numpy as np
import lp1_census_v2 as C2
import lp1_homotopy_v3 as HT

def polish(z, P, iters=12):
    Z = z[None, :].copy()
    for it in range(iters):
        F, J = C2.FJ(Z, P)
        try:
            dz = np.linalg.solve(J[0], -F[0])
        except np.linalg.LinAlgError:
            break
        Z[0] = Z[0] + dz
    F, J = C2.FJ(Z, P)
    S = C2.scale_of(Z, P)
    rel = float(np.max(np.abs(F[0]) / np.maximum(S[0], 1e-300)))
    try:
        sv = np.linalg.svd(J[0], compute_uv=False)
        cond = float(sv[-1] / sv[0])
    except Exception:
        cond = float('nan')
    return (Z[0], rel, cond)

def census_root(P, rng, tries=2):
    allcls = []
    info = []
    for trial in range(tries):
        H = HT.homog(HT.lp1_monomials(P))
        Z, F, JF, failed, reached, steps = HT.track(H, rng)
        sols = HT.affine_solutions(Z, F, JF, reached)
        ninf = int(reached.sum()) - len(sols)
        good = 0
        spur = 0
        dupc = 0
        for q, z in sols:
            zp, rel, cond = polish(z, P)
            if not np.all(np.isfinite(zp)) or rel > 1e-09:
                spur += 1
                continue
            big = max(1.0, float(np.max(np.abs(zp))))
            if min(abs(zp[0]), abs(zp[1])) < 1e-08 * big:
                spur += 1
                continue
            zc = C2.canon(zp)
            dup = False
            for w in allcls:
                if np.max(np.abs(zc - w[0]) / np.maximum(np.abs(w[0]), 1e-12)) < 1e-07:
                    dup = True
                    break
            if not dup:
                allcls.append((zc, rel, cond))
            else:
                dupc += 1
            good += 1
        info.append(dict(trial=trial, failed=int(failed.sum()), reached=int(reached.sum()), finite=len(sols), atinf=ninf, good=good, spur=spur, steps=steps, ncls=len(allcls), dup=dupc))
    return (allcls, info)

def main():
    pts, out = (sys.argv[1], sys.argv[2])
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    which = sys.argv[4] if len(sys.argv) > 4 else '12'
    rng = np.random.default_rng(seed)
    rows = []
    with open(pts) as f:
        for line in f:
            if not line.strip() or line.startswith('#'):
                continue
            p = line.split()
            rows.append((p[0], float(p[1]), float(p[2]), float(p[3]), float(p[4]), float(p[5]), float(p[6])))
    with open(out, 'w') as fo, open(out + '.summary', 'w') as fs:
        fo.write('tag\troot\tk\txt\tyt\tc12t\tc13t\tc23t\tabs_m5\tim_m5_rel\tre_MT\tim_MT\tkapeff_re\tkapeff_im\tT3rel\ttest4\tm5t_abs\trelres\tcond\n')
        for tag, m1, m2, m3, t, d2, d3 in rows:
            eps, mu = (m1, 1.0)
            zz2, zz3 = (C2.zzT(t, 1.0, d2), C2.zzT(t, 1.0, d3))
            near, rts = C2.near_roots(m1, m2, m3, zz2, zz3, eps, mu)
            kT = C2.kapT(t)
            for ri, ((u2, u3), dev) in enumerate(near):
                if str(ri + 1) not in which:
                    continue
                t0 = time.time()
                P = dict(u2=u2, u3=u3, eps=eps, mu=mu, m2=m2, m3=m3)
                cls, info = census_root(P, rng)
                nreal = 0
                nlight = 0
                nT3 = 0
                nIm = 0
                n4 = 0
                for k, (z, rel, cond) in enumerate(cls):
                    dv = C2.derived(z, P)
                    m5 = dv['m5']
                    MT = dv['MT']
                    ke = dv['kapeff']
                    imrel = abs(m5.imag) / max(abs(m5), 1e-300)
                    T3rel = abs(ke - kT) / kT
                    t4 = int(abs(ke) < 9)
                    if imrel < 1e-06:
                        nreal += 1
                    if abs(MT) < 0.001:
                        nlight += 1
                    fo.write('%s\tN%d\t%d\t%.8g%+.8gj\t%.8g%+.8gj\t%.8g%+.8gj\t%.8g%+.8gj\t%.8g%+.8gj\t%.4e\t%.4e\t%.4e\t%.4e\t%.6g\t%.6g\t%.4e\t%d\t%.4e\t%.1e\t%.2e\n' % (tag, ri + 1, k, z[0].real, z[0].imag, z[1].real, z[1].imag, z[2].real, z[2].imag, z[3].real, z[3].imag, z[4].real, z[4].imag, abs(m5), imrel, MT.real, MT.imag, ke.real, ke.imag, T3rel, t4, abs(dv['m5t']), rel, cond))
                fs.write('%s\tm1=%g m2=%g m3=%g t=%g d=(%g,%g)\tN%d\tu2t=%.6g%+.6gj dev=%.2e\tclasses=%d\treal_m5=%d\tabsMT<1e-3=%d\tinfo=%s\tsec=%.1f\n' % (tag, m1, m2, m3, t, d2, d3, ri + 1, u2.real, u2.imag, dev, len(cls), nreal, nlight, ';'.join(('t%d:fail%d,reach%d,fin%d,inf%d,good%d,spur%d,dup%d,cls%d,steps%d' % (i['trial'], i['failed'], i['reached'], i['finite'], i['atinf'], i['good'], i['spur'], i['dup'], i['ncls'], i['steps']) for i in info)), time.time() - t0))
                fs.flush()
                fo.flush()
if __name__ == '__main__':
    main()
