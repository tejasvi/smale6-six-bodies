"""the classes of solutions near the root"""
import os
os.environ.setdefault("OMP_NUM_THREADS", "1"); os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import sys, math, cmath
import numpy as np

def zzT(t, s, d):
    return (t ** 3 + s * d * 1j) / (t ** 3 + s * 1j)

def kapT(t):
    return 1.0 + (t + 1.0 / t) ** 3

def roots(c, bits=320):
    """the roots of the polynomial with the coefficients c: the values of np.roots, whose last digits hang on the version of the C library, refined by Newton's
    method in whole numbers (a number x stands as x 2^bits) and rounded once, so they are the same on every machine"""
    one = 1 << bits

    def whole(x):
        n, d = float(x).as_integer_ratio()
        assert one % d == 0                                             # nothing is lost: the numbers have far fewer places
        return n * (one // d)
    p = [(whole(complex(a).real), whole(complex(a).imag)) for a in c]
    out = []
    for r in np.roots(c):
        x, y = whole(r.real), whole(r.imag)
        for _ in range(12):
            a, b, u, v = 0, 0, 0, 0                                     # the polynomial and its derivative by Horner's rule
            for q, s in p:
                u, v = ((u * x - v * y) >> bits) + a, ((u * y + v * x) >> bits) + b
                a, b = ((a * x - b * y) >> bits) + q, ((a * y + b * x) >> bits) + s
            n = u * u + v * v
            dx, dy = (a * u + b * v) * one // n, (b * u - a * v) * one // n
            x, y = x - dx, y - dy
            if abs(dx) + abs(dy) < 1 << 100:
                break
        out.append(complex(x / one, y / one))
    return out

def uroots(m1, m2, m3, zz2, zz3, eps, mu):
    k = -1.0 / (m3 * zz3)
    a0 = mu; a1 = m2 * zz2
    s0, s1, s2 = mu * mu, 2 * mu * a1, a1 * a1
    c4 = mu * eps ** 3 * k * k * s2
    c3 = mu * eps ** 3 * k * k * s1
    c2 = mu * eps ** 3 * k * k * s0 + m2 * k * k * s2 + m3
    c1 = m2 * k * k * s1
    c0 = m2 * k * k * s0
    r = roots([c4, c3, c2, c1, c0])
    return [(complex(u), complex(k * (mu + a1 * u))) for u in r]

def near_roots(m1, m2, m3, zz2, zz3, eps, mu):
    rts = uroots(m1, m2, m3, zz2, zz3, eps, mu)
    q = m3 ** 1.5 / math.sqrt(m2)
    lead1 = -mu / (m2 * zz2 + 1j * zz3 * q)
    lead2 = -mu / (m2 * zz2 - 1j * zz3 * q)
    out = []
    for lead in (lead1, lead2):
        j = min(range(len(rts)), key=lambda i: abs(rts[i][0] - lead))
        out.append((rts[j], abs(rts[j][0] - lead) / max(abs(lead), 1e-300)))
    return out, rts

def FJ(Z, P):
    x, y, c12, c13, c23 = Z[:, 0], Z[:, 1], Z[:, 2], Z[:, 3], Z[:, 4]
    u2, u3, eps, mu, m2, m3 = P["u2"], P["u3"], P["eps"], P["mu"], P["m2"], P["m3"]
    e2u2 = eps ** 2 * u2 ** 2 - 1; e2u3 = eps ** 2 * u3 ** 2 - 1
    A = u3 ** 2 - u2 ** 2
    B = u2 ** 2 * y ** 2 - u3 ** 2 * x ** 2
    P1 = u3 ** 2 * (mu * eps ** 3 * u2 ** 2 + m2)
    q2 = eps ** 2 * u2 ** 4 - x ** 2
    q3 = eps ** 2 * u3 ** 4 - y ** 2
    q23 = u2 ** 4 * y ** 2 - u3 ** 4 * x ** 2
    F = np.empty_like(Z)
    F[:, 0] = c12 ** 2 * e2u2 * (x ** 2 - u2 ** 2) - u2 ** 2 * x ** 2
    F[:, 1] = c13 ** 2 * e2u3 * (y ** 2 - u3 ** 2) - u3 ** 2 * y ** 2
    F[:, 2] = c23 ** 2 * A * B - u2 ** 2 * u3 ** 2 * x ** 2 * y ** 2
    F[:, 3] = mu * u2 ** 2 * u3 ** 2 + m2 * x ** 3 * u3 ** 2 + m3 * y ** 3 * u2 ** 2
    F[:, 4] = c12 ** 3 * P1 * q2 * y ** 2 + m3 * c13 ** 3 * u2 ** 2 * x ** 2 * q3 + eps ** 2 * m3 * c23 ** 3 * u2 ** 2 * q23
    N = Z.shape[0]
    J = np.zeros((N, 5, 5), dtype=complex)
    J[:, 0, 0] = c12 ** 2 * e2u2 * 2 * x - 2 * u2 ** 2 * x
    J[:, 0, 2] = 2 * c12 * e2u2 * (x ** 2 - u2 ** 2)
    J[:, 1, 1] = c13 ** 2 * e2u3 * 2 * y - 2 * u3 ** 2 * y
    J[:, 1, 3] = 2 * c13 * e2u3 * (y ** 2 - u3 ** 2)
    J[:, 2, 0] = c23 ** 2 * A * (-2 * u3 ** 2 * x) - 2 * u2 ** 2 * u3 ** 2 * x * y ** 2
    J[:, 2, 1] = c23 ** 2 * A * (2 * u2 ** 2 * y) - 2 * u2 ** 2 * u3 ** 2 * x ** 2 * y
    J[:, 2, 4] = 2 * c23 * A * B
    J[:, 3, 0] = 3 * m2 * x ** 2 * u3 ** 2
    J[:, 3, 1] = 3 * m3 * y ** 2 * u2 ** 2
    J[:, 4, 0] = c12 ** 3 * P1 * y ** 2 * (-2 * x) + m3 * c13 ** 3 * u2 ** 2 * 2 * x * q3 + eps ** 2 * m3 * c23 ** 3 * u2 ** 2 * (-2 * u3 ** 4 * x)
    J[:, 4, 1] = c12 ** 3 * P1 * q2 * 2 * y + m3 * c13 ** 3 * u2 ** 2 * x ** 2 * (-2 * y) + eps ** 2 * m3 * c23 ** 3 * u2 ** 2 * (2 * u2 ** 4 * y)
    J[:, 4, 2] = 3 * c12 ** 2 * P1 * q2 * y ** 2
    J[:, 4, 3] = 3 * m3 * c13 ** 2 * u2 ** 2 * x ** 2 * q3
    J[:, 4, 4] = 3 * eps ** 2 * m3 * c23 ** 2 * u2 ** 2 * q23
    return F, J

def scale_of(Z, P):
    x, y, c12, c13, c23 = [np.abs(Z[:, i]) for i in range(5)]
    u2, u3, eps, mu, m2, m3 = abs(P["u2"]), abs(P["u3"]), P["eps"], P["mu"], P["m2"], P["m3"]
    s = np.empty(Z.shape, dtype=float)
    s[:, 0] = c12 ** 2 * (eps ** 2 * u2 ** 2 + 1) * (x ** 2 + u2 ** 2) + u2 ** 2 * x ** 2
    s[:, 1] = c13 ** 2 * (eps ** 2 * u3 ** 2 + 1) * (y ** 2 + u3 ** 2) + u3 ** 2 * y ** 2
    s[:, 2] = c23 ** 2 * (u3 ** 2 + u2 ** 2) * (u2 ** 2 * y ** 2 + u3 ** 2 * x ** 2) + u2 ** 2 * u3 ** 2 * x ** 2 * y ** 2
    s[:, 3] = mu * u2 ** 2 * u3 ** 2 + m2 * x ** 3 * u3 ** 2 + m3 * y ** 3 * u2 ** 2
    P1 = u3 ** 2 * (mu * eps ** 3 * u2 ** 2 + m2)
    s[:, 4] = (c12 ** 3 * P1 * (eps ** 2 * u2 ** 4 + x ** 2) * y ** 2 + m3 * c13 ** 3 * u2 ** 2 * x ** 2 * (eps ** 2 * u3 ** 4 + y ** 2)
               + eps ** 2 * m3 * c23 ** 3 * u2 ** 2 * (u2 ** 4 * y ** 2 + u3 ** 4 * x ** 2))
    return s

def starts(N, P, rng, lo, hi):
    u2, u3, mu, m2, m3, eps = P["u2"], P["u3"], P["mu"], P["m2"], P["m3"], P["eps"]
    mag = np.exp(rng.uniform(math.log(lo), math.log(hi), N))
    x = mag * np.exp(1j * rng.uniform(0, 2 * math.pi, N))
    y3 = -(mu * u2 ** 2 * u3 ** 2 + m2 * x ** 3 * u3 ** 2) / (m3 * u2 ** 2)
    br = rng.integers(0, 3, N)
    y = np.abs(y3) ** (1.0 / 3) * np.exp(1j * (np.angle(y3) + 2 * math.pi * br) / 3)
    e2u2 = eps ** 2 * u2 ** 2 - 1; e2u3 = eps ** 2 * u3 ** 2 - 1
    c12 = np.sqrt(u2 ** 2 * x ** 2 / (e2u2 * (x ** 2 - u2 ** 2)) + 0j) * rng.choice([-1, 1], N)
    c13 = np.sqrt(u3 ** 2 * y ** 2 / (e2u3 * (y ** 2 - u3 ** 2)) + 0j) * rng.choice([-1, 1], N)
    A = u3 ** 2 - u2 ** 2
    B = u2 ** 2 * y ** 2 - u3 ** 2 * x ** 2
    c23 = np.sqrt(u2 ** 2 * u3 ** 2 * x ** 2 * y ** 2 / (A * B) + 0j) * rng.choice([-1, 1], N)
    return np.stack([x, y, c12, c13, c23], axis=1)

def newton(Z, P, iters=80):
    for it in range(iters):
        F, J = FJ(Z, P)
        ok = np.all(np.isfinite(F), axis=1) & np.all(np.isfinite(J.reshape(len(Z), -1)), axis=1)
        dZ = np.zeros_like(Z)
        try:
            dZ[ok] = np.linalg.solve(J[ok], -F[ok][..., None])[..., 0]
        except np.linalg.LinAlgError:
            for i in np.where(ok)[0]:
                try:
                    dZ[i] = np.linalg.solve(J[i], -F[i])
                except np.linalg.LinAlgError:
                    ok[i] = False
        nz = np.maximum(np.abs(Z), 1e-12)
        rel = np.max(np.abs(dZ) / nz, axis=1)
        fac = np.where(rel > 2.0, 2.0 / np.maximum(rel, 1e-300), 1.0)
        Z = Z + dZ * fac[:, None]
        Z[~ok] = np.nan
    return Z

def canon(z):
    c12 = z[2]
    if c12.real < 0 or (c12.real == 0 and c12.imag < 0):
        z = z.copy(); z[2:] = -z[2:]
    return z

def classes_over(P, rng, nstart=20000, rounds=int(os.environ.get('ROUNDS', '15')), lo=float(os.environ.get('LO', '0.02')), hi=float(os.environ.get('HI', '50'))):
    found = []
    def add(z):
        for w in found:
            if np.max(np.abs(z - w) / np.maximum(np.abs(w), 1e-12)) < 1e-6:
                return False
        found.append(z)
        return True
    history = []
    for r in range(rounds):
        Z = starts(nstart, P, rng, lo, hi)
        Z = newton(Z, P)
        F, J = FJ(Z, P)
        S = scale_of(Z, P)
        good = np.all(np.isfinite(Z), axis=1)
        relres = np.where(good, np.max(np.abs(F) / np.maximum(S, 1e-300), axis=1), np.inf)
        new = 0
        for i in np.where(relres < 1e-10)[0]:
            z = Z[i]
            if np.min(np.abs(z[:2])) < 1e-9 * max(1.0, np.max(np.abs(z))):
                continue
            if add(canon(z)):
                new += 1
        history.append(new)
        if r >= 3 and history[-1] == 0 and history[-2] == 0 and history[-3] == 0:
            break
    return found, history

def derived(z, P):
    x, y, c12, c13, c23 = z
    u2, u3, eps, mu, m2, m3 = P["u2"], P["u3"], P["eps"], P["mu"], P["m2"], P["m3"]
    B1 = (eps * (mu * c12 ** 3 * u2 ** 2 * u3 ** 2 * (eps ** 2 * u2 ** 2 - 1) + m2 * c12 ** 3 * u3 ** 2 * x ** 3 * (eps ** 2 * u2 ** 2 - 1)
                 + m3 * c13 ** 3 * u2 ** 2 * x ** 3 * (eps ** 2 * u3 ** 2 - 1)) + m3 * c23 ** 3 * u2 ** 2 * (u2 ** 2 - u3 ** 2)) / u2 ** 2
    wt = -u3 ** 2 * (1 - eps ** 3 * x ** 3) / B1
    F3 = (m2 * c12 ** 3 * u3 ** 2 * wt * y ** 2 * (u2 ** 2 - x ** 2) + m3 * c13 ** 3 * u3 ** 2 * wt * x ** 2 * (u3 ** 2 - y ** 2)
          + m3 * c23 ** 3 * wt * (u2 ** 4 * y ** 2 - u3 ** 4 * x ** 2) + u3 ** 2 * x ** 2 * y ** 2) / (u3 ** 2 * wt * x ** 2 * y ** 2)
    m5t = F3 - mu * eps * c12 ** 3 + mu * eps ** 3 * c12 ** 3 * u2 ** 4 / x ** 2
    L0t = 1 / wt - m5t - m2 * c12 ** 3 * (1 - u2 ** 2 / x ** 2) - m3 * c13 ** 3 * (1 - u3 ** 2 / y ** 2)
    numt = mu + eps ** 2 * (m2 * u2 ** 2 * x + m3 * u3 ** 2 * y)
    kapeff = numt / (eps ** 2 * L0t)
    MTt = m5t * numt / L0t
    return dict(wt=wt, m5t=m5t, L0t=L0t, numt=numt, kapeff=kapeff, MTt=MTt, m5=eps ** 3 * m5t, MT=eps * MTt)

def main():
    pts, out = sys.argv[1], sys.argv[2]
    nstart = int(sys.argv[3]) if len(sys.argv) > 3 else 20000
    seed = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    rng = np.random.default_rng(seed)
    rows = []
    with open(pts) as f:
        for line in f:
            if not line.strip() or line.startswith("#"):
                continue
            tag, m1, m2, m3, t, d2, d3 = line.split()[:7]
            rows.append((tag, float(m1), float(m2), float(m3), float(t), float(d2), float(d3)))
    with open(out, "w") as fo, open(out + ".summary", "w") as fs:
        fo.write("tag\troot\tk\txt\tyt\tc12t\tc13t\tc23t\tabs_m5\tim_m5_rel\tabs_MT\tkapeff_re\tkapeff_im\tT3rel\ttest4\tcond\n")
        for (tag, m1, m2, m3, t, d2, d3) in rows:
            eps, mu = m1, 1.0
            zz2, zz3 = zzT(t, 1.0, d2), zzT(t, 1.0, d3)
            near, rts = near_roots(m1, m2, m3, zz2, zz3, eps, mu)
            kT = kapT(t)
            for ri, ((u2, u3), dev) in enumerate(near):
                P = dict(u2=u2, u3=u3, eps=eps, mu=mu, m2=m2, m3=m3)
                cls, hist = classes_over(P, rng, nstart=nstart)
                nreal_cand = 0
                minT3 = math.inf; min_im = math.inf
                for k, z in enumerate(cls):
                    dv = derived(z, P)
                    _, J = FJ(z[None, :], P)
                    try:
                        sv = np.linalg.svd(J[0], compute_uv=False)
                        cond = sv[-1] / sv[0]
                    except Exception:
                        cond = float("nan")
                    m5 = dv["m5"]; MT = dv["MT"]; ke = dv["kapeff"]
                    imrel = abs(m5.imag) / max(abs(m5), 1e-300)
                    T3rel = abs(ke - kT) / kT
                    test4 = abs(ke) < 9
                    minT3 = min(minT3, T3rel); min_im = min(min_im, imrel)
                    if imrel < 1e-6:
                        nreal_cand += 1
                    fo.write("%s\tN%d\t%d\t%.6g%+.6gj\t%.6g%+.6gj\t%.6g%+.6gj\t%.6g%+.6gj\t%.6g%+.6gj\t%.4e\t%.4e\t%.4e\t%.6g\t%.6g\t%.4e\t%d\t%.3e\n" % (
                        tag, ri + 1, k, z[0].real, z[0].imag, z[1].real, z[1].imag, z[2].real, z[2].imag, z[3].real, z[3].imag,
                        z[4].real, z[4].imag, abs(m5), imrel, abs(MT), ke.real, ke.imag, T3rel, int(test4), cond))
                fs.write("%s\tm1=%g m2=%g m3=%g t=%g d=(%g,%g)\tN%d\tu2t=%.6g%+.6gj dev=%.2e\tclasses=%d\thist=%s\tmin_im_rel=%.3e\tmin_T3rel=%.3e\treal_m5=%d\n" % (
                    tag, m1, m2, m3, t, d2, d3, ri + 1, u2.real, u2.imag, dev, len(cls), ",".join(map(str, hist)), min_im, minT3, nreal_cand))
                fs.flush(); fo.flush()

if __name__ == "__main__":
    main()
