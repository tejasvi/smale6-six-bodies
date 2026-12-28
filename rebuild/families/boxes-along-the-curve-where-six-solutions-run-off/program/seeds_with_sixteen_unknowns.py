"""start points for the six classes that run off, in a chart with sixteen unknowns: the crossing point is found by Newton's method, the eight unknowns of the step before are carried over and polished"""
import json
import os
import sys
from fractions import Fraction as Fr
import numpy as np
S80 = 1 << 80


def tree_eval(e, env):
    k = next(iter(e))
    a = e[k]
    if k == "cst":
        return complex(a[0], a[1]) / S80
    if k == "var":
        return env[a]
    if k == "pw":
        return tree_eval(a[0], env) ** a[1]
    if k == "neg":
        return -tree_eval(a[0], env)
    x, y = tree_eval(a[0], env), tree_eval(a[1], env)
    return x + y if k == "add" else (x - y if k == "sub" else x * y)


def z0_rows(z, mu, th):
    W0, s0, ah0, b0 = z
    m3 = 1 - th ** 3 * mu ** 12 - mu ** 12
    T0 = mu ** 18 * W0 ** 3
    c1 = 8 * m3 * W0 ** 2 - 8 + mu ** 18 * s0
    c2 = (192 * s0 - 24 * mu ** 18 * s0 ** 2 + mu ** 36 * s0 ** 3 - 1024j * W0 ** 3 - 512 * mu ** 18 * W0 ** 6
          - 512 * th ** 9 * mu ** 18 * W0 ** 6 * (1 - 1j * T0) ** 2)
    c3 = W0 ** 3 + 1j * ah0
    c4 = m3 * (T0 - 1j) * b0 + 1j * (1 + T0 ** 2)
    return np.array([c1, c2, c3, c4], dtype=complex)


def newton(fun, z, iters=40, h=1e-7):
    z = np.array(z, dtype=complex)
    for _ in range(iters):
        f = fun(z)
        n = len(z)
        J = np.zeros((len(f), n), dtype=complex)
        for k in range(n):
            dz = np.zeros(n, dtype=complex)
            hk = h * max(1.0, abs(z[k]))
            dz[k] = hk
            J[:, k] = (fun(z + dz) - fun(z - dz)) / (2 * hk)
        step = np.linalg.lstsq(J, -f, rcond=None)[0]
        z = z + step
        if np.max(np.abs(step)) < 1e-15 * max(1.0, float(np.max(np.abs(z)))):
            break
    return z, float(np.max(np.abs(fun(z))))


def main():
    fin, ktrees, p0s, p1s, ws, chart, fout = sys.argv[1:8]
    p0, p1, w = float(Fr(p0s)), float(Fr(p1s)), float(Fr(ws))
    mu, th = p0 * p1 ** 2, p0 ** 4 * p1 ** 4 if chart == 'PW' else p1 ** 4
    S = json.load(open(fin))
    Tj = json.load(open(ktrees))
    m3 = 1 - th ** 3 * mu ** 12 - mu ** 12
    W0 = m3 ** -0.5
    T0 = mu ** 18 * W0 ** 3
    zs = [W0, (16.0 / 3.0) * 1j * W0 ** 3, 1j * W0 ** 3, -1j * (1 + T0 ** 2) / (m3 * (T0 - 1j))]
    z0, r0 = newton(lambda z: z0_rows(z, mu, th), zs)
    W0, s0, ah0, b0 = z0
    LD = 8 * (1 - m3 * w ** 2) - mu ** 18 * s0
    print("z0 W0 %s s0 %s (Im s0 %.6g) ah0 %s b0 %s res %.2e | LD %s |LD| %.3e" % (W0, s0, s0.imag, ah0, b0, r0, LD, abs(LD)), flush=True)
    trees = Tj

    def rows(z):
        env = {0: p0, 1: p1, 2: w}   # chart kind trees: pins (p0, p1, w)
        for j, v in enumerate(z):
            env[3 + j] = v
        return np.array([tree_eval(e, env) for e in trees], dtype=complex)
    out = dict(S)
    seeds = [] if os.environ.get("KEEPXL", "0") != "1" else list(S["seeds"])
    worst = 0.0
    for sd in S["seeds"]:
        if sd["fam"] != "XL":
            if os.environ.get("KEEPXL", "0") != "1":
                seeds.append(sd)
            continue
        ah, b, Pv, Qv, V, r13, R23, r31 = [complex(a, c) for a, c in sd["z"]]
        z = [ah, b, Pv, Qv, V / LD, r13, R23, r31, W0, s0, ah0, b0, (ah - ah0) / LD, (b - b0) / LD, (w - W0) / LD, V]
        f0 = float(np.max(np.abs(rows(z))))
        zp, res = newton(rows, z, iters=12)
        worst = max(worst, res)
        print("cls %d root %s: res before %.2e after %.2e |nuX| %.3e |dah| %.3e" % (sd["cls"], sd["root"], f0, res, abs(zp[4]), abs(zp[12])), flush=True)
        seeds.append(dict(fam="XLW6PM", cls=sd["cls"], root=sd["root"], z=[[v.real, v.imag] for v in zp]))
    out["seeds"] = seeds
    out["xlw6pm"] = dict(z0=[[v.real, v.imag] for v in z0], z0_res=r0, im_s0=s0.imag, LD=[LD.real, LD.imag], worst_res=worst)
    json.dump(out, open(fout, "w"))
    print("wrote %s: %d XLW6PM seeds, worst res %.2e" % (fout, sum(1 for s in seeds if s["fam"] == "XLW6PM"), worst), flush=True)


if __name__ == "__main__":
    main()
