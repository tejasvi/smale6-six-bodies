RMIN = 60
#
# WHY: the old polish_pair_at runs Newton in S alone (V = nearest cube root of S^3 - k): basin |V|^3 / (3 |S|^2) for the pairs with |S| >> |V|; and one pair lies only 1 percent from the 12-fold point s = a3/a2 (PP).
# Over the Chebyshev grid the old continuation jumps to other roots, the fitted centre is nonsense, cert_cbrt refuses it ("p_vC") at every box size.
# NOW: 2 x 2 Newton in (S, V); from one grid point to the next in small sub-steps in double precision, with the start value scaled by the natural sizes (S by al or by al / a2, V likewise), then polished in mp.
import cmath, math
def dbase(tau, v, sg):
    t = tau ** 3; u = t ** 3 if sg else -t ** 3; a2 = complex(u, v); R = u * u + v * v
    N1, N2, Q = R * R - u, R * (1 - u * R), 1 - 2 * u * R + R ** 3; c = (v * v * Q * Q) ** (1 / 3)
    m2, m3 = N2 / N1, c / N1; a3 = -m3 * a2 / (a2 + m2)
    return dict(a2=a2, A2=a2 * a2, a3h=a3, A3h=(-1 if sg else 1) * a3 * a3, mu2=m2, mu3h=m3, t2=t * t)
def newton2(b, S, V, u12, u13, u23, sg, sgn, sqrt, tol, nmax):
    A2, A3h, a2, a3h, t2 = b["A2"], b["A3h"], b["a2"], b["a3h"], b["t2"]; g = -1 if sg else 1; c1, k = -b["mu2"] * A2, b["mu3h"] * A3h
    def near(t, u):
        z = 1 / sqrt(t); return z if abs(z - u) <= abs(z + u) else -z
    last = False; r = None
    for it in range(nmax):
        u12 = near((1 - A2) * (A2 * S ** 2 - V ** 2), u12); u13 = near(g * (1 - t2 * A3h) * (A3h - V ** 2), u13); u23 = near(g * (A2 - t2 * A3h) * (A3h - A2 * S ** 2), u23)
        if last: break
        z = sgn * u12; w = t2 * z ** 3; q13, q23 = u13 ** 3, u23 ** 3
        wS, wV = -3 * t2 * z ** 5 * (1 - A2) * A2 * S, 3 * t2 * z ** 5 * (1 - A2) * V
        d13V = 3 * u13 ** 5 * g * (1 - t2 * A3h) * V; d23S = 3 * u23 ** 5 * g * (A2 - t2 * A3h) * A2 * S
        f1 = V ** 3 * w - t2 * a3h ** 3 * q23; f1S = V ** 3 * wS - t2 * a3h ** 3 * d23S; f1V = 3 * V ** 2 * w + V ** 3 * wV
        f2 = A2 ** 2 * S ** 2 - V ** 2; f2S, f2V = 2 * A2 ** 2 * S, -2 * V
        f3 = V ** 3 * q13 - S ** 3 * a2 ** 3 * q23; f3S = -a2 ** 3 * (3 * S ** 2 * q23 + S ** 3 * d23S); f3V = 3 * V ** 2 * q13 + V ** 3 * d13V
        f4 = t2 * a3h ** 4 - V ** 2; f4V = -2 * V
        ew = a3h * S * f1 * f2 - a2 * f3 * f4
        eS = a3h * (f1 * f2 + S * f1S * f2 + S * f1 * f2S) - a2 * f3S * f4; eV = a3h * S * (f1V * f2 + f1 * f2V) - a2 * (f3V * f4 + f3 * f4V)
        h = V ** 3 - c1 * S ** 3 + k; hS, hV = -3 * c1 * S ** 2, 3 * V ** 2
        D = eS * hV - eV * hS; dS, dV = (-ew * hV + eV * h) / D, (-eS * h + ew * hS) / D
        r = max(abs(dS) / abs(S), abs(dV) / abs(V)); f = 1 if r < 0.02 else 0.02 / r
        S, V = S + f * dS, V + f * dV; last = r < tol
    return S, V, u12, u13, u23, r
def scaled(b0, b1, S, V):
    a0, a1 = abs(b0["a3h"]), abs(b1["a3h"]); c0, c1 = a0 / abs(b0["a2"]), a1 / abs(b1["a2"]); d0, d1 = b0["a3h"] / b0["a2"], b1["a3h"] / b1["a2"]
    big = lambda z: abs(math.log(abs(z) / c0)) < abs(math.log(abs(z) / a0))
    return S * (d1 / d0 if big(S) else b1["a3h"] / b0["a3h"]), V * (d1 / d0 if big(V) else b1["a3h"] / b0["a3h"])
def cont(p0, p1, x, sg, sgn):
    """from (tau, v) = p0 to p1 in double precision, x = (S, V, u12, u13, u23)"""
    x = [complex(z) for z in x]; n = max(1, int(math.ceil(max(abs(p1[1] - p0[1]) / abs(p0[1]) * 1200, abs(p1[0] - p0[0]) * 200)))); b0 = dbase(*p0, sg)
    for i in range(1, n + 1):
        q = (p0[0] + (p1[0] - p0[0]) * i / n, p0[1] + (p1[1] - p0[1]) * i / n); b1 = dbase(*q, sg)
        S, V = scaled(b0, b1, x[0], x[1]); *x, r = newton2(b1, S, V, x[2], x[3], x[4], sg, sgn, cmath.sqrt, 1e-13, 40); b0 = b1
    return x
def newton3(b, S, V, w, u13, u23, sg, flip, tau4, sqrt, tol, nmax):
    """cluster branch: unknowns S, V, w (w = tau^2 u12): V^3 = c1 S^3 - k, t12 w^2 = tau^4, ew = 0"""
    A2, A3h, a2, a3h, t2 = b["A2"], b["A3h"], b["a2"], b["a3h"], b["t2"]; g = -1 if sg else 1; c1, k = -b["mu2"] * A2, b["mu3h"] * A3h; e = -1 if flip else 1
    def near(t, u):
        z = 1 / sqrt(t); return z if abs(z - u) <= abs(z + u) else -z
    last = False; r = None
    for it in range(nmax):
        u13 = near(g * (1 - t2 * A3h) * (A3h - V ** 2), u13); u23 = near(g * (A2 - t2 * A3h) * (A3h - A2 * S ** 2), u23)
        if last: break
        z = e * u13; q13, q23 = z ** 3, u23 ** 3
        d13V = 3 * z ** 5 * g * (1 - t2 * A3h) * V; d23S = 3 * u23 ** 5 * g * (A2 - t2 * A3h) * A2 * S
        f1 = V ** 3 * w ** 3 - t2 * a3h ** 3 * q23; f1S = -t2 * a3h ** 3 * d23S; f1V = 3 * V ** 2 * w ** 3; f1w = 3 * V ** 3 * w ** 2
        f2 = A2 ** 2 * S ** 2 - V ** 2; f2S, f2V = 2 * A2 ** 2 * S, -2 * V
        f3 = V ** 3 * q13 - S ** 3 * a2 ** 3 * q23; f3S = -a2 ** 3 * (3 * S ** 2 * q23 + S ** 3 * d23S); f3V = 3 * V ** 2 * q13 + V ** 3 * d13V
        f4 = t2 * a3h ** 4 - V ** 2; f4V = -2 * V
        ew = a3h * S * f1 * f2 - a2 * f3 * f4
        eS = a3h * (f1 * f2 + S * f1S * f2 + S * f1 * f2S) - a2 * f3S * f4; eV = a3h * S * (f1V * f2 + f1 * f2V) - a2 * (f3V * f4 + f3 * f4V); eW = a3h * S * f1w * f2
        t12 = (1 - A2) * (A2 * S ** 2 - V ** 2); g1 = t12 * w ** 2 - tau4; gS, gV, gW = (1 - A2) * 2 * A2 * S * w ** 2, -(1 - A2) * 2 * V * w ** 2, 2 * w * t12
        h = V ** 3 - c1 * S ** 3 + k; hS, hV = -3 * c1 * S ** 2, 3 * V ** 2
        # dS = (-h - hV dV) / hS is eliminated
        a11, a12, y1 = gV - gS * hV / hS, gW, -g1 + gS * h / hS
        a21, a22, y2 = eV - eS * hV / hS, eW, -ew + eS * h / hS
        D = a11 * a22 - a12 * a21; dV = (y1 * a22 - a12 * y2) / D; dw = (a11 * y2 - a21 * y1) / D; dS = (-h - hV * dV) / hS
        r = max(abs(dS) / abs(S), abs(dV) / abs(V), abs(dw) / abs(w)); f = 1 if r < 0.02 else 0.02 / r
        S, V, w = S + f * dS, V + f * dV, w + f * dw; last = r < tol
    return S, V, w, u13, u23, r
def cont3(p0, p1, x, sg, flip):
    x = [complex(z) for z in x]; n = max(1, int(math.ceil(max(abs(p1[1] - p0[1]) / abs(p0[1]) * 2000, abs(p1[0] - p0[0]) * 400)))); b0 = dbase(*p0, sg)
    for i in range(1, n + 1):
        q = (p0[0] + (p1[0] - p0[0]) * i / n, p0[1] + (p1[1] - p0[1]) * i / n); b1 = dbase(*q, sg)
        d0, d1 = b0["a3h"] / b0["a2"], b1["a3h"] / b1["a2"]; rw = ((abs(b1["a2"]) / abs(b0["a2"])) ** 2 * (abs(b0["a3h"]) / abs(b1["a3h"])) ** 5) ** (1 / 3)
        *x, r = newton3(b1, x[0] * d1 / d0, x[1] * b1["a3h"] / b0["a3h"], x[2] * rw, x[3], x[4], sg, flip, q[0] ** 4, cmath.sqrt, 1e-13, 40); b0 = b1
    return x
def install(E):
    mp = E.mp; dps = getattr(mp, 'mp', mp).dps; memo = {}; memc = {}
    tol = mp.mpf(10) ** -18; key = lambda S, V, s: (complex(S), complex(V), s)
    pt = lambda b: (float(b["tau"]), float(b["v"]))
    def fine(b, x, sg, sgn):
        S, V, a, c, d, r = newton2(b, *[mp.mpc(z) for z in x], sg, sgn, mp.sqrt, tol, 40); memo[key(S, V, sgn)] = pt(b); return S, V, a, c, d
    def polish_pair_at(b, sh, vh, u12h, u13h, u23h, sg3, sgn12):
        x = (sh, vh, u12h, u13h, u23h); p1 = pt(b); p0 = memo.get(key(sh, vh, sgn12)) or memo.get(key(sh, vh, -sgn12)) or (0.0, p1[1])
        return fine(b, cont(p0, p1, x, sg3, sgn12) if p0 != p1 else x, sg3, sgn12)
    def fit_pair_sh_tk(grid, sh_c, vh_c, u12_c, u13_c, u23_c, sg3, K_deg):
        n, xs, ys, Vxi, Vyi, B = grid; c = n // 2; out = {}
        for sgn in (1, -1):
            st = {(c, c): polish_pair_at(B[c][c], sh_c, vh_c, u12_c, u13_c, u23_c, sg3, sgn)}
            for j in list(range(c - 1, -1, -1)) + list(range(c + 1, n)):
                jp = j + 1 if j < c else j - 1; st[c, j] = polish_pair_at(B[c][j], *st[c, jp], sg3, sgn)
            for j in range(n):
                for i in list(range(c - 1, -1, -1)) + list(range(c + 1, n)):
                    ip = i + 1 if i < c else i - 1; st[i, j] = polish_pair_at(B[i][j], *st[ip, j], sg3, sgn)
            out[sgn] = st
        FP, FM, F = mp.matrix(n, n), mp.matrix(n, n), mp.matrix(n, n)
        for i in range(n):
            for j in range(n): FP[i, j] = out[1][i, j][0]; FM[i, j] = out[-1][i, j][0]; F[i, j] = (FP[i, j] + FM[i, j]) / 2
        return E.tk_from_grid(F, Vxi, Vyi, K_deg), E.tk_from_grid(FP, Vxi, Vyi, K_deg), E.tk_from_grid(FM, Vxi, Vyi, K_deg)
    def polish_cluster_branch_at(b, sh, w, vh, u13h, u23h, sg3, flip):
        p1 = pt(b); k0 = (complex(sh), complex(w), flip); p0 = memc.get(k0) or (0.0, p1[1]); x = (sh, vh, w, u13h, u23h)
        if p0 != p1: x = cont3(p0, p1, x, sg3, flip)
        S, V, z, c, d, r = newton3(b, *[mp.mpc(q) for q in x], sg3, flip, b["tau"] ** 4, mp.sqrt, tol, 40); memc[complex(S), complex(z), flip] = p1
        return S, z, V, c, d
    def clS(bb, sh0, sg3, v0):
        b0 = E.eval_base_st_num(mp.mpf(0), v0, sg3); z = lambda b, e: b["mu3h"] * b["A3h"] / (-b["mu2"] * b["A2"] - e * b["a2"] ** 3)
        e = min((1, -1), key=lambda q: abs(z(b0, q) - sh0 ** 3)); return sh0 * mp.exp(mp.log(z(bb, e) / z(b0, e)) / 3)
    E.polish_pair_at, E.fit_pair_sh_tk, E.polish_cluster_branch_at, E._clS = polish_pair_at, fit_pair_sh_tk, polish_cluster_branch_at, clS
    return E
def load(path, name='emit_c41_smallT_v1'):
    """the emitter from its unchanged file with ONE line of text changed (centre of a cluster: the right one of the two neighbouring rings), then install()"""
    import types, sys
    s = open(path).read(); a = "return min(cands, key=lambda s: abs(s - sh0))"; assert s.count(a) == 1
    if s.count("1 << (P - 28)") < 4: raise SystemExit("radius text not found")
    s = s.replace("1 << (P - 28)", "1 << (P - %d)" % RMIN)      # smallest root disc (free data of the certificate): 2^-28 breaks u13 near the 12-fold point
    m = types.ModuleType(name); m.__file__ = path; sys.modules[name] = m; exec(compile(s.replace(a, "return _clS(bb, sh0, sg3, v0_mp)"), path, 'exec'), m.__dict__)
    return install(m)
