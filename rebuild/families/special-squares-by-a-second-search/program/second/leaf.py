import math, cmath, random, time

def is_special(s, v, mp):
    om = mp.mpc(-0.5, mp.sqrt(3) / 2); o2 = mp.conj(om)
    if abs(s - om) < .55 and abs(v - o2) < .62: return 1
    if abs(s - 1) < .1 and abs(v - 1) < .2: return 2
    if abs(s - o2) < .1 and abs(v - om) < .3: return 3
    return 0

class Gen:
    def __init__(s, E, G, K=2, log=print):
        s.E, s.G, s.TK, s.mp, s.P, s.T, s.K, s.log = E, G, E.TK, E.mp, G.P, 1 << G.P, K, log
        mp = s.mp; s.om = mp.mpc(-0.5, mp.sqrt(3) / 2); s.o2 = mp.conj(s.om); s.S3 = G.SQRT3_HALF
        s.gT = {"om": s.pt(-(s.T // 2), s.S3), "one": s.pt(s.T, 0), "o2": s.pt(-(s.T // 2), -s.S3)}
    def pt(s, x, y): return (max(x, 0), max(-x, 0), max(y, 0), max(-y, 0))
    def fxc(s, z): return (int(s.mp.nint(s.mp.re(z) * s.T)), int(s.mp.nint(s.mp.im(z) * s.T)))
    def ofz(s, z): return s.TK.tk_ofPt(s.pt(*s.fxc(z)))
    def mul(s, a, b): return s.TK.tk_mul(s.P, s.K, s.D, a, b)
    def cb(s, f): return s.TK.tk_toCB(s.P, s.D, f)
    def up(s, f): return s.G.cb_up(s.cb(f))
    def lo2(s, f): return s.G.cb_lo2(s.cb(f))
    def nz(s, f): return s.G.cb_nz(s.cb(f))
    def r(s, x): return float(s.mp.mpf(x) / s.T)
    def base(s, uc, vc, hc):
        G = s.G; old = G.K; G.K = s.K
        try: s.u0p, s.v0p, s.dx, s.dy, s.D, s.bc, s.bm = G.build_base_uv(uc, vc, hc, False)
        finally: G.K = old
        s.uc, s.vc, s.hc = s.mp.mpf(uc), s.mp.mpf(vc), s.mp.mpf(hc)
    def known_models(s, ancs):
        out = []
        for a in ancs:
            f = s.E.shift_poly_lean(s.K, s.D, a[2], s.E.pt_sub(s.u0p, a[0]), s.E.pt_sub(s.v0p, a[1])); out.append((f[0], f[1], f[2] + a[3]))
        return out
    def bn(s, u, v): return s.E.base_mode_num(u, v, False, False)
    def Nval(s, b, z):
        mp = s.mp; w = mp.exp(2j * mp.pi / 3); v0 = mp.cbrt(-(b["mu2"] * b["A2"] * z ** 3 + b["mu3"] * b["A3"])); p = mp.mpf(1)
        for k in range(3): p *= s.E.main_homog_val(b["A2"], b["A3"], b["mu2"], b["mu3"], z, v0 * w ** k)
        return p
    def newton(s, b, z):
        G, mp = s.G, s.mp; w = G.W1C; u_ = mp.cbrt(-(b["mu2"] * b["A2"] * z ** 3 + b["mu3"] * b["A3"])); best = None
        for k in range(3):
            v = u_ * w ** k; q12, q13, q23 = 1 / mp.sqrt((1 - b["A2"]) * (b["A2"] * z ** 2 - v ** 2)), 1 / mp.sqrt((1 - b["A3"]) * (b["A3"] - v ** 2)), 1 / mp.sqrt((b["A2"] - b["A3"]) * (b["A3"] - b["A2"] * z ** 2))
            for e1 in (1, -1):
                for e2 in (1, -1):
                    ew, dew, a, c, d = G.eval_num(z, v, b["mu2"], b["mu3"], b["a2"], b["a3"], b["A2"], b["A3"], False, e1 * q12, e2 * q13, q23)
                    if best is None or abs(ew / dew) < best[0]: best = (abs(ew / dew), v, a, c, d)
        _, v, a, c, d = best; z0 = z
        for _ in range(8):
            u_ = mp.cbrt(-(b["mu2"] * b["A2"] * z ** 3 + b["mu3"] * b["A3"])); v = min([u_ * w ** k for k in range(3)], key=lambda q: abs(q - v))
            ew, dew, a, c, d = G.eval_num(z, v, b["mu2"], b["mu3"], b["a2"], b["a3"], b["A2"], b["A3"], False, a, c, d); st = ew / dew; z -= st
            if abs(st) < 1e-45: break
        if abs(st) > 1e-30 or abs(z - z0) > 1e-3: raise ValueError("newton: step %s, moved %s" % (mp.nstr(abs(st), 3), mp.nstr(abs(z - z0), 3)))
        return z
    def tk_at(s, f, x, y):
        t = s.mp.mpc(0)
        for d, row in enumerate(f[0]):
            for j, a in enumerate(row): t += s.mp.mpc(a[0] - a[1], a[2] - a[3]) / s.T * x ** (d - j) * y ** j
        return t
    def sample(s, x, y, As):
        mp = s.mp; b = s.bn(s.uc + x, s.vc + y); kn = [s.newton(b, s.tk_at(f, x, y)) for f in As]; r0 = b["a3"] / b["a2"]; R = mp.mpf("1.9"); w = mp.exp(2j * mp.pi / 13); H = []
        for k in range(13):
            z = R * w ** k; p = (z - r0) ** 12
            for a in kn: p *= z - a
            H.append(s.Nval(b, z) / p)
        c = [mp.fsum(H[k] * w ** (-k * j) for k in range(13)) / 13 / R ** j for j in range(13)]; ld = c[12]; Z = mp.polyroots([q / ld for q in c[::-1]], maxsteps=400, extraprec=300)
        return b, kn, 1 / ld, Z
    def grid(s, n): return [s.mp.cos((2 * i + 1) * s.mp.pi / (2 * n)) if 2 * i + 1 != n else s.mp.mpf(0) for i in range(n)]
    def fit(s, vals, deg):
        mp = s.mp; n = len(vals); X = s.grid(n); mono = [(d - j, j) for d in range(deg + 1) for j in range(d + 1)]; key = (n, deg)
        if not hasattr(s, "_pin"): s._pin = {}
        if key not in s._pin: A = mp.matrix([[X[i] ** a * X[j] ** b for a, b in mono] for i in range(n) for j in range(n)]); s._pin[key] = (A.T * A) ** -1 * A.T
        q = s._pin[key] * mp.matrix([vals[i][j] for i in range(n) for j in range(n)]); rows, k = [], 0
        for d in range(deg + 1):
            row = []
            for j in range(d + 1): row.append(s.pt(*s.fxc(q[k] / s.hc ** d))); k += 1
            rows.append(row)
        return (rows, [], 0)
    def smN(s, R, c):
        t = 0
        for i in range(len(c) - 1, -1, -1): t = s.T * (c[i] * R ** (len(c) - 1 - i) + t)
        return t
    def fac(s, g, R, b):
        c = [s.up(s.TK.tk_sub(x, ([], [], 0))) for x in b]; t = s.smN(R, c); q = R ** len(b); be = s.T - (t + q - 1) // q
        return dict(g=g, R=R, b=b, c=c, be=be) if be > 0 else None
    def horT(s, y, bs, a):
        for b in bs: a = s.TK.tk_add(s.mul(a, y), b)
        return a
    def one(s): return s.TK.tk_cst(s.P, False, 1)
    def isZ(s, f): return f[2] == 0 and not f[1] and all(a == (0, 0, 0, 0) for A in f[0] for a in A)
    def NX(s, zT):
        TK = s.TK; old = TK.tk_mul
        def mz(P, K, D, f, g): return ([], [], 0) if s.isZ(f) or s.isZ(g) else old(P, K, D, f, g)
        TK.tk_mul = mz
        try: return s.E.eval_NX_TK_py(s.K, s.D, s.bm, zT)
        finally: TK.tk_mul = old
    def nod(s, z, As, lam, facs, iv=None):
        TK = s.TK; zT = s.ofz(z); pr = s.one()
        for a in As: pr = s.mul(pr, TK.tk_sub(zT, a))
        if iv is None: c = TK.cen(pr); iv = s.ofz(1 / (s.mp.mpc(c[0] - c[1], c[2] - c[3]) / s.T))
        A = s.mul(s.mul(lam, s.NX(zT)), iv); B = s.mul(pr, iv); W = s.one()
        for f in facs: W = s.mul(W, s.horT(TK.tk_sub(zT, f["g"]), f["b"], s.one()))
        l2 = s.lo2(B)
        if l2 <= 0: return None
        lo = math.isqrt(l2); er = s.up(TK.tk_sub(A, s.mul(B, W))); dl = (er * s.T + lo - 1) // lo
        return dict(z=zT, iv=iv, dl=dl, lo=lo, W=s.r(s.up(W)), zc=complex(z))
    def total(s, facs, nods):
        fl = [(f["g"], f["R"]) for f in facs for _ in f["b"]]; T, P = s.T, s.P; lss = []; acc = 0
        for i, n in enumerate(nods):
            ws = [m["z"] for j, m in enumerate(nods) if j != i]; ls = []; a = T
            for (g, R), w in zip(fl, ws):
                l = math.isqrt(s.lo2(s.TK.tk_sub(n["z"], w))); ls.append(l); a = ((a * (R + s.up(s.TK.tk_sub(g, w)))) << P) // (R * l) + 1
            lss.append(ls); acc += ((n["dl"] * a) >> P) + 1
        be = 1
        for f in facs: be *= f["be"]
        return acc * T ** len(facs) < T * be, float(s.mp.mpf(acc) / T), float(s.mp.mpf(be) / s.mp.mpf(T) ** len(facs)), lss

class TreesZ:
    def __init__(s, g):
        s.g = g; G = g.G; s.w1, s.w2 = G.tk_omg(), G.tk_omg2(); s.cnt = [0, 0, 0]; s.kind = dict(fr=0, nr=0, hk=0, dm=0); s.bad = None; b = g.bm; mul = g.mul; s.a22 = mul(b["A2"], b["A2"]); s.a33 = mul(b["A3"], b["A3"])
    def c0(s, f): return ([[f[0][0][0]]], [], 0)
    def rs(s, t, u0):
        G, g = s.g.G, s.g; c = s.c0(G.make_rsqrt_cand(0, s.c0(t), u0)); return c, G.cert_rsqrt(g.K, g.D, t, c)
    def dom(s, sB, vJ):
        g, G, T, bm, mul, sub = s.g, s.g.G, s.g.T, s.g.bm, s.g.mul, s.g.TK.tk_sub; s2 = mul(sB, sB); v2 = mul(vJ, vJ); v3 = mul(vJ, v2)
        q1 = sub(mul(s.a22, s2), v2); q2 = sub(s.a33, v2); c12 = mul(mul(bm["a3"], sB), mul(v3, q1)); c13 = mul(bm["a2"], mul(v3, q2)); c23 = mul(sB, sub(mul(s.a33, q1), mul(mul(s.a22, s2), q2)))
        C = (c12, c13, c23); Ts = (G.eval_T12(g.K, g.D, bm, sB, vJ), G.eval_T13(g.K, g.D, bm, vJ), G.eval_T23(g.K, g.D, bm, sB)); up = [g.up(c) for c in C]; tu = [g.up(t) for t in Ts]; tl = [math.isqrt(g.lo2(t)) for t in Ts]
        for i in range(3):
            j, k = [m for m in range(3) if m != i]
            if tl[j] <= 0 or tl[k] <= 0: continue
            l = math.isqrt(g.lo2(C[i])); x = math.isqrt(tu[i] ** 3 // T) + 1; y1 = math.isqrt(T ** 5 // tl[j] ** 3) + 1; y2 = math.isqrt(T ** 5 // tl[k] ** 3) + 1
            if x * (up[j] * y1 + up[k] * y2) < l * T * T and tu[i] ** 3 <= x * x * T and T ** 5 <= y1 * y1 * tl[j] ** 3 and T ** 5 <= y2 * y2 * tl[k] ** 3: return (i, l, x, y1, y2, tl[j], tl[k])
        return None
    def cbrt3(s, rho, c):
        g, T = s.g, s.g.T; c = g.TK.noE(c); r = g.up(g.TK.tk_sub(rho, g.mul(g.mul(c, c), c))); l = math.isqrt(g.lo2(c))
        if l <= 0 or 10 * r * T * T > 3 * l ** 3: return None
        d = (r * T * T) // (3 * l * l) + 1
        for _ in range(80):
            if 5 * d > 2 * l: return None
            q = 3 * l * l - 3 * l * d - d * d
            if q > 0 and r * T * T < d * q: return (c[0], c[1], d), l, d
            if q <= 0: return None
            d = (r * T * T) // q + 2 + d // 200
        return None
    def nr(s, sB, vJ, vn, z):
        g, G, mp = s.g, s.g.G, s.g.mp; b = g.b0; t12 = (1 - b["A2"]) * (b["A2"] * z ** 2 - vn ** 2); t13 = (1 - b["A3"]) * (b["A3"] - vn ** 2); t23 = (b["A2"] - b["A3"]) * (b["A3"] - b["A2"] * z ** 2)
        if min(abs(t12), abs(t13), abs(t23)) < 1e-9: return None
        c23, u23 = s.rs(G.eval_T23(g.K, g.D, g.bm, sB), 1 / mp.sqrt(t23)); c12, a = s.rs(G.eval_T12(g.K, g.D, g.bm, sB, vJ), 1 / mp.sqrt(t12)); c13, c = s.rs(G.eval_T13(g.K, g.D, g.bm, vJ), 1 / mp.sqrt(t13))
        if a is None or c is None or u23 is None: return None
        for b1 in (False, True):
            for b2 in (False, True):
                if not g.nz(G.eval_EwClean(g.K, g.D, g.bm, sB, vJ, a, g.TK.tk_neg(c) if b1 else c, g.TK.tk_neg(u23) if b2 else u23)): return None
        return c23, c12, c13
    def hk(s, sB, vJ, vn, z):
        g, G, mp, T, bm, mul = s.g, s.g.G, s.g.mp, s.g.T, s.g.bm, s.g.mul; b = g.b0; t12 = (1 - b["A2"]) * (b["A2"] * z ** 2 - vn ** 2); t13 = (1 - b["A3"]) * (b["A3"] - vn ** 2)
        if min(abs(t12), abs(t13)) < 1e-9: return None
        s2 = mul(sB, sB); iS = s.c0(G.make_inv_cand(0, (0, 0, []), s.c0(s2))); i2 = G.cert_inv(g.K, g.D, s2, iS)
        if i2 is None: return None
        c12, u12 = s.rs(G.eval_T12(g.K, g.D, bm, sB, vJ), 1 / mp.sqrt(t12)); c13, u13 = s.rs(G.eval_T13(g.K, g.D, bm, vJ), 1 / mp.sqrt(t13))
        if u12 is None or u13 is None: return None
        cub = lambda a: mul(mul(a, a), a); one = g.one(); v2 = mul(vJ, vJ); add, sub = g.TK.tk_add, g.TK.tk_sub
        c = g.up(add(add(bm["w1"], mul(mul(bm["w2"], v2), i2)), mul(bm["w3"], v2)))
        z1 = g.up(mul(mul(bm["w2"], sub(one, bm["A2"])), mul(mul(cub(bm["a2"]), cub(sB)), cub(u12)))); z2 = g.up(mul(mul(bm["w3"], sub(one, bm["A3"])), mul(cub(bm["a3"]), cub(u13)))); zz = z1 + z2
        if not g.nz(sub(cub(sB), one)): return None
        ok = c ** 3 * zz ** 2 * 1000000 < 35937 * T ** 5 and c ** 3 * (2 * zz * T + 9 * zz ** 2) * 10000 <= 29403 * T ** 5 and c ** 3 * (T + 18 * zz) * 100 <= 8803 * T ** 4 and 9 * c ** 3 <= 1156 * T ** 3
        return (iS, c12, c13) if ok else None
    def sq(s, x, y, h, free):
        g, G, mp = s.g, s.g.G, s.g.mp; z = mp.mpc(x, y) / g.T; b = g.b0; v0 = mp.cbrt(-(b["mu2"] * b["A2"] * z ** 3 + b["mu3"] * b["A3"]))
        if free is not None: c = mp.mpc(free[0], free[1]) / g.T; v0 = min([v0 * G.W1C ** k for k in range(3)], key=lambda q: abs(q - c))
        sB = ([[g.pt(x, y)]], [], (3 * h + 1) // 2); q = s.cbrt3(G.eval_rhoS(g.K, g.D, g.bm, sB), g.ofz(v0))
        if q is None: return None
        vB, l, d = q; br = []
        for k, w in ((0, None), (1, s.w1), (2, s.w2)):
            vJ = vB if w is None else g.mul(w, vB); vn = v0 * G.W1C ** k
            if k == 0 and free is not None and g.up(g.TK.tk_sub(vJ, g.TK.tk_ofPt(g.pt(free[0], free[1])))) <= free[2]: br.append(("fr",)); continue
            a = s.dom(sB, vJ)
            if a is not None: br.append(("dm", a)); continue
            a = s.hk(sB, vJ, vn, z)
            if a is not None: br.append(("hk",) + a); continue
            a = s.nr(sB, vJ, vn, z)
            if a is None: return None
            br.append(("nr",) + a)
        for q in br: s.kind[q[0]] += 1
        return ("sq", g.ofz(v0), l, d, br)
    def tree(s, gx, gy, R, free, x, y, h, depth, dmax):
        if (R + 2 * h) ** 2 <= (x - gx) ** 2 + (y - gy) ** 2: s.cnt[1] += 1; return ("out",)
        q = s.sq(x, y, h, free)
        if q is not None: s.cnt[0] += 1; return q
        if depth >= dmax: s.cnt[2] += 1; s.bad = (x / s.g.T, y / s.g.T, h / s.g.T); return None
        k = (h + 1) // 2; r = []
        for dx, dy in ((-k, -k), (-k, k), (k, -k), (k, k)):
            t = s.tree(gx, gy, R, free, x + dx, y + dy, k, depth + 1, dmax)
            if t is None: return None
            r.append(t)
        return ("split",) + tuple(r)
    def disc(s, gx, gy, R, free=None, dmax=7): s.cnt = [0, 0, 0]; s.kind = dict(fr=0, nr=0, hk=0, dm=0); return s.tree(gx, gy, R, free, gx, gy, R, 0, dmax)

def fmt_tree(E, t):
    f = E.fmt_tk_c
    if t[0] == "out": return "QZ.out"
    if t[0] == "split": return "(QZ.split " + " ".join(fmt_tree(E, x) for x in t[1:]) + ")"
    def br(b):
        if b[0] == "fr": return "Br.fr"
        if b[0] == "dm": return "(Br.dm (DomC.mk " + " ".join(str(x) for x in b[1]) + "))"
        return "(Br.%s %s %s %s)" % (b[0], f(b[1]), f(b[2]), f(b[3]))
    return "(QZ.sq (SqZ.mk %s %d %d %s))" % (f(t[1]), t[2], t[3], " ".join(br(b) for b in t[4]))
