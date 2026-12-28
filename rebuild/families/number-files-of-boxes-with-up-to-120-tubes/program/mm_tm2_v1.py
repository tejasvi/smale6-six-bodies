"""the equations of the chart near the root, their derivatives, and Newton steps for them"""
import os, sys, json, time, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
os.environ.setdefault("OMP_NUM_THREADS", "1"); os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import numpy as np
import linear as LA
import gk_aa_v1 as GA
import gk_tm2_v1 as TM
import lp1_census_v2 as C2
import lp1_census_v6 as C6
from p2_leaf_v3 import D as AD

SC = GA.SC
NV = {"L": 7, "X": 7, "B": 8}
K = 3
D2 = int(os.environ.get("D2", "-1"))
D3 = int(os.environ.get("D3", "-1"))


def cst(z):
    z = complex(z)
    return ("cst", int(round(z.real * SC)), int(round(z.imag * SC)))


class CEx:
    __slots__ = ("e",)

    def __init__(self, e):
        self.e = e

    @staticmethod
    def _w(o):
        if isinstance(o, CEx):
            return o
        if isinstance(o, complex):
            assert o.real == int(o.real) and o.imag == int(o.imag), "only Gaussian-integer constants"
            return CEx(cst(o))
        assert isinstance(o, int), "only integer constants in rows"
        return CEx(cst(o))

    def __add__(self, o): return CEx(("add", self.e, CEx._w(o).e))
    def __radd__(self, o): return CEx(("add", CEx._w(o).e, self.e))
    def __sub__(self, o): return CEx(("sub", self.e, CEx._w(o).e))
    def __rsub__(self, o): return CEx(("sub", CEx._w(o).e, self.e))
    def __mul__(self, o): return CEx(("mul", self.e, CEx._w(o).e))
    def __rmul__(self, o): return CEx(("mul", CEx._w(o).e, self.e))
    def __neg__(self): return CEx(("neg", self.e))


def rows(w, p, m2, t, ch):
    if ch == "B":
        tau = p
        e = tau * tau * tau
    else:
        e = p
    e2 = e * e
    e3 = e2 * e
    m3 = 1 - e - m2
    t3 = t * t * t
    u2, u3 = w[0], w[1]
    u2s, u3s = u2 * u2, u3 * u3
    G1 = (t3 + 1j) + m2 * (t3 + D2 * 1j) * u2 + m3 * (t3 + D3 * 1j) * u3
    G2 = e3 * u2s * u3s + m2 * u3s + m3 * u2s
    x, y, c12, c13 = w[2], w[3], w[4], w[5]
    xs, ys = x * x, y * y
    A = u3s - u2s
    if ch == "X":
        e4 = e2 * e2
        e6 = e3 * e3
        C23 = w[6]
        r12 = c12 * c12 * (e2 * u2s - 1) * (xs - e4 * u2s) - u2s * xs
        r13 = c13 * c13 * (e2 * u3s - 1) * (ys - e4 * u3s) - u3s * ys
        r23 = C23 * C23 * A * (u2s * ys - u3s * xs) - u2s * u3s * xs * ys
        G = e6 * u2s * u3s + m2 * u3s * xs * x + m3 * u2s * ys * y
        P1 = u3s * (e3 * u2s + m2)
        q2 = e6 * u2s * u2s - xs
        q3 = e6 * u3s * u3s - ys
        q23 = u2s * u2s * ys - u3s * u3s * xs
        Kr = P1 * q2 * c12 * c12 * c12 * ys + m3 * u2s * c13 * c13 * c13 * xs * q3 + m3 * u2s * C23 * C23 * C23 * q23
        return [G1, G2, r12, r13, r23, G, Kr]
    r12 = c12 * c12 * (e2 * u2s - 1) * (xs - u2s) - u2s * xs
    r13 = c13 * c13 * (e2 * u3s - 1) * (ys - u3s) - u3s * ys
    G = u2s * u3s + m2 * xs * x * u3s + m3 * ys * y * u2s
    P1 = u3s * (e3 * u2s + m2)
    q2 = e2 * u2s * u2s - xs
    q3 = e2 * u3s * u3s - ys
    q23 = u2s * u2s * ys - u3s * u3s * xs
    Kc = c12 * c12 * c12 * P1 * q2 * ys + m3 * c13 * c13 * c13 * u2s * xs * q3
    if ch == "L":
        c23 = w[6]
        r23 = c23 * c23 * A * (u2s * ys - u3s * xs) - u2s * u3s * xs * ys
        Kr = Kc + e2 * m3 * c23 * c23 * c23 * u2s * q23
        return [G1, G2, r12, r13, r23, G, Kr]
    C, be = w[6], w[7]
    tau2 = tau * tau
    tau4 = tau2 * tau2
    Bd = u2s * ys - u3s * xs - tau4 * be
    r23 = C * C * A * be - u2s * u3s * xs * ys
    Kr = Kc + m3 * C * C * C * u2s * q23
    return [G1, G2, r12, r13, Bd, r23, G, Kr]


def build_F(ch):
    n = NV[ch]
    W = [CEx(("var", K + j)) for j in range(n)]
    return [r.e for r in rows(W, CEx(("var", 0)), CEx(("var", 1)), CEx(("var", 2)), ch)]


def ce_float(e, env):
    op = e[0]
    if op == "cst":
        return complex(e[1], e[2]) / SC
    if op == "var":
        return env[e[1]]
    a = ce_float(e[1], env)
    if op == "neg":
        return -a
    if op == "conj":
        return a.conjugate()
    b = ce_float(e[2], env)
    if op == "add":
        return a + b
    if op == "sub":
        return a - b
    if op == "mul":
        return a * b
    raise ValueError(op)


_FS = {}


def F_S(ch):
    if ch not in _FS:
        F = build_F(ch)
        n = NV[ch]
        N = K + n
        _FS[ch] = (F, [[GA.slope3(F[i], K + j, N) for j in range(n)] for i in range(n)])
    return _FS[ch]


def realify(Mc):
    n = Mc.shape[0]
    R = np.zeros((2 * n, 2 * n))
    R[:n, :n] = Mc.real
    R[:n, n:] = -Mc.imag
    R[n:, :n] = Mc.imag
    R[n:, n:] = Mc.real
    return R


def eval_ad(w, p, m2, t, ch):
    n = NV[ch]
    N = n + K
    W = [AD(complex(w[i]), [1.0 if j == i else 0.0 for j in range(N)]) for i in range(n)]
    P = AD(complex(p), [1.0 if j == n else 0.0 for j in range(N)])
    M = AD(complex(m2), [1.0 if j == n + 1 else 0.0 for j in range(N)])
    Tt = AD(complex(t), [1.0 if j == n + 2 else 0.0 for j in range(N)])
    return rows(W, P, M, Tt, ch)


def jac_at(w, p, m2, t, ch):
    n = NV[ch]
    F0 = eval_ad(w, p, m2, t, ch)
    Fv = np.array([complex(f.v) for f in F0])
    Jw = np.array([[complex(F0[i].g[j]) for j in range(n)] for i in range(n)])
    Jp = np.array([[complex(F0[i].g[n + s]) for s in range(K)] for i in range(n)])
    return Fv, Jw, Jp


def newton_at(w, p, m2, t, ch, it=40):
    w = np.array(w, dtype=complex)
    for _ in range(it):
        Fv, Jw, _ = jac_at(w, p, m2, t, ch)
        try:
            dw = LA.solve(Jw, -Fv)
        except np.linalg.LinAlgError:
            return w * np.nan
        w = w + dw
        if not np.all(np.isfinite(w)):
            return w
        if np.max(np.abs(dw)) < 1e-15 * max(1.0, np.max(np.abs(w))):
            break
    return w


def self_check(ch, rng):
    F, _ = F_S(ch)
    n = NV[ch]
    z = rng.normal(size=n + K) + 1j * rng.normal(size=n + K)
    env = {i: z[i] for i in range(n + K)}
    a = np.array([ce_float(f, env) for f in F])
    b = np.array(rows(list(z[K:]), z[0], z[1], z[2], ch))
    return float(np.max(np.abs(a - b) / (1 + np.abs(b))))


def make_record(w0, pc, hc, ch):
    n = NV[ch]
    F, _ = F_S(ch)
    _, Jw, Jp = jac_at(w0, pc[0], pc[1], pc[2], ch)
    Yc = LA.inv(Jw)
    V = LA.times(-Yc, Jp)
    Y1 = []
    for s in range(K):
        d = 1e-6
        dp = np.array([d if q == s else 0.0 for q in range(K)])
        pp = [pc[q] + dp[q] for q in range(K)]
        pm = [pc[q] - dp[q] for q in range(K)]
        wp = newton_at(w0 + LA.times(V, dp), pp[0], pp[1], pp[2], ch)
        wm = newton_at(w0 - LA.times(V, dp), pm[0], pm[1], pm[2], ch)
        _, Jpp, _ = jac_at(wp, pp[0], pp[1], pp[2], ch)
        _, Jmm, _ = jac_at(wm, pm[0], pm[1], pm[2], ch)
        Y1.append((LA.inv(Jpp) - LA.inv(Jmm)) / (2 * d))
    D = dict(k=K, n=n, F=F, pc=[int(round(pc[q] * SC)) for q in range(K)], h=[int(round(hc[q] * SC)) for q in range(K)],
             cR=[int(round(w0[j].real * SC)) for j in range(n)], cI=[int(round(w0[j].imag * SC)) for j in range(n)])
    Vr = [[0] * K for _ in range(2 * n)]
    for j in range(n):
        for s in range(K):
            Vr[j][s] = int(round(V[j, s].real * SC))
            Vr[n + j][s] = int(round(V[j, s].imag * SC))
    D["V"] = Vr
    Yr = realify(Yc)
    D["Y"] = [[int(round(Yr[a, b] * SC)) for b in range(2 * n)] for a in range(2 * n)]
    D["Y1"] = []
    for s in range(K):
        Y1r = realify(Y1[s])
        D["Y1"].append([[int(round(Y1r[a, b] * SC)) for b in range(2 * n)] for a in range(2 * n)])
    return D, float(np.linalg.cond(Jw)), V


def tune2(D, S, iters=30):
    n = D["n"]
    m = 2 * n
    D["rR"], D["rI"] = [1] * n, [1] * n
    YFm, Mm = TM.parts(D, S)
    r = [2 * YFm[a] + 1 for a in range(m)]
    for it in range(iters):
        D["rR"], D["rI"] = r[:n], r[n:]
        YFm, Mm = TM.parts(D, S)
        T = [YFm[a] * SC + sum(Mm[a][b] * r[b] for b in range(m)) for a in range(m)]
        if all(T[a] < r[a] * SC for a in range(m)):
            ok, worst = TM.kcheck(D, S)
            return ok, worst, r
        contr = max(sum(Mm[a][b] for b in range(m)) for a in range(m)) / SC
        if contr >= 1.0:
            return False, contr, r
        r = [max(r[a], (13 * T[a]) // (10 * SC) + 1) for a in range(m)]
    return False, None, r


def to_chart(zl, ch_from, u2, u3, e):
    x, y, c12, c13, c23 = [complex(v) for v in zl]
    if ch_from == "X":
        return np.array([u2, u3, x * e ** 2, y * e ** 2, c12, c13, c23 * e ** 2])
    return np.array([u2, u3, x, y, c12, c13, c23])


def tube(w0, ch, pc, hc):
    F, S = F_S(ch)
    w = newton_at(w0, pc[0], pc[1], pc[2], ch)
    if not np.all(np.isfinite(w)):
        return dict(chart=ch, ok=False, worst=None, why="newton"), None
    tt = time.time()
    D, cond, V = make_record(w, pc, hc, ch)
    ok, worst, r = tune2(D, S)
    return dict(chart=ch, ok=bool(ok), worst=worst, cond=cond, sec=round(time.time() - tt, 2), rmax=max(r) / SC,
                w0=[[float(v.real), float(v.imag)] for v in w]), D


def cconst(z):
    return CEx(cst(complex(z)))


def conj(a):
    return CEx(("conj", a.e))


def kill_parts(ch):
    n = NV[ch]
    z = [CEx(("var", K + j)) for j in range(n)]
    p = CEx(("var", 0)); m2 = CEx(("var", 1)); tt = CEx(("var", 2))
    eps = p if ch in ("L", "X") else p * p * p
    e2 = eps * eps
    m3 = 1 - eps - m2
    z0, z1, z2, z3, z4, z5 = z[:6]
    z0s, z1s, z2s, z3s = z0 * z0, z1 * z1, z2 * z2, z3 * z3
    z4c, z5c = z4 * z4 * z4, z5 * z5 * z5
    Pi = z0s * z1s * z2s * z3s
    if ch == "X":
        z6c = z[6] * z[6] * z[6]
        b = eps * e2 - z2s * z2
        e4 = e2 * e2
        e6 = e4 * e2
        M5n = -(m3 * z6c * z0s * (z0s - z1s)) - e4 * (eps * e2 * z4c * z1s * z0s * (e2 * z0s - 1) + m2 * z4c * z1s * (e2 * z0s - 1)
                                                     + m3 * z5c * z0s * (e2 * z1s - 1))
        M5d = z0s * z1s * b
        num = 1 + m2 * z0s * z2 + m3 * z1s * z3
        L0n = m2 * z4c * z1s * z3s * (e6 * z0s * z0s - z2s) + m3 * z5c * z0s * z2s * (e6 * z1s * z1s - z3s)
        L0d = Pi
        abfac = None
        kfac = None
    else:
        a = 1 - e2 * eps * z2s * z2
        C3 = z[6] * z[6] * z[6]
        w6 = None if ch == "L" else e2

        def sc(x):
            return x if w6 is None else w6 * x
        q23 = z0s * z0s * z3s - z1s * z1s * z2s
        L0n = -sc(eps * z4c * z1s * z3s * z0s * (e2 * z0s * z0s - z2s)) - m3 * C3 * z0s * q23
        M5n = (a * sc(m2 * z4c * z0s * z1s * z3s * (z0s - z2s) + eps * z4c * z1s * z3s * z0s * (e2 * z0s * z0s - z2s)
                      + m3 * z5c * z0s * z1s * z2s * (z1s - z3s))
               + m3 * C3 * z0s * (z0s * z3s * (z0s - z2s) - z1s * z2s * (z1s - z3s) - e2 * eps * z2s * z2 * q23)
               - sc(eps * (z4c * z1s * z0s * (e2 * z0s - 1) + m2 * z4c * z1s * z2s * z2 * (e2 * z0s - 1)
                           + m3 * z5c * z2s * z2 * z0s * (e2 * z1s - 1))) * z2s * z3s)
        M5d = Pi * a
        num = 1 + e2 * (m2 * z0s * z2 + m3 * z1s * z3)
        L0d = Pi
        abfac = e2 * e2 if ch == "L" else None
        kfac = e2 * e2 if ch == "L" else None
    t2 = tt * tt
    t3 = t2 * tt
    kq = t3 + (t2 + 1) * (t2 + 1) * (t2 + 1)
    return dict(M5n=M5n, M5d=M5d, num=num, L0n=L0n, L0d=L0d, abfac=abfac, kfac=kfac, kq=kq, t3=t3)


ITEM = {"L": ("kT2r", "kT3rre", "kT3rab", "kSr", "kKgt", "kKlt"), "X": ("kXT2", "kXT3re", "kXT3ab", "kXS", "kXKgt", "kXKlt"),
        "B": ("kB.kT2r", "kB.kT3rre", "kB.kT3rab", "kB.kSr", "kB.kKgt", "kB.kKlt")}


def kill_ces(ch):
    Kp = kill_parts(ch)
    M5n, M5d, num, L0n, L0d, abfac, kfac, kq, t3 = [Kp[x] for x in ("M5n", "M5d", "num", "L0n", "L0d", "abfac", "kfac", "kq", "t3")]
    it = ITEM[ch]
    out = {}
    for s in (1, -1):
        sg = "p" if s == 1 else "m"
        out["T2" + sg] = dict(item=it[0], ce=(cconst(complex(0, -s)) * M5n * conj(M5d)).e)
        out["T3re" + sg] = dict(item=it[1], ce=(cconst(complex(0, -s)) * num * conj(L0n) * L0d).e)
    lhs = L0n * conj(L0n)
    lhs = 81 * (abfac * lhs if abfac is not None else lhs)
    out["T3ab"] = dict(item=it[2], ce=(lhs - num * conj(num) * L0d * conj(L0d)).e)
    out["S"] = dict(item=it[3], ce=(-(M5n * conj(M5d) * num * conj(L0n) * L0d)).e)
    big = num * conj(num) * L0d * conj(L0d) * t3 * t3
    small = kq * kq * L0n * conj(L0n)
    if kfac is not None:
        small = kfac * small
    out["Kgt"] = dict(item=it[4], ce=(big - small).e)
    out["Klt"] = dict(item=it[5], ce=(small - big).e)
    return out


_KC = {}


def KC(ch):
    if ch not in _KC:
        _KC[ch] = kill_ces(ch)
    return _KC[ch]


def posT(D, e):
    k, n = D["k"], D["n"]
    N = k + n
    X = TM.Ctx(k, D["h"])
    P = X.P

    def par(t):
        lin = [SC if s == t else 0 for s in range(k)]
        return ((D["pc"][t], lin, {p: 0 for p in P}, 0), TM.tconst(0, k))

    def unk(j):
        return ((D["cR"][j], list(D["V"][j][:k]), {p: 0 for p in P}, D["rR"][j]),
                (D["cI"][j], list(D["V"][n + j][:k]), {p: 0 for p in P}, D["rI"][j]))

    def envX(t):
        if t < k:
            return par(t)
        if t < N:
            return unk(t - k)
        return (TM.tconst(0, k), TM.tconst(0, k))
    T = TM.ceval(e, envX, X, {})[0]
    dev = TM.linmag(T, X.h) + TM.quadmag(T, X.h) + T[3]
    return dev < T[0], (T[0] - dev) / max(abs(T[0]), 1)


def kill_numeric(ch, w, pc):
    Kp = kill_parts(ch)
    env = {0: complex(pc[0]), 1: complex(pc[1]), 2: complex(pc[2])}
    for j in range(len(w)):
        env[K + j] = complex(w[j])
    f = lambda x: ce_float(x.e, env)
    M5 = f(Kp["M5n"]) / f(Kp["M5d"])
    L0 = f(Kp["L0n"]) / f(Kp["L0d"])
    num = f(Kp["num"])
    big = abs(num) * abs(f(Kp["L0d"])) * abs(f(Kp["t3"]))
    small = abs(f(Kp["kq"])) * abs(f(Kp["L0n"])) * (abs(env[0]) ** 2 if ch == "L" else 1.0)
    return M5, num, L0, big, small


def pick_kill(D, ch, w, pc):
    M5, num, L0, big, small = kill_numeric(ch, w, pc)
    sg = lambda v: "p" if v > 0 else "m"
    cand = [(abs((num * np.conj(L0)).imag) / max(abs(num * L0), 1e-300), "T3re" + sg((num * np.conj(L0)).imag)),
            (abs(M5.imag) / max(abs(M5), 1e-300), "T2" + sg(M5.imag)),
            (-(M5 * num * np.conj(L0)).real / max(abs(M5 * num * L0), 1e-300), "S"),
            (abs(big - small) / max(big, small, 1e-300), "Kgt" if big > small else "Klt"),
            (0.0, "T3ab")]
    if os.environ.get("NOK", "0") == "1":
        cand = [c for c in cand if c[1] not in ("Kgt", "Klt")]
    cand.sort(key=lambda c: -c[0])
    tried = []
    for _, kid in cand:
        ok, mg = posT(D, KC(ch)[kid]["ce"])
        tried.append((kid, round(float(mg), 6)))
        if ok:
            return kid, float(mg), tried
    return None, None, tried


def census_at(eps, m2, t, which, rng, tries):
    m3 = 1 - eps - m2
    zz2, zz3 = C2.zzT(t, 1.0, D2), C2.zzT(t, 1.0, D3)
    near, rts = C2.near_roots(eps, m2, m3, zz2, zz3, eps, 1.0)
    (u2, u3), dev = near[which]
    P = dict(u2=u2, u3=u3, eps=eps, mu=1.0, m2=m2, m3=m3)
    cls, nL = C6.census_root(P, rng, tries)
    return u2, u3, cls, nL


def probe(A):
    pc = [float(eval(x)) for x in A[0:3]]
    hc = [float(eval(x)) for x in A[3:6]]
    out = A[6]
    seed = int(A[7]) if len(A) > 7 else 1
    rng = np.random.default_rng(seed)
    tries = int(os.environ.get("TRIES", "2"))
    roots = os.environ.get("ROOTS", "12")
    sc = {ch: self_check(ch, rng) for ch in "LX"}
    res = dict(pc=pc, hc=hc, d2=D2, d3=D3, self_check=sc, roots={})
    for which in (0, 1):
        if str(which + 1) not in roots:
            continue
        t0 = time.time()
        u2, u3, cls, nL = census_at(pc[0], pc[1], pc[2], which, rng, tries)
        tubes = []
        for (z, chf) in cls:
            w = to_chart(z, chf, u2, u3, pc[0])
            info, D = tube(w, chf, pc, hc)
            if info["ok"] and os.environ.get("KILLS", "1") == "1":
                wr = np.array([complex(a, b) for a, b in info["w0"]])
                kid, mg, tried = pick_kill(D, chf, wr, pc)
                info["kill"] = kid
                info["kill_margin"] = mg
            tubes.append(info)
        cnt = {}
        kills = {}
        for info in tubes:
            c = cnt.setdefault(info["chart"], [0, 0, 0])
            c[0] += 1
            c[1] += int(info["ok"])
            c[2] += int(info.get("kill") is not None)
            if info.get("kill"):
                kills[info["kill"]] = kills.get(info["kill"], 0) + 1
        res["roots"]["N%d" % (which + 1)] = dict(n=len(cls), nL=nL, counts=cnt, kills=kills, sec=round(time.time() - t0, 1),
                                                 min_kill_margin=min([i["kill_margin"] for i in tubes if i.get("kill_margin") is not None] + [9.0]),
                                                 worst_fail=sorted([float(i["worst"]) for i in tubes if not i["ok"] and i.get("worst") is not None])[-5:],
                                                 rmax=max([i.get("rmax", 0) for i in tubes] + [0]))
        print("N%d" % (which + 1), res["roots"]["N%d" % (which + 1)], flush=True)
    json.dump(res, open(out, "w"))


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "probe":
        probe(sys.argv[2:])
    else:
        raise SystemExit("unknown mode " + mode)
