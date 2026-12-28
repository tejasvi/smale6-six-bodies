import os, sys, json, hashlib
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "dsl"))
sys.path.insert(0, HERE)
os.environ.setdefault("OMP_NUM_THREADS", "1"); os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import numpy as np
import ptm_dsl_v1 as DSL
import mm_tm2_v1 as MT
import mm_mtrees_v1 as MTR
import lp1_ptm_prog_v1 as LP
from lp1_ptm_prog_v1 import N, ONE, SC
NV = {"L": 7, "X": 7, "B": 8, "M": 7, "W": 7, "U": 1}
XD = [{"ee": 1, "ex": 1, "eH": 1}, {"ee": 1, "ey": 1, "eH": 1}, {"ee": 1, "e23": 1, "eH": 1}]
PINS = {"Ka": ["tau", "lam", "t"], "Kh": ["tau", "h", "t"], "MC": ["mu", "s", "t"], "N": ["tau", "m2", "t"]}
def rows_W(z, eps, m2, m3, Tp, Tm):
    e = eps
    e2 = e * e; e3 = e2 * e; e4 = e2 * e2; e6 = e3 * e3
    U2, U3, xi, de, C12, C13, ga = z
    U2s, U3s = U2 * U2, U3 * U3
    rho = 1 + e3 * de
    rs = rho * rho
    xs = xi * xi
    G1 = Tp + m2 * Tm * U2 + m3 * Tm * U3
    G2 = e3 * U2s * U3s + m2 * U3s + m3 * U2s
    w1 = C12 * C12 * (e2 * U2s - 1) * (1 - e4 * U2s * xs) - U2s
    w2 = C13 * C13 * (e2 * U3s - 1) * (rs - e4 * U3s * xs) - U3s * rs
    w3 = ga * ga * (U3s - U2s) * (U2s * rs - U3s) - U2s * U3s * rs
    w4 = m3 * U2s * (3 * de + 3 * e3 * de * de + e6 * de * de * de) - U2s * U3s + e3 * U2s * U3s * xs * xi
    Pw = (U3s * (e3 * U2s + m2) * (e6 * U2s * U2s * xs - 1) * C12 * C12 * C12 * rs
          + m3 * U2s * C13 * C13 * C13 * (e6 * U3s * U3s * xs - rs))
    w5 = xi * Pw + m3 * U2s * ga * ga * ga * (rs * U2s * U2s - U3s * U3s)
    return [G1, G2, w1, w2, w3, w4, w5]
def kills_W(z, eps, m2, m3):
    e = eps
    e2 = e * e; e3 = e2 * e; e4 = e2 * e2; e6 = e3 * e3
    U2, U3, xi, de, C12, C13, ga = z
    U2s, U3s = U2 * U2, U3 * U3
    rho = 1 + e3 * de
    rs = rho * rho
    xs = xi * xi
    C12c, C13c = C12 * C12 * C12, C13 * C13 * C13
    M5n = (-(m3 * ga * ga * ga * U2s * (U2s - U3s))
           - e4 * xs * xi * (e3 * C12c * U3s * U2s * (e2 * U2s - 1) + m2 * C12c * U3s * (e2 * U2s - 1) + m3 * C13c * U2s * (e2 * U3s - 1)))
    M5d = U2s * U3s * (e3 * xs * xi - 1)
    Pw = U3s * (e3 * U2s + m2) * (e6 * U2s * U2s * xs - 1) * C12c * rs + m3 * U2s * C13c * (e6 * U3s * U3s * xs - rs)
    phi = 1 - e3 * xs * xi
    Wf = m3 * U2s * ga * ga * ga * (rho * U2s - U3s)
    D = rho * Wf
    NumWn = D - (m2 * phi + m3 * rs) * Pw + e3 * xs * U2s * (m2 * rho - m3) * Wf
    L0n = m2 * C12c * U3s * rs * (e6 * U2s * U2s * xs - 1) + m3 * C13c * U2s * (e6 * U3s * U3s * xs - rs)
    L0d = U2s * U3s * rs
    return [M5n, M5d, NumWn, L0n, L0d, NumWn * L0d, D * L0n, D]
def base_exprs(BASE, p0, p1, p2, half):
    t = p2
    if BASE == "Ka":
        tau, lam = p0, p1
        eps = tau * tau * tau
        e3 = eps * eps * eps
        m2 = half * (1 - eps - lam * e3)
        H = e3 * (1 + lam)
        F, omkF, kF = 1 + lam, lam, 1
    elif BASE == "Kh":
        tau, h = p0, p1
        eps = tau * tau * tau
        e3 = eps * eps * eps
        m2 = half * (1 - eps - h)
        H = h + e3
        F, omkF, kF = H, h, e3
    elif BASE == "MC":
        mu, s = p0, p1
        tau = mu * s
        eps = tau * tau * tau
        s3 = s * s * s
        s9 = s3 * s3 * s3
        mu3 = mu * mu * mu
        mu9 = mu3 * mu3 * mu3
        m2 = half * (1 - eps - s9)
        H = s9 * (1 + mu9)
        F, omkF, kF = 1 + mu9, 1, mu9
    elif BASE == "N":
        tau, m2 = p0, p1
        eps = tau * tau * tau
        e3 = eps * eps * eps
        h = 1 - eps - m2 - m2
        H = h + e3
        F, omkF, kF = H, h, e3
    else:
        raise ValueError(BASE)
    m3 = 1 - eps - m2
    return tau, eps, m2, m3, H, F, omkF, kF, t
def lxb_keys(b, ch, W, tau, eps, H):
    k10 = LP.key_outputs(b, ch, W, tau)
    odd = [W[4], W[5], W[6]]
    e2 = eps * eps
    if ch == "X":
        ext = [H * W[2], H * W[3], H * W[6]]
    elif ch == "L":
        ext = [H * e2 * W[2], H * e2 * W[3], H * e2 * W[6]]
    else:
        t4 = tau * tau * tau * tau
        ext = [H * e2 * W[2], H * e2 * W[3], H * t4 * W[6]]
    return k10 + odd + ext
def build(BASE, ch):
    n = NV[ch]
    b = DSL.B(ONE, n)
    W = [N(b, b.fv(j)) for j in range(n)]
    half = N(b, b.cst(ONE >> 1, 0))
    tau, eps, m2, m3, H, F, omkF, kF, t = base_exprs(BASE, N(b, b.pv(0)), N(b, b.pv(1)), N(b, b.pv(2)), half)
    tc = t * t * t
    if ch == "U":
        rows = MTR.urow(W, eps, m2, m3, tc + 1j, tc - 1j)
        prog, pos = b.emit([r.i for r in rows])
        return dict(kind="PTMKind%sU" % BASE, pins=PINS[BASE], m=1, SC=SC, ONE=ONE, FP=[list(x) for x in prog],
                    FO=[pos[r.i] for r in rows], KP=[], KO=[], YP=[["fv", 0]], YO=[0]), b, rows, []
    menu = {"T2": "imNe (mul (out 0) (conj (out 1)))", "T3re": "imNe (mul (mul (out 2) (conj (out 3))) (out 4))",
            "S": "reNegS (mul (mul (mul (mul (out 0) (conj (out 1))) (out 2)) (conj (out 3))) (out 4))", "T3ab": "lt (out 5) (out 6) 9 l"}
    xd = XD
    if ch == "M":
        rows = MTR.rows_M(W, eps, m2, m3, H, F, omkF, kF, tc + 1j, tc - 1j)
        K = MTR.kills_M(W, eps, m2, m3, H)
        kills = [K["tM5n"], K["tM5d"], K["tNum"], K["tL0n"], K["tL0d"], K["tK3a"], K["tK3b"]]
        e3 = eps * eps * eps
        Yh = W[2] + e3 * W[3]
        keys = [W[2], Yh, W[4] * W[5], W[4] * W[6], W[5] * W[6], W[2], W[3], W[4] * W[5], W[4] * W[6], W[5] * W[6],
                W[4], W[5], W[6], W[2], Yh, W[6]]
        common = 0
    elif ch == "W":
        rows = rows_W(W, eps, m2, m3, tc + 1j, tc - 1j)
        kills = kills_W(W, eps, m2, m3)
        menu = {"T2": "imNe (mul (out 0) (conj (out 1)))",
                "T3re": "imNe (mul (mul (mul (out 2) (conj (out 7))) (conj (out 3))) (out 4))",
                "S": "reNegS (mul (mul (mul (mul (mul (out 0) (conj (out 1))) (out 2)) (conj (out 7))) (conj (out 3))) (out 4))",
                "T3ab": "lt (out 5) (out 6) 9 l"}
        keys = [W[2], W[3], W[4] * W[5], W[4] * W[6], W[5] * W[6], W[2], W[3], W[4] * W[5], W[4] * W[6], W[5] * W[6],
                W[4], W[5], W[6]]
        common = 0
        xd = []
    else:
        p = eps if ch in ("L", "X") else tau
        rows = MT.rows(W, p, m2, t, ch)
        ko = LP.kill_outputs(b, ch, W, tau, m2, t)
        kills = [ko[0], ko[1], ko[2], ko[3], ko[4], ko[7], ko[8]]
        keys = lxb_keys(b, ch, W, tau, eps, H)
        common = 5
    prog, pos = b.emit([r.i for r in rows])
    kp, kpos = b.emit([k.i for k in kills])
    yp, ypos = b.emit([k.i for k in keys])
    J = dict(kind="PTMKind%s%s" % (BASE, ch), pins=PINS[BASE], m=n, SC=SC, ONE=ONE,
             FP=[list(x) for x in prog], FO=[pos[r.i] for r in rows], KP=[list(x) for x in kp], KO=[kpos[k.i] for k in kills],
             YP=[list(x) for x in yp], YO=[ypos[k.i] for k in keys],
             KO_names=(["M5n", "M5d", "NumWn", "L0n", "L0d", "K3a", "K3b", "D"] if ch == "W" else
                       ["M5n", "M5d", "num", "L0n", "L0d", "K3a", "K3b"]),
             kill_menu=menu, xd=xd, common_keys=common, nkeys=len(keys))
    return J, b, rows, kills
def num_ref(BASE, ch, z, pv):
    tau, eps, m2, m3, H, F, omkF, kF, t = base_exprs(BASE, pv[0], pv[1], pv[2], 0.5)
    if ch == "U":
        return MTR.urow(list(z), eps, m2, m3, t ** 3 + 1j, t ** 3 - 1j), None
    if ch == "M":
        R = MTR.rows_M(list(z), eps, m2, m3, H, F, omkF, kF, t ** 3 + 1j, t ** 3 - 1j)
        K = MTR.kills_M(list(z), eps, m2, m3, H)
        return R, [K["tM5n"], K["tM5d"], K["tNum"], K["tL0n"], K["tL0d"], K["tK3a"], K["tK3b"]]
    if ch == "W":
        U2, U3, xi, de, C12, C13, ga = list(z)
        e3 = eps ** 3
        rho = 1 + e3 * de
        zX = [U2, U3, 1 / xi, rho / xi, C12, C13, ga / xi]
        RX = MTR.rows_X(zX, eps, m2, m3, t ** 3 + 1j, t ** 3 - 1j)
        w4d = rows_W(list(z), eps, m2, m3, t ** 3 + 1j, t ** 3 - 1j)[5]
        idw4 = abs(e3 * w4d - (xi ** 3 * RX[5] - RX[1])) / (1 + abs(xi ** 3 * RX[5]) + abs(RX[1]))
        assert idw4 < 1e-12, ("w4 identity", idw4)
        R = [RX[0], RX[1], xi ** 2 * RX[2], xi ** 2 * RX[3], xi ** 4 * RX[4], w4d, xi ** 5 * RX[6]]
        KX = MTR.kills_X(zX, eps, m2, m3)
        KW = kills_W(list(z), eps, m2, m3)
        return R, [xi ** 3 * KX["M5n"], xi ** 3 * KX["M5d"], KW[2], xi ** 4 * KX["L0n"], xi ** 4 * KX["L0d"], KW[5], KW[6], KW[7]]
    p = eps if ch in ("L", "X") else tau
    R = MT.rows(list(z), p, m2, t, ch)
    Kp = MT.kill_parts(ch)
    env = {0: complex(p), 1: complex(m2), 2: complex(t)}
    for j in range(len(z)):
        env[MT.K + j] = complex(z[j])
    return R, [MT.ce_float(Kp[nm].e, env) for nm in ("M5n", "M5d", "num", "L0n", "L0d")]
KINDS_OF = {"Ka": ("L", "X", "B", "M", "W", "U"), "Kh": ("L", "X", "B", "M", "W", "U"), "MC": ("L", "X", "B", "M", "W", "U"),
            "N": ("L", "X", "B", "W", "U")}
def check(BASE, rng):
    worst = {}
    for ch in KINDS_OF[BASE]:
        J, b, rows, kills = build(BASE, ch)
        n = NV[ch]
        err = 0.0
        for _ in range(5):
            z = rng.normal(size=n) + 1j * rng.normal(size=n)
            if BASE == "Ka":
                pv = [0.1 + 0.25 * rng.random(), 3 * rng.random(), 0.2 + 0.7 * rng.random()]
            elif BASE == "Kh":
                pv = [0.1 + 0.25 * rng.random(), 0.05 * rng.random(), 0.2 + 0.7 * rng.random()]
            elif BASE == "N":
                pv = [0.1 + 0.25 * rng.random(), 0.4 + 0.1 * rng.random(), 0.2 + 0.7 * rng.random()]
            else:
                pv = [0.2 + 0.6 * rng.random(), 0.1 + 0.5 * rng.random(), 0.2 + 0.7 * rng.random()]
            got = b.evaluate([r.i for r in rows], list(z), pv, [])
            ref, kref = num_ref(BASE, ch, z, pv)
            err = max(err, max(abs(g - r) / (1 + abs(r)) for g, r in zip(got, ref)))
            if kills and kref is not None:
                kg = b.evaluate([k.i for k in kills], list(z), pv, [])
                for g, r in zip(kg, kref):
                    err = max(err, abs(g - r) / (1 + abs(r)))
        worst[ch] = err
        print(BASE, ch, "nodes FP", len(J["FP"]), "KP", len(J["KP"]), "keys", len(J["YO"]), "max rel err", err, flush=True)
    return worst
if __name__ == "__main__":
    BASE, od = sys.argv[1], sys.argv[2]
    os.makedirs(od, exist_ok=True)
    w = check(BASE, np.random.default_rng(5))
    assert max(w.values()) < 1e-9, w
    lines = []
    for ch in KINDS_OF[BASE]:
        J, _, _, _ = build(BASE, ch)
        J["self_check"] = w[ch]
        fn = os.path.join(od, "PTMKind%s%s_mmk1_v2.json" % (BASE, ch))
        s = json.dumps(J)
        open(fn, "w").write(s)
        lines.append("%s  %s" % (hashlib.sha256(s.encode()).hexdigest()[:16], os.path.basename(fn)))
    open(os.path.join(od, "SHA16_PTMKind%s_mmk1_v2.txt" % BASE), "w").write("\n".join(lines) + "\n")
    print("\n".join(lines))
