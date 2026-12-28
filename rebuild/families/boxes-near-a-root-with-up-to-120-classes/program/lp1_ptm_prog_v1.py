"""the same equations as straight-line programs"""
import os, sys, json, hashlib
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
os.environ.setdefault("OMP_NUM_THREADS", "1"); os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import numpy as np
import ptm_dsl_v1 as DSL
import mm_tm2_v1 as MT

SC = 60
ROUND_TRIPS = [2]
ONE = 1 << SC
NV = {"L": 7, "X": 7, "B": 8, "U": 1}


class N:
    __slots__ = ("b", "i")

    def __init__(self, b, i):
        self.b, self.i = b, i

    def _c(self, o):
        if isinstance(o, N):
            return o
        if isinstance(o, complex):
            assert o.real == int(o.real) and o.imag == int(o.imag)
            return N(self.b, self.b.cst(int(o.real) * ONE, int(o.imag) * ONE))
        assert isinstance(o, int)
        return N(self.b, self.b.cst(o * ONE, 0))

    def __add__(self, o):
        return N(self.b, self.b.add(self.i, self._c(o).i))
    __radd__ = __add__

    def __sub__(self, o):
        return N(self.b, self.b.sub(self.i, self._c(o).i))

    def __rsub__(self, o):
        return N(self.b, self.b.sub(self._c(o).i, self.i))

    def __mul__(self, o):
        if isinstance(o, int) and not isinstance(o, bool):
            return N(self.b, self.b.smul(o, self.i))
        return N(self.b, self.b.mul(self.i, self._c(o).i))
    __rmul__ = __mul__

    def __neg__(self):
        return N(self.b, self.b.neg(self.i))


def urow(w, tau, m2, t):
    u2 = w[0]
    e = tau * tau * tau
    m3 = 1 - e - m2
    t3 = t * t * t
    Tp = t3 + 1j
    Tm2 = t3 + MT.D2 * 1j
    Tm3 = t3 + MT.D3 * 1j
    a = Tp + m2 * Tm2 * u2
    return [e * e * e * u2 * u2 * a * a + m2 * a * a + m3 * m3 * m3 * Tm3 * Tm3 * u2 * u2]


def kind_outputs(b, ch):
    n = NV[ch]
    W = [N(b, b.fv(j)) for j in range(n)]
    tau = N(b, b.pv(0))
    m2 = N(b, b.pv(1))
    t = N(b, b.pv(2))
    if ch == "U":
        return urow(W, tau, m2, t), []
    p = tau * tau * tau if ch in ("L", "X") else tau
    rows = MT.rows(W, p, m2, t, ch)
    return rows, kill_outputs(b, ch, W, tau, m2, t)


def kill_outputs(b, ch, W, tau, m2, t):
    z = W
    eps = tau * tau * tau
    e2 = eps * eps
    m3 = 1 - eps - m2
    z0, z1, z2, z3, z4, z5 = z[:6]
    z0s, z1s, z2s, z3s = z0 * z0, z1 * z1, z2 * z2, z3 * z3
    z4c, z5c = z4 * z4 * z4, z5 * z5 * z5
    Pi = z0s * z1s * z2s * z3s
    if ch == "X":
        z6c = z[6] * z[6] * z[6]
        bb = eps * e2 - z2s * z2
        e4 = e2 * e2
        e6 = e4 * e2
        M5n = -(m3 * z6c * z0s * (z0s - z1s)) - e4 * (eps * e2 * z4c * z1s * z0s * (e2 * z0s - 1) + m2 * z4c * z1s * (e2 * z0s - 1)
                                                     + m3 * z5c * z0s * (e2 * z1s - 1))
        M5d = z0s * z1s * bb
        num = 1 + m2 * z0s * z2 + m3 * z1s * z3
        L0n = m2 * z4c * z1s * z3s * (e6 * z0s * z0s - z2s) + m3 * z5c * z0s * z2s * (e6 * z1s * z1s - z3s)
        L0d = Pi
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
    t2 = t * t
    t3 = t2 * t
    kq = t3 + (t2 + 1) * (t2 + 1) * (t2 + 1)
    K3a = num * L0d
    K3b = e2 * L0n if ch == "L" else L0n
    return [M5n, M5d, num, L0n, L0d, t3, kq, K3a, K3b]


def key_outputs(b, ch, W, tau):
    z = W
    eps = tau * tau * tau
    e2 = eps * eps
    if ch == "X":
        com = [z[2], z[3], z[4] * z[5], z[4] * z[6], z[5] * z[6]]
    elif ch == "L":
        com = [e2 * z[2], e2 * z[3], z[4] * z[5], e2 * z[4] * z[6], e2 * z[5] * z[6]]
    else:
        t4 = tau * tau * tau * tau
        com = [e2 * z[2], e2 * z[3], z[4] * z[5], t4 * z[4] * z[6], t4 * z[5] * z[6]]
    own = [z[2], z[3], z[4] * z[5], z[4] * z[6], z[5] * z[6]]
    return com + own


KILLSPEC = {
    "T2": "imNe (mul (out 0) (conj (out 1)))",
    "T3re": "imNe (mul (mul (out 2) (conj (out 3))) (out 4))",
    "S": "reNegS (mul (mul (mul (mul (out 0) (conj (out 1))) (out 2)) (conj (out 3))) (out 4))",
    "T3ab": "lt (out 7) (out 8) 9 l",
}


def build(ch):
    n = NV[ch]
    b = DSL.B(ONE, n)
    rows, kills = kind_outputs(b, ch)
    prog, pos = b.emit([r.i for r in rows])
    FO = [pos[r.i] for r in rows]
    kp, kpos = b.emit([k.i for k in kills]) if kills else ([], {})
    KO = [kpos[k.i] for k in kills]
    if ch == "U":
        yp, yo = [("fv", 0)], [0]
    else:
        keys = key_outputs(b, ch, [N(b, b.fv(j)) for j in range(n)], N(b, b.pv(0)))
        yp, ypos = b.emit([k.i for k in keys])
        yo = [ypos[k.i] for k in keys]
    return dict(kind="LP1_" + ch, d2=MT.D2, d3=MT.D3, pins=["tau", "m2", "t"], m=n, SC=SC, ONE=ONE,
                FP=[list(x) for x in prog], FO=FO, KP=[list(x) for x in kp], KO=KO,
                YP=[list(x) for x in yp], YO=yo,
                KO_names=["M5n", "M5d", "num", "L0n", "L0d", "t3", "kq", "K3a", "K3b"] if kills else [],
                kill_menu=KILLSPEC if kills else {}), b, rows, kills


def check(rng):
    worst = {}
    for ch in ("L", "X", "B", "U"):
        J, b, rows, kills = build(ch)
        n = NV[ch]
        err = 0.0
        for _ in range(5):
            z = rng.normal(size=n) + 1j * rng.normal(size=n)
            pv = [0.2 + 0.1 * rng.random(), 0.3 + 0.1 * rng.random(), 0.3 + 0.6 * rng.random()]
            got = b.evaluate([r.i for r in rows], list(z), pv, [])
            if ch == "U":
                ref = urow(list(z), pv[0], pv[1], pv[2])
            else:
                p = pv[0] ** 3 if ch in ("L", "X") else pv[0]
                ref = MT.rows(list(z), p, pv[1], pv[2], ch)
            err = max(err, max(abs(g - r) / (1 + abs(r)) for g, r in zip(got, ref)))
            if kills:
                kg = b.evaluate([k.i for k in kills], list(z), pv, [])
                env = {0: complex(pv[0] ** 3 if ch in ("L", "X") else pv[0]), 1: complex(pv[1]), 2: complex(pv[2])}
                for j in range(n):
                    env[MT.K + j] = complex(z[j])
                Kp = MT.kill_parts(ch)
                for nm, val in zip(["M5n", "M5d", "num", "L0n", "L0d", "t3", "kq"], kg):
                    rv = MT.ce_float(Kp[nm].e, env)
                    err = max(err, abs(val - rv) / (1 + abs(rv)))
        worst[ch] = err
        print(ch, "nodes FP", len(J["FP"]), "KP", len(J["KP"]), "max rel err", err, flush=True)
    return worst


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "check":
        check(np.random.default_rng(3))
    elif mode == "dump":
        od = sys.argv[2]
        os.makedirs(od, exist_ok=True)
        lines = []
        for ch in ("L", "X", "B", "U"):
            J, _, _, _ = build(ch)
            fn = os.path.join(od, "lp1prog_%s_v1.json" % ch)
            s = json.dumps(J)
            open(fn, "w").write(s)
            lines.append("%s  %s" % (hashlib.sha256(s.encode()).hexdigest()[:16], os.path.basename(fn)))
        open(os.path.join(od, "SHA16_lp1prog_v1.txt"), "w").write("\n".join(lines) + "\n")
        print("\n".join(lines))
