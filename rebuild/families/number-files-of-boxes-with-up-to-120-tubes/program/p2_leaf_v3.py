"""polynomials of low degree with derivatives"""
import os, sys, json, time, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
os.environ.setdefault("OMP_NUM_THREADS", "1"); os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import numpy as np
import linear as LA
from fractions import Fraction
from flint import acb, arb, ctx
import lp1_census_v2 as C2
import lp1_census_v6 as C6

ctx.prec = 128

class D:
    __slots__ = ("v", "g")
    def __init__(self, v, g):
        self.v = v; self.g = g
    @staticmethod
    def const(v, n):
        return D(v, [0] * n)
    def _c(self, o):
        return o if isinstance(o, D) else D(o, [0] * len(self.g))
    def __add__(self, o):
        o = self._c(o); return D(self.v + o.v, [a + b for a, b in zip(self.g, o.g)])
    __radd__ = __add__
    def __neg__(self):
        return D(-self.v, [-a for a in self.g])
    def __sub__(self, o):
        o = self._c(o); return D(self.v - o.v, [a - b for a, b in zip(self.g, o.g)])
    def __rsub__(self, o):
        return self._c(o) - self
    def __mul__(self, o):
        o = self._c(o); return D(self.v * o.v, [a * o.v + self.v * b for a, b in zip(self.g, o.g)])
    __rmul__ = __mul__
    def __truediv__(self, o):
        o = self._c(o); q = self.v / o.v
        return D(q, [(a - q * b) / o.v for a, b in zip(self.g, o.g)])
    def __rtruediv__(self, o):
        return self._c(o) / self
    def __pow__(self, k):
        assert isinstance(k, int) and k >= 0
        if k == 0:
            return D(1, [0] * len(self.g))
        r = self
        for _ in range(k - 1):
            r = r * self
        return r

def ball(a, b):
    a = Fraction(a); b = Fraction(b)
    mid = (a + b) / 2; rad = (b - a) / 2
    return acb(arb(arb(mid.numerator) / mid.denominator, arb(rad.numerator) / rad.denominator))

def exactc(x):
    fr, fi = Fraction(float(x.real)), Fraction(float(x.imag))
    return acb(arb(fr.numerator) / fr.denominator, arb(fi.numerator) / fi.denominator)

def rect(z0, r):
    fr = Fraction(float(r))
    rr = arb(0, arb(fr.numerator) / fr.denominator)
    return acb(z0.real + rr, z0.imag + rr)

def mass(e, h):
    return (1 - e - h) / 2, (1 - e + h) / 2

def rows7(w, e, h, chart):
    u2, u3, x, y, c12, c13, c23 = w
    m2, m3 = mass(e, h)
    G1 = 1 + m2 * u2 + m3 * u3
    G2 = e ** 3 * u2 ** 2 * u3 ** 2 + m2 * u3 ** 2 + m3 * u2 ** 2
    if chart == "L":
        k1 = e ** 2 * u2 ** 2 - 1; k2 = e ** 2 * u3 ** 2 - 1
        A = u3 ** 2 - u2 ** 2; B = u2 ** 2 * y ** 2 - u3 ** 2 * x ** 2
        P1 = u3 ** 2 * (e ** 3 * u2 ** 2 + m2)
        q2 = e ** 2 * u2 ** 4 - x ** 2; q3 = e ** 2 * u3 ** 4 - y ** 2; q23 = u2 ** 4 * y ** 2 - u3 ** 4 * x ** 2
        return [G1, G2,
                c12 ** 2 * k1 * (x ** 2 - u2 ** 2) - u2 ** 2 * x ** 2,
                c13 ** 2 * k2 * (y ** 2 - u3 ** 2) - u3 ** 2 * y ** 2,
                c23 ** 2 * A * B - u2 ** 2 * u3 ** 2 * x ** 2 * y ** 2,
                u2 ** 2 * u3 ** 2 + m2 * x ** 3 * u3 ** 2 + m3 * y ** 3 * u2 ** 2,
                c12 ** 3 * P1 * q2 * y ** 2 + m3 * c13 ** 3 * u2 ** 2 * x ** 2 * q3 + e ** 2 * m3 * c23 ** 3 * u2 ** 2 * q23]
    else:
        X, Y, C12, C13, C23 = x, y, c12, c13, c23
        k1 = e ** 2 * u2 ** 2 - 1; k2 = e ** 2 * u3 ** 2 - 1
        A = u3 ** 2 - u2 ** 2; B = u2 ** 2 * Y ** 2 - u3 ** 2 * X ** 2
        P1x = u3 ** 2 * (e ** 3 * u2 ** 2 + m2)
        q2 = e ** 6 * u2 ** 4 - X ** 2; q3 = e ** 6 * u3 ** 4 - Y ** 2; q23 = u2 ** 4 * Y ** 2 - u3 ** 4 * X ** 2
        return [G1, G2,
                C12 ** 2 * k1 * (X ** 2 - e ** 4 * u2 ** 2) - u2 ** 2 * X ** 2,
                C13 ** 2 * k2 * (Y ** 2 - e ** 4 * u3 ** 2) - u3 ** 2 * Y ** 2,
                C23 ** 2 * A * B - u2 ** 2 * u3 ** 2 * X ** 2 * Y ** 2,
                e ** 6 * u2 ** 2 * u3 ** 2 + m2 * u3 ** 2 * X ** 3 + m3 * u2 ** 2 * Y ** 3,
                P1x * q2 * C12 ** 3 * Y ** 2 + m3 * u2 ** 2 * C13 ** 3 * X ** 2 * q3 + m3 * u2 ** 2 * C23 ** 3 * q23]

def kill_quants(w, e, h, chart):
    u2, u3, x, y, c12, c13, c23 = w
    m2, m3 = mass(e, h)
    if chart == "X":
        x = x / e ** 2; y = y / e ** 2; c23 = c23 / e ** 2
    mu = 1
    B1 = (e * (mu * c12 ** 3 * u2 ** 2 * u3 ** 2 * (e ** 2 * u2 ** 2 - 1) + m2 * c12 ** 3 * u3 ** 2 * x ** 3 * (e ** 2 * u2 ** 2 - 1)
               + m3 * c13 ** 3 * u2 ** 2 * x ** 3 * (e ** 2 * u3 ** 2 - 1)) + m3 * c23 ** 3 * u2 ** 2 * (u2 ** 2 - u3 ** 2)) / u2 ** 2
    wt = -u3 ** 2 * (1 - e ** 3 * x ** 3) / B1
    F3 = (m2 * c12 ** 3 * u3 ** 2 * wt * y ** 2 * (u2 ** 2 - x ** 2) + m3 * c13 ** 3 * u3 ** 2 * wt * x ** 2 * (u3 ** 2 - y ** 2)
          + m3 * c23 ** 3 * wt * (u2 ** 4 * y ** 2 - u3 ** 4 * x ** 2) + u3 ** 2 * x ** 2 * y ** 2) / (u3 ** 2 * wt * x ** 2 * y ** 2)
    m5t = F3 - mu * e * c12 ** 3 + mu * e ** 3 * c12 ** 3 * u2 ** 4 / x ** 2
    L0t = 1 / wt - m5t - m2 * c12 ** 3 * (1 - u2 ** 2 / x ** 2) - m3 * c13 ** 3 * (1 - u3 ** 2 / y ** 2)
    numt = mu + e ** 2 * (m2 * u2 ** 2 * x + m3 * u3 ** 2 * y)
    return [e ** 3 * m5t, e * m5t * numt / L0t, numt / (e ** 2 * L0t)]

def eval_point(f, w, e, h, chart):
    n = 9
    W = [D(complex(w[i]), [1.0 if j == i else 0.0 for j in range(n)]) for i in range(7)]
    E = D(complex(e), [1.0 if j == 7 else 0.0 for j in range(n)])
    Hh = D(complex(h), [1.0 if j == 8 else 0.0 for j in range(n)])
    return f(W, E, Hh, chart)

def enclose(f, w0, W, pc, Bp, chart):
    n = 9
    Wd = [D(W[i], [acb(1) if j == i else acb(0) for j in range(n)]) for i in range(7)]
    Ed = D(Bp[0], [acb(1) if j == 7 else acb(0) for j in range(n)])
    Hd = D(Bp[1], [acb(1) if j == 8 else acb(0) for j in range(n)])
    vals = f(Wd, Ed, Hd, chart)
    cvals = f([D.const(w0[i], n) for i in range(7)], D.const(pc[0], n), D.const(pc[1], n), chart)
    out = []
    for q, qc in zip(vals, cvals):
        s = qc.v
        for j in range(7):
            s = s + q.g[j] * (W[j] - w0[j])
        s = s + q.g[7] * (Bp[0] - pc[0]) + q.g[8] * (Bp[1] - pc[1])
        out.append((s, q))
    return out

def krawczyk(w0, r, pc, Bp, chart, Y):
    n = 9
    W = [rect(w0[i], r[i]) for i in range(7)]
    w0d = [D.const(w0[i], n) for i in range(7)]
    Ed = D(Bp[0], [acb(1) if j == 7 else acb(0) for j in range(n)])
    Hd = D(Bp[1], [acb(1) if j == 8 else acb(0) for j in range(n)])
    Fb = rows7(w0d, Ed, Hd, chart)
    Fp = rows7([w0[i] for i in range(7)], pc[0], pc[1], chart)
    Fc = [Fp[i] + Fb[i].g[7] * (Bp[0] - pc[0]) + Fb[i].g[8] * (Bp[1] - pc[1]) for i in range(7)]
    Wd = [D(W[i], [acb(1) if j == i else acb(0) for j in range(n)]) for i in range(7)]
    JW = rows7(Wd, D.const(Bp[0], n), D.const(Bp[1], n), chart)
    K = []
    for i in range(7):
        s = w0[i]
        for k in range(7):
            s = s - Y[i][k] * Fc[k]
        for j in range(7):
            m = acb(1) if i == j else acb(0)
            for k in range(7):
                m = m - Y[i][k] * JW[k].g[j]
            s = s + m * (W[j] - w0[j])
        K.append(s)
    ok = all(rect(w0[i], 0.999 * r[i]).contains(K[i]) for i in range(7))
    return ok, W, K

def u_disc(Bp, u0):
    e, h = Bp
    m2, m3 = mass(e, h)
    def q_dq(u):
        v = -(1 + m2 * u) / m3; dv = -m2 / m3
        return (e ** 3 * u ** 2 * v ** 2 + m2 * v ** 2 + m3 * u ** 2,
                e ** 3 * (2 * u * v ** 2 + 2 * u ** 2 * v * dv) + 2 * m2 * v * dv + 2 * m3 * u)
    c = exactc(u0)
    _, dqc = q_dq(c)
    dqc = exactc(complex(dqc.mid()))
    for r in [1e-10, 1e-8, 1e-6, 1e-4, 1e-3, 3e-3, 1e-2, 2e-2, 4e-2, 8e-2]:
        U = rect(c, r)
        qc, _ = q_dq(c)
        _, dqU = q_dq(U)
        Kv = c - qc / dqc + (1 - dqU / dqc) * (U - c)
        if rect(c, 0.999 * r).contains(Kv):
            return r
    return None

def main():
    m1a, m1b, ha, hb = [Fraction(v) for v in sys.argv[1:5]]
    outf = sys.argv[5]
    seed = int(sys.argv[6]) if len(sys.argv) > 6 else 1
    t0 = time.time()
    m1c, hc = (m1a + m1b) / 2, (ha + hb) / 2
    pc = (acb(arb(m1c.numerator) / m1c.denominator), acb(arb(hc.numerator) / hc.denominator))
    Bp = (ball(m1a, m1b), ball(ha, hb))
    ec, m2c, m3c = float(m1c), float((1 - m1c - hc) / 2), float((1 - m1c + hc) / 2)
    near, rts = C2.near_roots(ec, m2c, m3c, 1.0, 1.0, ec, 1.0)
    (u2c, u3c), dev = near[0]
    P = dict(u2=u2c, u3=u3c, eps=ec, mu=1.0, m2=m2c, m3=m3c)
    rng = np.random.default_rng(seed)
    cls, nL = C6.census_root(P, rng, int(os.environ.get("TRIES", "3")))
    t_census = time.time() - t0
    ru = u_disc(Bp, u2c)
    rec = dict(box=dict(m1=[str(m1a), str(m1b)], h=[str(ha), str(hb)]), census=dict(total=len(cls), L=nL, X=len(cls) - nL),
               u_disc=dict(centre=[u2c.real, u2c.imag], radius=ru), classes=[])
    t1 = time.time()
    tubes = []
    for k, (zl, ch) in enumerate(cls):
        if ch == "X":
            zc = [zl[0] * ec ** 2, zl[1] * ec ** 2, zl[2], zl[3], zl[4] * ec ** 2]
        else:
            zc = list(zl)
        w0c = [u2c, u3c] + [complex(v) for v in zc]
        F0 = eval_point(rows7, w0c, ec, float(hc), ch)
        Jn = np.array([[complex(F0[i].g[j]) for j in range(7)] for i in range(7)])
        Jp = np.array([[complex(F0[i].g[7]), complex(F0[i].g[8])] for i in range(7)])
        Yn = LA.inv(Jn)
        dw = -Yn @ Jp
        half = np.array([float(m1b - m1a) / 2, float(hb - ha) / 2])
        var = np.abs(dw) @ half
        Y = [[exactc(Yn[i][j]) for j in range(7)] for i in range(7)]
        w0 = [exactc(v) for v in w0c]
        okk = False; used = None
        for fac in [1.5, 3.0, 6.0, 12.0]:
            r = [max(fac * var[i], 1e-13 * max(1.0, abs(w0c[i]))) for i in range(7)]
            ok, W, K = krawczyk(w0, r, pc, Bp, ch, Y)
            if ok:
                okk = True; used = r; break
        entry = dict(k=k, chart=ch, kraw=okk, r=used, cond=float(np.linalg.cond(Jn)))
        if okk:
            entry["xy_nonzero"] = (not W[2].contains(acb(0))) and (not W[3].contains(acb(0)))
            enc = enclose(kill_quants, w0, W, pc, Bp, ch)
            m5, MT, kap = enc[0][0], enc[1][0], enc[2][0]
            kill = None
            if MT.real < 0:
                kill = "KillS"
            elif m5.imag > 0 or m5.imag < 0:
                kill = "real"
            elif kap.imag > 0 or kap.imag < 0:
                kill = "T3pp"
            elif abs(kap) < 9:
                kill = "test4"
            entry["kill"] = kill
            Lw = W[2:] if ch == "L" else [W[2] / Bp[0] ** 2, W[3] / Bp[0] ** 2, W[4], W[5], W[6] / Bp[0] ** 2]
            tubes.append((k, Lw))
        rec["classes"].append(entry)
    t2 = time.time()
    def disjoint(A, B):
        return any(not A[i].overlaps(B[i]) for i in range(5))
    ndis = nov = 0
    for i in range(len(tubes)):
        for j in range(i + 1, len(tubes)):
            A, B = tubes[i][1], tubes[j][1]
            Bf = B[:2] + [-B[2], -B[3], -B[4]]
            if disjoint(A, B) and disjoint(A, Bf):
                ndis += 1
            else:
                nov += 1
    nself = sum(1 for (k, Z) in tubes if disjoint(Z, Z[:2] + [-Z[2], -Z[3], -Z[4]]))
    kills = {}
    for c in rec["classes"]:
        kills[str(c.get("kill"))] = kills.get(str(c.get("kill")), 0) + 1
    rec["summary"] = dict(u_disc_ok=ru is not None, tubes_ok=sum(1 for c in rec["classes"] if c["kraw"]), of=len(cls), kills=kills,
                          pairs_disjoint=ndis, pairs_overlap=nov, self_flip_disjoint=nself,
                          xy_nonzero=sum(1 for c in rec["classes"] if c.get("xy_nonzero")),
                          sec_census=round(t_census, 1), sec_tubes=round(t2 - t1, 1), sec_disj=round(time.time() - t2, 1), sec_total=round(time.time() - t0, 1))
    json.dump(rec, open(outf, "w"), indent=1)
    print(json.dumps(rec["summary"]))

if __name__ == "__main__":
    main()
