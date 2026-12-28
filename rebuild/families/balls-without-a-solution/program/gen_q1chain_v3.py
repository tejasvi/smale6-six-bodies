"""The chain of bounds at a point t = T0 of the curve, in rational numbers: what the equations say about mu3, v, l3, the three roots Q,
X12, X23, tau, a, the norms of bhat and yhat, theta1 and eta when mu2 and u lie in the ball and 1/P (or Q/P) in one of its three discs.
Called with DEXP DRAT T0: the ball has radius 2^-DEXP, its window of mu2 is DRAT radii wide on each side. The result goes to the working folder."""
import sys, os, math, json
from fractions import Fraction as Fr
import sympy as sp

DEXP = int(sys.argv[1]) if len(sys.argv) > 1 else 13
DRAT = Fr(sys.argv[2]) if len(sys.argv) > 2 else Fr(9)
T0 = Fr(sys.argv[3]) if len(sys.argv) > 3 else Fr(os.environ.get("QONE_T0", "4/5"))
d = Fr(1, 2 ** DEXP)
DEL = DRAT * d
MU2 = 2 * T0 ** 2 / (1 - T0 ** 6); MU3 = (1 + T0 ** 6) / (1 - T0 ** 6); BH0 = (1 + MU3) / 3
L3C = (-(1 - T0 ** 6) / (1 + T0 ** 6), -2 * T0 ** 3 / (1 + T0 ** 6))
UC = (Fr(0), T0)
S3LO, S3HI = Fr(1732050807, 10 ** 9), Fr(1732050808, 10 ** 9)
S3A = Fr(173205, 100000)
_ct = Fr(round(T0 * Fr(math.sqrt(3)) / 2 * 2 ** 40), 2 ** 40)      # dyadic centres
CTH = {90: (Fr(0), T0), -30: (_ct, -T0 / 2), -150: (-_ct, -T0 / 2)}
NFA = T0.denominator ** 6 - T0.numerator ** 6          # NF = NFA (1 + mu3 Q^5 v) - NFB v^3 Q^3 (= 11529, 31250 at T0 = 4/5)
NFB = 2 * T0.denominator ** 6
assert 3 * BH0 * NFA == NFB
TH1M = Fr(round((1 + T0 ** 6) / 2 * math.sqrt(3) * 10 ** 7), 10 ** 7)
PDEN = 10 ** 7


def cmul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def sqrt_up(q):
    q = Fr(q)
    if q == 0:
        return Fr(0)
    r = Fr(math.sqrt(float(q))) * (1 + Fr(1, 10 ** 9))
    r = Fr(r.numerator * 10 ** 15 // r.denominator + 1, 10 ** 15)
    assert r * r >= q
    return r


def sqrt_dn(q):
    q = Fr(q)
    if q <= 0:
        return Fr(0)
    r = Fr(math.sqrt(float(q))) * (1 - Fr(1, 10 ** 9))
    r = Fr(r.numerator * 10 ** 15 // r.denominator, 10 ** 15)
    assert r * r <= q
    return r


def cbrt_up(q):
    r = Fr(float(q) ** (1 / 3)) * (1 + Fr(1, 10 ** 9))
    r = Fr(r.numerator * 10 ** 15 // r.denominator + 1, 10 ** 15)
    assert r ** 3 >= q
    return r


def cbrt_dn(q):
    r = Fr(float(q) ** (1 / 3)) * (1 - Fr(1, 10 ** 9))
    r = Fr(r.numerator * 10 ** 15 // r.denominator, 10 ** 15)
    assert r ** 3 <= q
    return r


def up(x, den=2 ** 50):
    x = Fr(x)
    return Fr(-((-x.numerator * den) // x.denominator), den)


def dn(x, den=2 ** 50):
    x = Fr(x)
    return Fr((x.numerator * den) // x.denominator, den)


def cabs_up(c):
    return sqrt_up(c[0] * c[0] + c[1] * c[1])


def pyth_point(m, ang, den=PDEN):
    if abs(math.cos(ang) + 1) < 1e-15:
        return (-m, Fr(0))
    s = Fr(round(math.tan(ang / 2) * den), den)
    return (m * (1 - s * s) / (1 + s * s), m * 2 * s / (1 + s * s))


def ev_terms(terms, vals):
    re = Fr(0); im = Fr(0)
    for mon, c in terms:
        acc = (Fr(c), Fr(0))
        for e, v in zip(mon, vals):
            for _ in range(e):
                acc = cmul(acc, v)
        re += acc[0]; im += acc[1]
    return (re, im)


def ddm(F, slots):
    """slots: list of (symbol, centre, modulus, radius). returns (centre value of F, DDM bound, per-slot (g, D))"""
    syms = [s for s, _, _, _ in slots]
    zz = {s: s for s in syms}
    ss = {s: sp.Symbol("S_" + s.name) for s in syms}
    Fe = sp.expand(F)
    cv = ev_terms([(list(m), int(c)) for m, c in sp.Poly(Fe, *syms).terms()], [c for _, c, _, _ in slots]) if Fe != 0 else (Fr(0), Fr(0))
    tot = Fr(0); det = []
    for j, s in enumerate(syms):
        Fk = sp.expand(Fe.subs({syms[i]: ss[syms[i]] for i in range(j)}))
        p = sp.Poly(Fk, s)
        G = sp.Integer(0)
        for (deg,), c in p.terms():
            if deg:
                G += c * sum(s ** t * ss[s] ** (deg - 1 - t) for t in range(deg))
        G = sp.expand(G)
        if G == 0:
            det.append(((Fr(0), Fr(0)), Fr(0))); continue
        gens = syms + [ss[x] for x in syms]
        terms = [(list(m), int(c)) for m, c in sp.Poly(G, *gens).terms()]
        cen = [c for _, c, _, _ in slots] * 2
        g = ev_terms(terms, cen)
        mods = [m for _, _, m, _ in slots] * 2
        rads = [r for _, _, _, r in slots] + [Fr(0)] * len(slots)
        D = Fr(0)
        for mm, c in terms:
            pa = Fr(1); pb = Fr(1)
            for e_, m_, r_ in zip(mm, mods, rads):
                if e_:
                    pa *= m_ ** e_; pb *= (m_ + r_) ** e_
            D += abs(c) * (pb - pa)
        gm = cabs_up(g)
        tot += slots[j][3] * (gm + D)
        det.append((g, D))
    return cv, up(tot), det


def main():
    R = {"DEXP": DEXP, "DRAT": str(DRAT)}
    mu2, u, W, mu3, l3, P, v, Q, Lc, a, yh, bh, tau, X12 = sp.symbols("mu2 u W mu3 l3 P v Q Lc a yh bh tau X12")
    l3c2 = cmul(L3C, L3C)
    Wc = (MU3 ** 3 * l3c2[0], MU3 ** 3 * l3c2[1])
    sl_mu2 = (mu2, (MU2, Fr(0)), MU2, DEL); sl_u = (u, UC, T0, d)
    cvE, epsE, _ = ddm((1 + mu2 * u) ** 2 * (u ** 2 + mu2) + W * u ** 2, [sl_mu2, sl_u, (W, Wc, MU3 ** 3, Fr(0))])
    assert cvE == (0, 0)
    uLo = T0 - d
    epsW = up(epsE / uLo ** 2)
    mu3lo0 = cbrt_dn(MU3 ** 3 - epsW)
    rho_mu3 = up(epsW / (mu3lo0 ** 2 + mu3lo0 * MU3 + MU3 ** 2))
    mu3lo, mu3hi = MU3 - rho_mu3, MU3 + rho_mu3
    sl_mu3 = (mu3, (MU3, Fr(0)), MU3, rho_mu3)
    cvG, epsG, _ = ddm(mu3 * u ** 2 + u ** 2 + mu2, [sl_mu3, sl_u, sl_mu2])
    assert cvG == (0, 0)
    u2mu2 = (MU2 - T0 ** 2) - d * (2 * T0 + d) - DEL
    rho_s = up(epsG / u2mu2)
    rho_v = up(rho_s / (2 - rho_s))
    vlo, vhi = 1 - rho_v, 1 + rho_v
    sl_v = (v, (Fr(1), Fr(0)), Fr(1), rho_v)
    cvF, epsF, _ = ddm(1 + mu2 * u + mu3 * v * Lc, [sl_mu2, sl_u, sl_mu3, sl_v, (Lc, L3C, Fr(1), Fr(0))])
    assert cvF == (0, 0)
    rho_l3 = up(epsF / (mu3lo * vlo))
    assert -L3C[1] - rho_l3 > 0          # v ~ -1 branch has Im l3 > 0
    xlo, xhi = L3C[0] - rho_l3, L3C[0] + rho_l3
    rlo, rhi = cbrt_dn((1 - xhi) / (1 + xhi)), cbrt_up((1 - xlo) / (1 + xlo))
    Wlo = dn((1 + rlo + rlo ** 3 + rlo ** 4) / rhi ** 2)
    m3 = Fr(math.floor(float(Wlo) ** 0.75 * 10 ** 6) - 1, 10 ** 6)
    assert m3 ** 4 <= Wlo ** 3 and m3 <= 8
    Amin = m3 - 1
    R.update(epsE=epsE, epsW=epsW, mu3lo0=mu3lo0, rho_mu3=rho_mu3, epsG=epsG, u2mu2=u2mu2, rho_s=rho_s, rho_v=rho_v, epsF=epsF, rho_l3=rho_l3,
             xlo=xlo, xhi=xhi, rlo=rlo, rhi=rhi, Wlo=Wlo, m3=m3, Amin=Amin)
    print("FRONT: mu3 %.2f d  v %.2f d (|v^2-1| %.2f d)  l3 %.2f d  r [%.6f, %.6f]  Amin %.4f" % (
        float(rho_mu3 / d), float(rho_v / d), float(rho_s / d), float(rho_l3 / d), float(rlo), float(rhi), float(Amin)), flush=True)
    for th in (90, -30, -150):
        Rt = {}
        c = CTH[th]
        c2 = c[0] ** 2 + c[1] ** 2
        cn = sqrt_dn(c2)
        invc = (c[0] / c2, -c[1] / c2)
        Pc = (Fr(0), -1 / T0) if th == 90 else pyth_point(1 / T0, -math.radians(th))
        gapP = abs(invc[0] - Pc[0]) + abs(invc[1] - Pc[1])
        rho_P = up(d / (cn * (cn - d)) + gapP)
        Plo, Phi = 1 / T0 - rho_P, 1 / T0 + rho_P
        sl_P = (P, Pc, 1 / T0, rho_P)
        cvQ, epsQ, _ = ddm(1 + mu2 * u * P ** 3 + mu3 * v, [sl_mu2, sl_u, sl_P, sl_mu3, sl_v])
        gQ = cabs_up(cvQ)
        epsQ3 = up((gQ + epsQ) / (mu3lo * vlo))
        r1Q = up(4 * epsQ3 / 3)
        assert r1Q < S3LO
        rho_Q = up(epsQ3 / ((S3LO - r1Q) ** 2))
        if os.environ.get("BALL_SET", "QB") != "QB":
            # second form: Q is pinned to v there (|Q - 1| <= RM v + tiny), so every Q radius of the chain covers 1.03 rho_v
            rho_Q = max(rho_Q, up(Fr(103, 100) * rho_v))
        rho_q = up(rho_Q * (2 + rho_Q))
        Qlo, Qhi = 1 - rho_Q, 1 + rho_Q
        ulo, uhi = T0 - d, T0 + d
        u2m1 = (1 + T0 ** 2) - d * (2 * T0 + d)
        Pc2 = cmul(Pc, Pc)
        P2m1 = sqrt_dn((Pc2[0] - 1) ** 2 + Pc2[1] ** 2) - rho_P * (2 / T0 + rho_P)
        R12 = sqrt_up(up(3 * uhi ** 2 * Phi ** 2 / (u2m1 * P2m1)))
        v2u2 = (1 + T0 ** 2) - (rho_s + d * (2 * T0 + d))
        Q2P2 = sqrt_dn((1 - Pc2[0]) ** 2 + Pc2[1] ** 2) - (rho_q + rho_P * (2 / T0 + rho_P))
        R23 = sqrt_up(up(3 * uhi ** 2 * vhi ** 2 * Phi ** 2 * Qhi ** 2 / (v2u2 * Q2P2)))
        mu2hi = MU2 + DEL
        BHmax = 1 + mu2hi * uhi ** 3 * Phi + mu3hi * vhi ** 3 * Qhi
        BHmaxw = 1 + mu2hi * uhi ** 3 * Phi + mu3hi * vhi ** 3 * (1 + rho_Q)
        K = up((3 * S3HI * (uhi * vhi * Phi * Qhi) ** 2 * BHmaxw / Amin + mu2hi * (vhi * Qhi) ** 2 * (uhi ** 2 + Phi ** 2) * R12 ** 3)
               / (mu3lo * (ulo * Plo) ** 2))
        L0 = S3LO - rho_s - rho_Q * (2 + rho_Q)
        B2 = dn(3 * (vlo * Qlo) ** 2 / (rho_s * (S3HI + rho_Q * (2 + rho_Q))))
        B3 = dn(B2 * sqrt_dn(B2))
        assert L0 * B3 > K, "omega kill fails"
        tau2 = up(rho_s * rho_q / (3 * (vlo * Qlo) ** 2))
        rho_tau = sqrt_up(tau2)
        mlo = vlo * Qlo; Mhi = vhi * Qhi
        cq = dn(S3LO * mlo - K * rho_tau ** 2)
        assert cq > 0 and (cq + K * rho_tau ** 2) * cq <= 3 * mlo ** 2
        eps_ratio = up(K * rho_tau ** 2 / cq)               # |a^2/(3 v^2 Q^2) - 1|
        cvVQ, epsVQ, _ = ddm(v ** 2 * Q ** 2 - 1, [sl_v, (Q, (Fr(1), Fr(0)), Fr(1), rho_Q)])
        eps_a2 = up(3 * Mhi ** 2 * eps_ratio + 3 * epsVQ + abs(3 - S3A ** 2))
        r1a = up(eps_a2 / S3A)
        rho_a = up(eps_a2 / (2 * S3A - r1a))
        alo, ahi = S3A - rho_a, S3A + rho_a
        sl_Q = (Q, (Fr(1), Fr(0)), Fr(1), rho_Q)
        cvNF, epsNF0, _ = ddm(NFA + NFA * mu3 * Q ** 5 * v - NFB * v ** 3 * Q ** 3, [sl_mu3, sl_Q, sl_v])
        assert cvNF == (0, 0), cvNF
        epsNF = up(epsNF0 / NFA)
        epsFF = up(epsNF / (3 * (vlo * Qlo) ** 3))          # |F - Fc|, Fc = (1 + MU3)/3 = BH0
        Fmax = BH0 + epsFF
        epsK0 = up(epsFF * (1 + eps_ratio) + Fmax * eps_ratio)
        RL = up(R23 ** 5 * (vhi ** 2 + uhi ** 2) ** 2 + mu3hi * vhi ** 3 * Qhi ** 5 * R12 ** 5 * (uhi ** 2 + 1) ** 2)
        Rp = up(RL / (9 * ulo ** 2 * vlo ** 5 * Qlo ** 5))
        bh_dev = up(epsK0 + rho_tau ** 3 * Rp)
        bhlo, bhhi = BH0 - bh_dev, BH0 + bh_dev
        eps_y3 = up(2 * (epsK0 + rho_tau ** 3 * Rp) / (BH0 - epsK0))
        r1y = up(4 * eps_y3 / 3)
        assert r1y < S3LO
        rho_y0 = up(eps_y3 / ((S3LO - r1y) ** 2))
        Rt.update(rho_P=rho_P, gapP=gapP, cn=cn, epsQ=epsQ, gQ=gQ, epsQ3=epsQ3, r1Q=r1Q, rho_Q=rho_Q, R12=R12, R23=R23, K=K, L0=L0, B2=B2, B3=B3,
                  rho_tau=rho_tau, cq=cq, eps_ratio=eps_ratio, epsVQ=epsVQ, eps_a2=eps_a2, r1a=r1a, rho_a=rho_a, epsNF=epsNF, epsK0=epsK0,
                  Rp=Rp, bh_dev=bh_dev, eps_y3=eps_y3, r1y=r1y, rho_y0=rho_y0, BHmax=BHmax)
        labs = {}
        for asg in (1, -1):
            for m in (1, 3, 5):
                yang = math.pi * m / 3
                yhc = pyth_point(Fr(1), yang)
                # exact root -t_m: m=1 -> e^{i pi/3} = (1/2, sqrt3/2), m=3 -> -1, m=5 -> (1/2, -sqrt3/2)
                if m == 3:
                    gap_y = abs(yhc[0] + 1) + abs(yhc[1])
                else:
                    sg = 1 if m == 1 else -1
                    gap_y = abs(yhc[0] - Fr(1, 2)) + max(abs(yhc[1] - sg * S3LO / 2), abs(yhc[1] - sg * S3HI / 2))
                rho_yh = up(rho_y0 + gap_y)
                ac = (asg * S3A, Fr(0))
                sl_a = (a, ac, S3A, rho_a)
                sl_yh = (yh, yhc, Fr(1), rho_yh)
                sl_bh = (bh, (BH0, Fr(0)), BH0, bh_dev)
                sl_tau = (tau, (Fr(0), Fr(0)), Fr(0), rho_tau)
                sl_X12 = (X12, (Fr(0), Fr(0)), Fr(0), R12)
                cvN1, epsN1, _ = ddm(mu3 * u ** 2 * a + tau ** 2 * mu2 * (u ** 2 - 1) * v ** 2 * X12 ** 3 * yh ** 2,
                                     [sl_mu3, sl_u, sl_a, sl_tau, sl_mu2, sl_v, sl_X12, sl_yh])
                cvD1, epsD1, _ = ddm(3 * u ** 2 * v ** 2 * bh * yh ** 2 + tau * mu3 * u ** 2 * a + tau ** 3 * mu2 * (u ** 2 - 1) * v ** 2 * X12 ** 3 * yh ** 2,
                                     [sl_u, sl_v, sl_bh, sl_yh, sl_tau, sl_mu3, sl_a, sl_mu2, sl_X12])
                nD1 = cabs_up(cvD1)
                nD1lo = sqrt_dn(cvD1[0] ** 2 + cvD1[1] ** 2)
                nN1 = cabs_up(cvN1)
                assert nD1lo > epsD1
                rho_q1 = up((epsN1 * nD1 + nN1 * epsD1) / (nD1lo * (nD1lo - epsD1)))
                # N1c / D1c vs the Pythagorean theta1 centre
                q = cvN1; dd = cvD1
                den = dd[0] ** 2 + dd[1] ** 2
                quo = ((q[0] * dd[0] + q[1] * dd[1]) / den, (q[1] * dd[0] - q[0] * dd[1]) / den)
                th1ang = (0.0 if asg > 0 else math.pi) - 2 * yang
                th1c = pyth_point(TH1M, th1ang)
                gap_t = abs(quo[0] - th1c[0]) + abs(quo[1] - th1c[1])
                rho_th1 = up(rho_q1 + gap_t)
                th1max = TH1M + rho_th1
                Tmax = 1 + rho_tau * th1max
                etamax = up(S3HI * Tmax * BHmax / (Amin * bhlo))
                labs[(asg, m)] = dict(yhc=yhc, gap_y=gap_y, rho_yh=rho_yh, epsN1=epsN1, epsD1=epsD1, cvN1=cvN1, cvD1=cvD1, rho_q1=rho_q1,
                                      th1c=th1c, gap_t=gap_t, rho_th1=rho_th1, etamax=etamax)
        Rt["labels"] = {"%d_%d" % k: vv for k, vv in labs.items()}
        R[th] = Rt
        wy = max(L["rho_yh"] for L in labs.values()); wt = max(L["rho_th1"] for L in labs.values()); we = max(L["etamax"] for L in labs.values())
        print("theta %4d: P %.2f d  Q %.2f d  |X12| <= %.4f  |X23| <= %.4f  K %.3f  omega L0 B3 %.1f  tau %.2f d  a %.2f d  bh %.2f d  "
              "yh %.2f d  th1 %.2f d  eta <= %.3f" % (th, float(rho_P / d), float(rho_Q / d), float(R12), float(R23), float(K), float(L0 * B3),
                                                       float(rho_tau / d), float(rho_a / d), float(bh_dev / d), float(wy / d), float(wt / d), float(we)), flush=True)

    def enc(o):
        if isinstance(o, Fr):
            return str(o)
        if isinstance(o, tuple):
            return [enc(x) for x in o]
        if isinstance(o, dict):
            return {str(k): enc(vv) for k, vv in o.items()}
        return o
    R["T0"] = str(T0)
    os.makedirs(os.environ["BALL_WORK"], exist_ok=True)
    json.dump(enc(R), open(os.environ["BALL_WORK"] + "/chain_T%d_%d_D%d_R%s.json" % (
        T0.numerator, T0.denominator, DEXP, str(DRAT).replace("/", "_")), "w"), indent=0)
    return R


if __name__ == "__main__":
    main()
    print("done")
