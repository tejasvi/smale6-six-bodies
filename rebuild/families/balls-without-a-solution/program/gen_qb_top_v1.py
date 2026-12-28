"""Writes the file Top<angle> of one ball: the branch Q near 1 (bounds of tau, a, bhat, yhat, the labels), the six lemmas fin_<k>, and `chain`:
all branches together, no point over the ball at this angle. Called with the angle."""
import sys, os, math, json
sys.set_int_max_str_digits(0)
from fractions import Fraction as Fr
import importlib.util

THETA = int(sys.argv[1])
_argv = list(sys.argv); sys.argv = [sys.argv[0], str(THETA)]
spec = importlib.util.spec_from_file_location("gth", os.path.join(os.path.dirname(os.path.abspath(__file__)), "gen_qb_theta_v1.py"))
gth = importlib.util.module_from_spec(spec); spec.loader.exec_module(gth)
spec2 = importlib.util.spec_from_file_location("gcq", os.path.join(os.path.dirname(os.path.abspath(__file__)), "gen_qb_cq_v1.py"))
gcq = importlib.util.module_from_spec(spec2); spec2.loader.exec_module(gcq)
sys.argv = _argv
cl2, chain_mod = gth.cl2, gth.chain_mod
BALL, QBM = gth.BALL, gth.QBM
T0, DEXP, DRAT, MB, NB = BALL["T0"], BALL["DEXP"], BALL["DRAT"], BALL["MB"], BALL["NB"]
NFA, NFB = chain_mod.NFA, chain_mod.NFB
q, r_, qi, lean_expr, DDM = cl2.q, cl2.r_, cl2.qi, cl2.lean_expr, cl2.DDM
d, DEL = chain_mod.d, chain_mod.DEL
MU2, MU3, BH0, L3C, UC = chain_mod.MU2, chain_mod.MU3, chain_mod.BH0, chain_mod.L3C, chain_mod.UC
S3LO, S3HI, S3A = chain_mod.S3LO, chain_mod.S3HI, chain_mod.S3A
up, dn, sqrt_up, sqrt_dn = chain_mod.up, chain_mod.dn, chain_mod.sqrt_up, chain_mod.sqrt_dn
TN = gth.TN
RADG, RADP, RM, LABELS, RS, AMIN = gth.RADG, gth.RADP, gth.RM, gth.LABELS, gth.RS, gth.AMIN
HDR = cl2.HDR
U = gth.U
lit_qi, lit_q = cl2.lit_list_qi, cl2.lit_list_q
qq = gcq.qq
DP = NB + ".Q1D."
NUM = "(X23 ^ 5 * (v ^ 2 - u ^ 2) ^ 2 + (mu3 : ℂ) * v ^ 3 * Q ^ 5 * X12 ^ 5 * (u ^ 2 - 1) ^ 2)"
DEN = "(9 * u ^ 2 * v ^ 5 * Q ^ 5)"
K0E = "-a ^ 2 * (1 + (mu3 : ℂ) * Q ^ 5 * v) / (9 * v ^ 5 * Q ^ 5)"
XS = "(⟨tau, mu3, u, v, l3, P, Q, yh, a, bh, th1⟩ : Pt)"
PS = "(⟨mu2, X12, X23, eta⟩ : Par)"
NEGT = {3: (Fr(-1), Fr(0), Fr(0), Fr(0)), 5: (Fr(1, 2), Fr(0), Fr(0), Fr(-1, 2)), 1: (Fr(1, 2), Fr(0), Fr(0), Fr(1, 2))}


def cdiv(a, b):
    den = b[0] ** 2 + b[1] ** 2
    return ((a[0] * b[0] + a[1] * b[1]) / den, (a[1] * b[0] - a[0] * b[1]) / den)


def main():
    I = gth.compute()
    if BALL.get("QFORM"):
        # second form: q1 / fin take the q1 constants (RPq1 >= the Q-form P radius, R12q1, Kq1); chain weakens pre's RP / R12 / K to them
        I = dict(I)
        I["RP_pre"], I["R12_pre"], I["K_pre"], I["RQ_pre"] = I["RP"], I["R12"], I["K"], I["RQ"]
        I["RP"], I["Plo"], I["Phi"], I["P2m1"], I["R12"], I["K"] = I["RPq1"], I["Ploq1"], I["Phiq1"], I["P2m1q1"], I["R12q1"], I["Kq1"]
        I["RQ"] = I["RQq1"]
    RQ, RP, R12, K = I["RQ"], I["RP"], I["R12"], I["K"]
    vlo, vhi, ulo, uhi, Phi = I["vlo"], I["vhi"], I["ulo"], I["uhi"], I["Phi"]
    mu3hi, mu2hi = I["mu3hi"], I["mu2hi"]
    Qlo, Qhi = 1 - RQ, 1 + RQ
    Rq = up(RQ * (2 + RQ))
    m = vlo * Qlo; M = vhi * Qhi
    v2u2 = (1 + T0 ** 2) - RS - d * ((2 * T0) + d)
    Pc2 = I["Pc2"]
    omPc2 = (1 - Pc2[0], -Pc2[1])
    omPc2lo = sqrt_dn(omPc2[0] ** 2 + omPc2[1] ** 2)
    Q2P2 = omPc2lo - Rq - RP * (2 * (1 / T0) + RP)
    assert v2u2 > 0 and Q2P2 > 0
    R23 = sqrt_up(up(3 * uhi ** 2 * vhi ** 2 * Phi ** 2 * Qhi ** 2 / (v2u2 * Q2P2)))
    assert R23 <= RADP["X23"]
    RTAU = sqrt_up(up(RS * Rq / (3 * m ** 2)))
    assert RTAU <= RM["tau"] and RTAU <= RADG["tau"]
    cq = dn(S3LO * m - K * RTAU ** 2)
    assert cq > 0 and (cq + K * RTAU ** 2) * cq <= 3 * m ** 2
    EA2P = up(3 * M ** 2 * K * RTAU ** 2 / cq)
    DVQ = DDM("VQ", lambda v, Q: v ** 2 * Q ** 2 - 1, [("v", False, RM["v"], Fr(1)), ("Q", False, RM["Q"], Fr(1))])
    cenVQ = [(Fr(1), Fr(0)), (Fr(1), Fr(0))]
    gVQ, fcVQ = DVQ.centre_vals(cenVQ); mgVQ = DVQ.mods_of(gVQ); BVQ = DVQ.bound(gVQ)
    assert fcVQ == (0, 0)
    assert 3 - S3A ** 2 >= 0
    EA2 = up(EA2P + 3 * BVQ + (3 - S3A ** 2))
    R1A = up(EA2 / S3A)
    assert R1A < 2 * S3A
    RA = up(EA2 / (2 * S3A - R1A))
    assert RA <= RM["a"]
    DNF = DDM("NF", lambda mu3, Q, v: NFA + NFA * mu3 * Q ** 5 * v - NFB * v ** 3 * Q ** 3,
              [("mu3", True, RM["mu3"], MU3), ("Q", False, RM["Q"], Fr(1)), ("v", False, RM["v"], Fr(1))])
    cenNF = [(MU3, Fr(0)), (Fr(1), Fr(0)), (Fr(1), Fr(0))]
    gNF, fcNF = DNF.centre_vals(cenNF); mgNF = DNF.mods_of(gNF); BNF = DNF.bound(gNF)
    assert fcNF == (0, 0)
    LO = min(vlo, Qlo)
    FM = up((1 + mu3hi * Qhi ** 5 * vhi) / (3 * LO ** 6))
    EK0 = up(BNF / (3 * NFA * LO ** 6) + EA2P / (3 * LO ** 4) * FM)
    RLM = up(R23 ** 5 * (vhi ** 2 + uhi ** 2) ** 2 + mu3hi * vhi ** 3 * Qhi ** 5 * R12 ** 5 * (uhi ** 2 + 1) ** 2)
    RPM = up(RLM / (9 * ulo ** 2 * LO ** 10))
    RBH = up(EK0 + RTAU ** 3 * RPM)
    assert RBH <= RM["bh"] and EK0 < BH0
    EY3 = up(2 * (EK0 + RTAU ** 3 * RPM) / (BH0 - EK0))
    R1Y = up(4 * EY3 / 3)
    assert R1Y < S3LO
    RY0 = up(EY3 / ((S3LO - R1Y) ** 2))
    bhlo = BH0 - RBH
    assert bhlo > 0
    BM = 1 + mu2hi * uhi ** 3 * Phi + mu3hi * vhi ** 3 * Qhi
    print("theta %d Q~1: RQ %.2f d R23 %.4f tau %.2f d cq %.4f a %.2f d bh %.2f d yh0 %.2f d" % (
        THETA, float(RQ / d), float(R23), float(RTAU / d), float(cq), float(RA / d), float(RBH / d), float(RY0 / d)), flush=True)
    G = dict(Qlo=Qlo, Qhi=Qhi, Rq=Rq, m=m, M=M, v2u2=v2u2, omPc2=omPc2, omPc2lo=omPc2lo, Q2P2=Q2P2, R23=R23, RTAU=RTAU, cq=cq, EA2P=EA2P,
             gVQ=gVQ, mgVQ=mgVQ, BVQ=BVQ, EA2=EA2, R1A=R1A, RA=RA, gNF=gNF, mgNF=mgNF, BNF=BNF, LO=LO, FM=FM, EK0=EK0, RLM=RLM, RPM=RPM,
             RBH=RBH, EY3=EY3, R1Y=R1Y, RY0=RY0, bhlo=bhlo, BM=BM, DVQ=DVQ, DNF=DNF)
    DN1 = DDM("N1", lambda mu3, u, a, tau, mu2, v, X12, yh: mu3 * u ** 2 * a + tau ** 2 * mu2 * (u ** 2 - 1) * v ** 2 * X12 ** 3 * yh ** 2,
              [("mu3", True, RM["mu3"], MU3), ("u", False, d, T0), ("a", False, RM["a"], S3A), ("tau", True, RM["tau"], Fr(0)),
               ("mu2", True, DEL, MU2), ("v", False, RM["v"], Fr(1)), ("X12", False, RM["X12"], Fr(0)), ("yh", False, RM["yh"], Fr(1))])
    DD1 = DDM("D1", lambda u, v, bh, yh, tau, mu3, a, mu2, X12: 3 * u ** 2 * v ** 2 * bh * yh ** 2 + tau * mu3 * u ** 2 * a
              + tau ** 3 * mu2 * (u ** 2 - 1) * v ** 2 * X12 ** 3 * yh ** 2,
              [("u", False, d, T0), ("v", False, RM["v"], Fr(1)), ("bh", True, RM["bh"], BH0), ("yh", False, RM["yh"], Fr(1)),
               ("tau", True, RM["tau"], Fr(0)), ("mu3", True, RM["mu3"], MU3), ("a", False, RM["a"], S3A), ("mu2", True, DEL, MU2),
               ("X12", False, RM["X12"], Fr(0))])
    labs = []
    for k, (asg, mm) in enumerate(LABELS):
        C = gth.centre(asg, mm)
        gapy = up(gcq.gapv(*NEGT[mm], C["yh"]))
        RYH = up(RY0 + gapy)
        assert RYH <= RM["yh"] and RYH <= RADG["yh"]
        cenN = [(MU3, Fr(0)), UC, C["a"], (Fr(0), Fr(0)), (MU2, Fr(0)), (Fr(1), Fr(0)), (Fr(0), Fr(0)), C["yh"]]
        cenD = [UC, (Fr(1), Fr(0)), (BH0, Fr(0)), C["yh"], (Fr(0), Fr(0)), (MU3, Fr(0)), C["a"], (MU2, Fr(0)), (Fr(0), Fr(0))]
        gN, fcN = DN1.centre_vals(cenN); mgN = DN1.mods_of(gN); BN1 = DN1.bound(gN)
        gD, fcD = DD1.centre_vals(cenD); mgD = DD1.mods_of(gD); BD1 = DD1.bound(gD)
        Dlo = sqrt_dn(fcD[0] ** 2 + fcD[1] ** 2); Nhi = sqrt_up(fcN[0] ** 2 + fcN[1] ** 2)
        assert BD1 < Dlo
        qb = up(BN1 / (Dlo - BD1) + Nhi * BD1 / ((Dlo - BD1) * Dlo))
        qQ = cdiv(fcN, fcD)
        dqt = (qQ[0] - C["th1"][0], qQ[1] - C["th1"][1])
        gapT = sqrt_up(dqt[0] ** 2 + dqt[1] ** 2)
        RTH = up(qb + gapT)
        assert RTH <= RADG["th1"]
        Tm = 1 + RTAU * (gth.TH1M + RTH)
        ETAM = up(S3HI * Tm * BM / (AMIN * bhlo))
        assert ETAM <= RADP["eta"]
        labs.append(dict(k=k, asg=asg, mm=mm, C=C, gapy=gapy, RYH=RYH, cenN=cenN, cenD=cenD, gN=gN, fcN=fcN, mgN=mgN, BN1=BN1, gD=gD, fcD=fcD,
                         mgD=mgD, BD1=BD1, Dlo=Dlo, Nhi=Nhi, qb=qb, qQ=qQ, dqt=dqt, gapT=gapT, RTH=RTH, Tm=Tm, ETAM=ETAM))
        print("  label k%d (a %+d, m %d): yh %.2f d th1 %.2f d eta <= %.3f" % (k, asg, mm, float(RYH / d), float(RTH / d), float(ETAM)), flush=True)
    L = ["import %s.Cq%s\nimport EqMass.Q1ChainKit7V1\n" % (MB, TN), HDR,
         "/-! %s.Top%s (eqMass1, 2026-12-14; generated by py/gen_qb_top_v1.py, ball t = %s, d = 2^-%d, theta = %d deg): the Q ~ 1 branch\n"
         "(blow-up bounds, labels, fin_<k>) and `chain` (front + pre + omega kills + Q ~ 1). -/\n" % (MB, TN, T0, DEXP, THETA),
         "namespace %s.Q1Top%s\n\nopen EqMass.Kit EqMass.Kit2 EqMass.Kit3 EqMass.Q1Kit EqMass.Q1P EqMass.Q1C EqMass.Q1C2 EqMass.Q1C3 EqMass.Q1C4 "
         "EqMass.Q1C5 EqMass.Q1C6 EqMass.Q1C7 %s.Q1Fr EqMass.Q1Cv EqMass.Q1CB EqMass.Q1B %s %s.Q1L%s %s.Q1Cq%s\n\nnoncomputable section\n" % (
             NB, TN, NB, NB, NB, TN, NB, TN)]
    for lb in labs:
        L.append(emit_fin(I, G, lb, DN1, DD1))
    L.append(emit_q1(I, G, labs))
    L.append(emit_chain(I, G))
    L.append("end\n\nend %s.Q1Top%s\n\n#print axioms %s.Q1Top%s.chain\n" % (NB, TN, NB, TN))
    open(QBM.mod_path(BALL, "Top%s" % TN), "w").write("\n".join(L))
    print("wrote %s.Top%s" % (MB, TN))


def emit_fin(I, G, lb, DN1, DD1):
    k = lb["k"]; kk = "k%d" % k; C = lb["C"]
    T = []
    yhc, ac, th1c = qi(C["yh"]), qi(C["a"]), qi(C["th1"])
    Pcq = qi(I["Pc"]); L3q = qi(L3C)
    T.append("theorem fin_%s (x : Pt) (p : Par) (eta0 th BH A : ℂ) (bp : ℝ)" % kk)
    T.append("    (b0 : 0 < x.tau) (b0' : x.tau ≤ %s) (b1 : |x.mu3 - %s| ≤ %s) (b2 : ‖x.u - %s‖ ≤ %s) (b3 : ‖x.v - 1‖ ≤ %s)" % (
        r_(G["RTAU"]), r_(MU3), r_(RM["mu3"]), U, r_(d), r_(RM["v"])))
    T.append("    (b4 : ‖x.l3 - toI %s‖ ≤ %s) (b5 : ‖x.P - toI %s‖ ≤ %s) (b6 : ‖x.Q - 1‖ ≤ %s) (b7 : ‖x.yh - toI %s‖ ≤ %s)" % (
        L3q, r_(RM["l3"]), Pcq, r_(I["RP"]), r_(I["RQ"]), yhc, r_(lb["RYH"])))
    T.append("    (b8 : ‖x.a - toI %s‖ ≤ %s) (b9 : |x.bh - %s| ≤ %s)" % (ac, r_(G["RA"]), r_(BH0), r_(G["RBH"])))
    T.append("    (p0 : |p.mu2 - %s| ≤ %s) (p1 : ‖p.X12‖ ≤ %s) (p2 : ‖p.X23‖ ≤ %s)" % (r_(MU2), r_(DEL), r_(I["R12"]), r_(G["R23"])))
    T.append("    (hx_b1 : rb1 x p = 0) (hx_b2 : rb2 x p = 0) (hx_cub : rcub x p = 0) (hx_Ev : rEv x p = 0) (hx_EQ : rEQ x p = 0)")
    T.append("    (hx_L : rL x p = 0) (hx_R1 : rR1 x p = 0) (hx_RW : rRW x p = 0) (hx_R2 : rR2 x p = 0) (hx_comy : rcomy x p = 0)")
    T.append("    (hnx_l3 : Complex.normSq x.l3 = 1) (hnx_yh : Complex.normSq x.yh = 1)")
    T.append("    (h_lock : (Real.sqrt 3 : ℂ) * th * BH = A * eta0) (R_eta0 : eta0 - (x.tau : ℂ) ^ 3 * p.eta = 0)")
    T.append("    (R_th : th * (bp : ℂ) - (1 - (x.tau : ℂ) * x.th1) = 0) (R_bh : (x.bh : ℂ) - (bp : ℂ) * (x.tau : ℂ) ^ 3 = 0)")
    T.append("    (hBH : ‖BH‖ ≤ %s) (hA : %s ≤ ‖A‖) : False := by" % (r_(G["BM"]), r_(AMIN)))
    T.append("  have h1c : toI ⟨(1 : ℚ), (0 : ℚ)⟩ = 1 := by apply Complex.ext <;> simp [toI]")
    T.append("  have h0c : toI ⟨(0 : ℚ), (0 : ℚ)⟩ = 0 := by apply Complex.ext <;> simp [toI]")
    T.append("  have hz_mu3 : ‖(x.mu3 : ℂ) - toI ⟨%s, (0 : ℚ)⟩‖ ≤ ((%s : ℚ) : ℝ) := by rw [norm_real_sub_toI]; push_cast; linarith [b1]" % (q(MU3), q(RM["mu3"])))
    T.append("  have hz_u : ‖x.u - %s‖ ≤ ((%s : ℚ) : ℝ) := by push_cast; linarith [b2]" % (U, q(d)))
    T.append("  have hz_a : ‖x.a - toI %s‖ ≤ ((%s : ℚ) : ℝ) := by push_cast; linarith [b8]" % (ac, q(RM["a"])))
    T.append("  have hz_tau : ‖(x.tau : ℂ) - toI ⟨(0 : ℚ), (0 : ℚ)⟩‖ ≤ ((%s : ℚ) : ℝ) := by" % q(RM["tau"]))
    T.append("    rw [h0c, sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos b0]; push_cast; linarith [b0']")
    T.append("  have hz_mu2 : ‖(p.mu2 : ℂ) - toI ⟨%s, (0 : ℚ)⟩‖ ≤ ((%s : ℚ) : ℝ) := by rw [norm_real_sub_toI]; push_cast; linarith [p0]" % (q(MU2), q(DEL)))
    T.append("  have hz_v : ‖x.v - toI ⟨(1 : ℚ), (0 : ℚ)⟩‖ ≤ ((%s : ℚ) : ℝ) := by rw [h1c]; push_cast; linarith [b3]" % q(RM["v"]))
    T.append("  have hz_X12 : ‖p.X12 - toI ⟨(0 : ℚ), (0 : ℚ)⟩‖ ≤ ((%s : ℚ) : ℝ) := by rw [h0c, sub_zero]; push_cast; linarith [p1]" % q(RM["X12"]))
    T.append("  have hz_yh : ‖x.yh - toI %s‖ ≤ ((%s : ℚ) : ℝ) := by push_cast; linarith [b7]" % (yhc, q(RM["yh"])))
    T.append("  have hz_bh : ‖(x.bh : ℂ) - toI ⟨%s, (0 : ℚ)⟩‖ ≤ ((%s : ℚ) : ℝ) := by rw [norm_real_sub_toI]; push_cast; linarith [b9]" % (q(BH0), q(RM["bh"])))
    T.append("  -- theta1 = N1 / D1 (row R1), quotient of two DD majorants")
    T.append("  have hN := %sddmN1 x.mu3 x.u x.a x.tau p.mu2 x.v p.X12 x.yh %s %s %s %s (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) hz_mu3 hz_u hz_a hz_tau hz_mu2 hz_v hz_X12 hz_yh" % (
        DP, lit_qi(lb["cenN"]), lit_qi(lb["gN"]), lit_q(lb["mgN"]), qi(lb["fcN"])))
    T.append("  have hD := %sddmD1 x.u x.v x.bh x.yh x.tau x.mu3 x.a p.mu2 p.X12 %s %s %s %s (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) hz_u hz_v hz_bh hz_yh hz_tau hz_mu3 hz_a hz_mu2 hz_X12" % (
        DP, lit_qi(lb["cenD"]), lit_qi(lb["gD"]), lit_q(lb["mgD"]), qi(lb["fcD"])))
    T.append("  have hBN : (%sddmBN1 %s : ℚ) ≤ %s := by decide +kernel" % (DP, lit_q(lb["mgN"]), q(lb["BN1"])))
    T.append("  have hBD : (%sddmBD1 %s : ℚ) ≤ %s := by decide +kernel" % (DP, lit_q(lb["mgD"]), q(lb["BD1"])))
    Nz = lean_expr(DN1.F, DN1.z, ["(x.mu3 : ℂ)", "x.u", "x.a", "(x.tau : ℂ)", "(p.mu2 : ℂ)", "x.v", "p.X12", "x.yh"])
    Dz = lean_expr(DD1.F, DD1.z, ["x.u", "x.v", "(x.bh : ℂ)", "x.yh", "(x.tau : ℂ)", "(x.mu3 : ℂ)", "x.a", "(p.mu2 : ℂ)", "p.X12"])
    T.append("  have hN' : ‖%s - toI %s‖ ≤ ((%s : ℚ) : ℝ) := hN.trans (Rat.cast_le.mpr hBN)" % (Nz, qi(lb["fcN"]), q(lb["BN1"])))
    T.append("  have hD' : ‖%s - toI %s‖ ≤ ((%s : ℚ) : ℝ) := hD.trans (Rat.cast_le.mpr hBD)" % (Dz, qi(lb["fcD"]), q(lb["BD1"])))
    T.append("  have hDlo : ((%s : ℚ) : ℝ) ≤ ‖toI %s‖ := modLower_one _ _ (by norm_num) (by norm_num)" % (q(lb["Dlo"]), qi(lb["fcD"])))
    T.append("  have hNhi : ‖toI %s‖ ≤ ((%s : ℚ) : ℝ) := modUpper_one _ _ (by norm_num) (by norm_num)" % (qi(lb["fcN"]), q(lb["Nhi"])))
    T.append("  have hR1s := R1_solve x p hx_R1")
    T.append("  have eD : 3 * x.u ^ 2 * x.v ^ 2 * (x.bh : ℂ) * x.yh ^ 2 + (x.tau : ℂ) * (x.mu3 : ℂ) * x.u ^ 2 * x.a + (x.tau : ℂ) ^ 3 * (p.mu2 : ℂ) * (x.u ^ 2 - 1) * x.v ^ 2 * p.X12 ^ 3 * x.yh ^ 2 = %s := by ring" % Dz)
    T.append("  have eN : (x.mu3 : ℂ) * x.u ^ 2 * x.a + (x.tau : ℂ) ^ 2 * (p.mu2 : ℂ) * (x.u ^ 2 - 1) * x.v ^ 2 * p.X12 ^ 3 * x.yh ^ 2 = %s := by ring" % Nz)
    T.append("  rw [eD, eN] at hR1s")
    T.append("  have hDn : 0 < ‖%s‖ := by" % Dz)
    T.append("    have h1 := norm_ge_of_sub _ _ _ _ hD' hDlo")
    T.append("    have h2 : ((%s : ℚ) : ℝ) - ((%s : ℚ) : ℝ) > 0 := by norm_num" % (q(lb["Dlo"]), q(lb["BD1"])))
    T.append("    linarith")
    T.append("  have hDne : %s ≠ 0 := norm_pos_iff.mp hDn" % Dz)
    T.append("  have hth1 : x.th1 = (%s) / (%s) := by rw [eq_div_iff hDne]; exact hR1s" % (Nz, Dz))
    T.append("  have hq := quotient_near' _ _ _ _ _ _ _ _ hN' hD' hDlo hNhi (by norm_num)")
    qQ = lb["qQ"]
    T.append("  have hc0 : toI %s ≠ 0 := by intro h0; rw [h0, norm_zero] at hDlo; norm_num at hDlo" % qi(lb["fcD"]))
    T.append("  have hqv : toI %s / toI %s = toI %s := by" % (qi(lb["fcN"]), qi(lb["fcD"]), qi(qQ)))
    T.append("    rw [div_eq_iff hc0, ← toI_mul]")
    T.append("    congr 1")
    T.append("    decide +kernel")
    T.append("  have hgT : ‖toI %s / toI %s - toI %s‖ ≤ ((%s : ℚ) : ℝ) := by" % (qi(lb["fcN"]), qi(lb["fcD"]), th1c, q(lb["gapT"])))
    T.append("    rw [hqv, show toI %s - toI %s = toI %s by apply Complex.ext <;> simp only [Complex.sub_re, Complex.sub_im, toI_re, toI_im] <;> norm_num]" % (
        qi(qQ), th1c, qi(lb["dqt"])))
    T.append("    exact modUpper_one _ _ (by norm_num) (by norm_num)")
    T.append("  have b10 : ‖x.th1 - toI %s‖ ≤ %s := by" % (th1c, r_(lb["RTH"])))
    T.append("    rw [hth1]")
    T.append("    refine (norm_sub_tri _ _ _ _ _ hq hgT).trans ?_")
    T.append("    push_cast; norm_num")
    T.append("  -- eta from the lock row")
    T.append("  have hthc : ‖toI %s‖ = %s := by rw [norm_toI_pyth _ (%s) (by norm_num) (by norm_num)]; norm_num" % (th1c, r_(gth.TH1M), q(gth.TH1M)))
    T.append("  have hth1n : ‖x.th1‖ ≤ %s + %s := by have h := norm_le_add_r _ _ _ b10; rw [hthc] at h; exact h" % (r_(gth.TH1M), r_(lb["RTH"])))
    T.append("  have hTm : ‖1 - (x.tau : ℂ) * x.th1‖ ≤ %s := by" % r_(lb["Tm"]))
    T.append("    have h1 : ‖(x.tau : ℂ) * x.th1‖ ≤ %s * (%s + %s) := by" % (r_(G["RTAU"]), r_(gth.TH1M), r_(lb["RTH"])))
    T.append("      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos b0]")
    T.append("      exact mul_le_mul b0' hth1n (norm_nonneg _) (by norm_num)")
    T.append("    have h2 := norm_sub_le (1 : ℂ) ((x.tau : ℂ) * x.th1)")
    T.append("    rw [norm_one] at h2")
    T.append("    have h3 : 1 + %s * (%s + %s) ≤ %s := by norm_num" % (r_(G["RTAU"]), r_(gth.TH1M), r_(lb["RTH"]), r_(lb["Tm"])))
    T.append("    linarith")
    T.append("  have hbhlo : %s ≤ x.bh := by linarith [(abs_le.mp b9).1]" % r_(G["bhlo"]))
    T.append("  have heta := eta_bound eta0 th BH A p.eta x.th1 x.tau bp x.bh %s %s %s %s %s h_lock R_eta0 R_th R_bh (sqrt3_hi.trans (by norm_num)) (by norm_num) hA (by norm_num) hbhlo hBH hTm" % (
        r_(S3HI), r_(AMIN), r_(G["bhlo"]), r_(G["BM"]), r_(lb["Tm"])))
    T.append("  -- the label box")
    tail = "simp only [radG, List.getD_cons_succ, List.getD_cons_zero]; push_cast; norm_num"
    head = "simp only [slot, List.getD_cons_succ, List.getD_cons_zero, Cs_%s]" % kk
    T.append("  have hx : ∀ j, ‖slot x j - toI (Cs_%s.getD j QI.zero)‖ ≤ ((radG.getD j 0 : ℚ) : ℝ) := by" % kk)
    T.append("    intro j")
    T.append("    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j")
    T.append("    · %s; rw [h0c, sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos b0]" % head)
    T.append("      exact b0'.trans (by %s)" % tail)
    T.append("    · %s; rw [norm_real_sub_toI]; push_cast" % head)
    T.append("      exact b1.trans (by %s)" % tail)
    T.append("    · %s" % head)
    T.append("      exact b2.trans (by %s)" % tail)
    T.append("    · %s; rw [h1c]" % head)
    T.append("      exact b3.trans (by %s)" % tail)
    T.append("    · %s" % head)
    T.append("      exact b4.trans (by %s)" % tail)
    T.append("    · %s" % head)
    T.append("      exact b5.trans (by %s)" % tail)
    T.append("    · %s; rw [h1c]" % head)
    T.append("      exact b6.trans (by %s)" % tail)
    T.append("    · %s" % head)
    T.append("      exact b7.trans (by %s)" % tail)
    T.append("    · %s" % head)
    T.append("      exact b8.trans (by %s)" % tail)
    T.append("    · %s; rw [norm_real_sub_toI]; push_cast" % head)
    T.append("      exact b9.trans (by %s)" % tail)
    T.append("    · %s" % head)
    T.append("      exact b10.trans (by %s)" % tail)
    T.append("    · simp [slot, Cs_%s, radG, toI_zero]" % kk)
    tailp = "simp only [radP, List.getD_cons_succ, List.getD_cons_zero]; push_cast; norm_num"
    headp = "simp only [pslot, List.getD_cons_succ, List.getD_cons_zero, Cp_%s]" % kk
    T.append("  have hp : ∀ j, ‖pslot p j - toI (Cp_%s.getD j QI.zero)‖ ≤ ((radP.getD j 0 : ℚ) : ℝ) := by" % kk)
    T.append("    intro j")
    T.append("    rcases j with _ | _ | _ | _ | j")
    T.append("    · %s; rw [norm_real_sub_toI]; push_cast" % headp)
    T.append("      exact p0.trans (by %s)" % tailp)
    T.append("    · %s; rw [h0c, sub_zero]" % headp)
    T.append("      exact p1.trans (by %s)" % tailp)
    T.append("    · %s; rw [h0c, sub_zero]" % headp)
    T.append("      exact p2.trans (by %s)" % tailp)
    T.append("    · %s; rw [h0c, sub_zero]" % headp)
    T.append("      exact heta.trans (by %s)" % tailp)
    T.append("    · simp [pslot, Cp_%s, radP, toI_zero]" % kk)
    T.append("  have hm1 : %s ≤ p.mu2 := by linarith [(abs_le.mp p0).1]" % r_(MU2 - DEL))
    T.append("  have hm2 : p.mu2 ≤ %s := by linarith [(abs_le.mp p0).2]" % r_(MU2 + DEL))
    T.append("  exact close_%s x p hx hp hx_b1 hx_b2 hx_cub hx_Ev hx_EQ hx_L hx_R1 hx_RW hx_R2 hx_comy hnx_l3 hnx_yh b0 hm1 hm2" % kk)
    T.append("")
    return "\n".join(T)


def emit_q1(I, G, labs):
    T = []
    Pcq = qi(I["Pc"])
    T.append("theorem q1 (mu2 mu3 bp : ℝ) (u v l3 P Q X12 X13 X23 th eta0 alpha : ℂ)")
    T.append("    (h_b1 : 1 + (mu2 : ℂ) * u + (mu3 : ℂ) * l3 * v = 0)")
    T.append("    (h_b2 : u ^ 2 * v ^ 2 + (mu2 : ℂ) * v ^ 2 + (mu3 : ℂ) * u ^ 2 = 0)")
    T.append("    (h_cub : 1 + (mu2 : ℂ) * u * P ^ 3 + (mu3 : ℂ) * v * Q ^ 3 = 0)")
    T.append("    (h_d13 : X13 ^ 2 * (v ^ 2 - 1) * (Q ^ 2 - 1) - 3 * v ^ 2 * Q ^ 2 = 0)")
    T.append("    (h_d23 : X23 ^ 2 * (v ^ 2 - u ^ 2) * (Q ^ 2 - P ^ 2) - 3 * u ^ 2 * v ^ 2 * P ^ 2 * Q ^ 2 = 0)")
    T.append("    (h_lk1 : X23 ^ 5 * (v ^ 2 - u ^ 2) ^ 2 - u ^ 2 * X13 ^ 5 * (v ^ 2 - 1) ^ 2 * (1 + (mu3 : ℂ) * Q ^ 5 * v) + (mu3 : ℂ) * v ^ 3 * Q ^ 5 * X12 ^ 5 * (u ^ 2 - 1) ^ 2 - 9 * (bp : ℂ) * u ^ 2 * v ^ 5 * Q ^ 5 = 0)")
    T.append("    (h_row1 : 3 * u ^ 2 * v ^ 2 * th * (bp : ℂ) + th * ((mu2 : ℂ) * (u ^ 2 - 1) * v ^ 2 * X12 ^ 3 + (mu3 : ℂ) * (v ^ 2 - 1) * u ^ 2 * X13 ^ 3) - 3 * u ^ 2 * v ^ 2 = 0)")
    T.append("    (h_roww : th * ((mu3 : ℂ) * (v ^ 2 - u ^ 2) * X23 ^ 3 - (u ^ 2 - 1) * v ^ 2 * X12 ^ 3) - 3 * v ^ 2 + 3 * v ^ 2 * u ^ 3 * P ^ 3 * th * (bp : ℂ) = 0)")
    T.append("    (h_row2 : 3 * P ^ 2 * Q ^ 2 * (eta0 - th * (bp : ℂ) + 1) - th * ((mu2 : ℂ) * (P ^ 2 - 1) * Q ^ 2 * X12 ^ 3 + (mu3 : ℂ) * (Q ^ 2 - 1) * P ^ 2 * X13 ^ 3) = 0)")
    T.append("    (h_comy : P ^ 2 * Q ^ 2 * ((1 + (mu2 : ℂ) + (mu3 : ℂ)) * eta0 - (1 + (mu2 : ℂ) * u ^ 3 * P + (mu3 : ℂ) * v ^ 3 * Q) * th * (bp : ℂ)) + P ^ 2 * Q ^ 2 + (mu2 : ℂ) * Q ^ 2 + (mu3 : ℂ) * P ^ 2 = 0)")
    T.append("    (h_lock : (Real.sqrt 3 : ℂ) * th * (1 + (mu2 : ℂ) * u ^ 3 * P + (mu3 : ℂ) * v ^ 3 * Q) = (alpha ^ 3 - 1) * eta0)")
    T.append("    (hl3 : Complex.normSq l3 = 1) (hmu3 : 0 < mu3) (hbp : 0 < bp)")
    T.append("    (hm : |mu2 - %s| ≤ %s) (hu : ‖u - %s‖ ≤ %s) (hmu3b : |mu3 - %s| ≤ %s) (hv : ‖v - 1‖ ≤ %s) (hs : ‖v ^ 2 - 1‖ ≤ %s)" % (
        r_(MU2), r_(DEL), U, r_(d), r_(MU3), r_(RM["mu3"]), r_(RM["v"]), r_(RS)))
    if BALL.get("QFORM"):
        # second form: q1 takes |Q - 1| <= RQq1 directly (zoom chain: cube_refine then weaken; Q/P chain: Q pinned to v)
        T.append("    (hl3b : ‖l3 - toI %s‖ ≤ %s) (hA : %s ≤ ‖alpha ^ 3 - 1‖) (hPb : ‖P - toI %s‖ ≤ %s)" % (
            qi(L3C), r_(RM["l3"]), r_(AMIN), Pcq, r_(I["RP"])))
        T.append("    (hX12 : ‖X12‖ ≤ %s) (hth : th ≠ 0) (hQ : ‖Q - 1‖ ≤ %s) (hK : ‖v ^ 2 - Q ^ 2‖ * ‖X13‖ ^ 3 ≤ %s) : False := by" % (
            r_(I["R12"]), r_(I["RQ"]), r_(I["K"])))
        T.append("  have h3c : ‖(3 : ℂ)‖ = 3 := by norm_num")
    else:
        T.append("    (hl3b : ‖l3 - toI %s‖ ≤ %s) (hA : %s ≤ ‖alpha ^ 3 - 1‖) (hPb : ‖P - toI %s‖ ≤ %s) (hQ3 : ‖Q ^ 3 - 1‖ ≤ %s)" % (
            qi(L3C), r_(RM["l3"]), r_(AMIN), Pcq, r_(I["RP"]), r_(I["EQ3"])))
        T.append("    (hX12 : ‖X12‖ ≤ %s) (hth : th ≠ 0) (hq : ‖Q - 1‖ ≤ %s) (hK : ‖v ^ 2 - Q ^ 2‖ * ‖X13‖ ^ 3 ≤ %s) : False := by" % (
            r_(I["R12"]), r_(I["R1Q"]), r_(I["K"])))
        T.append("  have h3c : ‖(3 : ℂ)‖ = 3 := by norm_num")
        T.append("  have hQ : ‖Q - 1‖ ≤ %s := by" % r_(I["RQ"]))
        T.append("    have h := cube_refine wE_rel Q 1 %s %s %s (by simp) (by norm_num) (by norm_num) hq (by norm_num) (by rw [one_pow]; exact hQ3)" % (
            r_(S3LO), r_(I["R1Q"]), r_(I["EQ3"])))
        T.append("    exact h.trans (by norm_num)")
    T.append("  have hucn : ‖%s‖ = %s := by rw [norm_toI_pyth _ (%s) (by norm_num) (by norm_num)]; norm_num" % (U, r_(T0), q(T0)))
    T.append("  have hun : %s ≤ ‖u‖ := by have h := sub_r_le_norm u _ _ hu; rw [hucn] at h; linarith" % r_(I["ulo"]))
    T.append("  have huu : ‖u‖ ≤ %s := by have h := norm_le_add_r u _ _ hu; rw [hucn] at h; linarith" % r_(I["uhi"]))
    T.append("  have hvn : %s ≤ ‖v‖ := by have h := sub_r_le_norm v 1 _ hv; rw [norm_one] at h; linarith" % r_(I["vlo"]))
    T.append("  have hvu : ‖v‖ ≤ %s := by have h := norm_le_add_r v 1 _ hv; rw [norm_one] at h; linarith" % r_(I["vhi"]))
    T.append("  have hQn : %s ≤ ‖Q‖ := by have h := sub_r_le_norm Q 1 _ hQ; rw [norm_one] at h; linarith" % r_(G["Qlo"]))
    T.append("  have hQu : ‖Q‖ ≤ %s := by have h := norm_le_add_r Q 1 _ hQ; rw [norm_one] at h; linarith" % r_(G["Qhi"]))
    T.append("  have hPcn : ‖toI %s‖ = %s := by rw [norm_toI_pyth _ (%s) (by norm_num) (by norm_num)]; norm_num" % (Pcq, r_(1 / T0), q(1 / T0)))
    T.append("  have hPu : ‖P‖ ≤ %s := by have h := norm_le_add_r P _ _ hPb; rw [hPcn] at h; linarith" % r_(I["Phi"]))
    T.append("  have hm2hi : |mu2| ≤ %s := by rw [abs_le]; constructor <;> linarith [(abs_le.mp hm).1, (abs_le.mp hm).2]" % r_(I["mu2hi"]))
    T.append("  have hm3a : |mu3| ≤ %s := by rw [abs_le]; constructor <;> linarith [(abs_le.mp hmu3b).1, (abs_le.mp hmu3b).2]" % r_(I["mu3hi"]))
    T.append("  have hq2 : ‖Q ^ 2 - 1‖ ≤ %s := by" % r_(G["Rq"]))
    T.append("    have h := sq_dist Q 1 _ hQ; rw [norm_one, one_pow] at h; exact h.trans (by norm_num)")
    T.append("  -- X23 from d23")
    T.append("  have hv2u2 : %s ≤ ‖v ^ 2 - u ^ 2‖ := by" % r_(G["v2u2"]))
    T.append("    have h1 := sq_dist u (%s) _ hu" % U)
    T.append("    rw [hucn] at h1")
    T.append("    have hc : ‖(1 : ℂ) - (%s) ^ 2‖ = %s := by" % (U, r_(1 + T0 ** 2)))
    T.append("      rw [show (1 : ℂ) - (%s) ^ 2 = ((%s : ℝ) : ℂ) by apply Complex.ext <;> simp [toI, sq, Complex.mul_re, Complex.mul_im] <;> norm_num]" % (U, r_(1 + T0 ** 2)))
    T.append("      rw [Complex.norm_real, Real.norm_eq_abs]; norm_num")
    T.append("    have e : (1 : ℂ) - (%s) ^ 2 = (v ^ 2 - u ^ 2) - (v ^ 2 - 1) + (u ^ 2 - (%s) ^ 2) := by ring" % (U, U))
    T.append("    have h2 : ‖(1 : ℂ) - (%s) ^ 2‖ ≤ ‖v ^ 2 - u ^ 2‖ + ‖v ^ 2 - 1‖ + ‖u ^ 2 - (%s) ^ 2‖ := by" % (U, U))
    T.append("      rw [e]")
    T.append("      calc _ ≤ ‖(v ^ 2 - u ^ 2) - (v ^ 2 - 1)‖ + ‖u ^ 2 - (%s) ^ 2‖ := norm_add_le _ _" % U)
    T.append("        _ ≤ _ := by linarith [norm_sub_le (v ^ 2 - u ^ 2) (v ^ 2 - 1)]")
    T.append("    rw [hc] at h2")
    T.append("    have h3 : %s ≤ %s - %s - %s * (2 * %s + %s) := by norm_num" % (r_(G["v2u2"]), r_(1 + T0 ** 2), r_(RS), r_(d), r_(T0), r_(d)))
    T.append("    linarith")
    T.append("  have hQ2P2 : %s ≤ ‖Q ^ 2 - P ^ 2‖ := by" % r_(G["Q2P2"]))
    T.append("    have h1 := sq_dist P (toI %s) _ hPb" % Pcq)
    T.append("    rw [hPcn] at h1")
    T.append("    have hc : ((%s : ℚ) : ℝ) ≤ ‖(1 : ℂ) - (toI %s) ^ 2‖ := by" % (q(G["omPc2lo"]), Pcq))
    T.append("      rw [show (1 : ℂ) - (toI %s) ^ 2 = toI %s by apply Complex.ext <;> simp [toI, sq, Complex.mul_re, Complex.mul_im] <;> norm_num]" % (Pcq, qi(G["omPc2"])))
    T.append("      exact modLower_one _ _ (by norm_num) (by norm_num)")
    T.append("    have e : (1 : ℂ) - (toI %s) ^ 2 = (Q ^ 2 - P ^ 2) - (Q ^ 2 - 1) + (P ^ 2 - (toI %s) ^ 2) := by ring" % (Pcq, Pcq))
    T.append("    have h2 : ‖(1 : ℂ) - (toI %s) ^ 2‖ ≤ ‖Q ^ 2 - P ^ 2‖ + ‖Q ^ 2 - 1‖ + ‖P ^ 2 - (toI %s) ^ 2‖ := by" % (Pcq, Pcq))
    T.append("      rw [e]")
    T.append("      calc _ ≤ ‖(Q ^ 2 - P ^ 2) - (Q ^ 2 - 1)‖ + ‖P ^ 2 - (toI %s) ^ 2‖ := norm_add_le _ _" % Pcq)
    T.append("        _ ≤ _ := by linarith [norm_sub_le (Q ^ 2 - P ^ 2) (Q ^ 2 - 1)]")
    T.append("    push_cast at hc")
    T.append("    have h3 : %s ≤ %s - %s - %s * (2 * %s + %s) := by norm_num" % (r_(G["Q2P2"]), r_(G["omPc2lo"]), r_(G["Rq"]), r_(I["RP"]), r_(1 / T0), r_(I["RP"])))
    T.append("    linarith")
    T.append("  have hX23 : ‖X23‖ ≤ %s := by" % r_(G["R23"]))
    T.append("    have hd : X23 ^ 2 * ((v ^ 2 - u ^ 2) * (Q ^ 2 - P ^ 2)) = 3 * u ^ 2 * v ^ 2 * P ^ 2 * Q ^ 2 := by linear_combination h_d23")
    T.append("    have hA2 : %s * %s ≤ ‖(v ^ 2 - u ^ 2) * (Q ^ 2 - P ^ 2)‖ := by rw [norm_mul]; exact mul_le_mul hv2u2 hQ2P2 (by norm_num) (norm_nonneg _)" % (r_(G["v2u2"]), r_(G["Q2P2"])))
    T.append("    have hB2 : ‖3 * u ^ 2 * v ^ 2 * P ^ 2 * Q ^ 2‖ ≤ 3 * %s ^ 2 * %s ^ 2 * %s ^ 2 * %s ^ 2 := by" % (r_(I["uhi"]), r_(I["vhi"]), r_(I["Phi"]), r_(G["Qhi"])))
    T.append("      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow, h3c]")
    T.append("      have a1 := pow_le_pow_left₀ (norm_nonneg u) huu 2")
    T.append("      have a2 := pow_le_pow_left₀ (norm_nonneg v) hvu 2")
    T.append("      have a3 := pow_le_pow_left₀ (norm_nonneg P) hPu 2")
    T.append("      have a4 := pow_le_pow_left₀ (norm_nonneg Q) hQu 2")
    T.append("      have h5 := mul_le_mul (mul_le_mul (mul_le_mul a1 a2 (by positivity) (by positivity)) a3 (by positivity) (by positivity)) a4 (by positivity) (by positivity)")
    T.append("      nlinarith [h5]")
    T.append("    exact x_from_d X23 _ _ (%s * %s) (3 * %s ^ 2 * %s ^ 2 * %s ^ 2 * %s ^ 2) %s hd (by norm_num) hA2 hB2 (by norm_num) (by norm_num)" % (
        r_(G["v2u2"]), r_(G["Q2P2"]), r_(I["uhi"]), r_(I["vhi"]), r_(I["Phi"]), r_(G["Qhi"]), r_(G["R23"])))
    T.append("  -- blow-up")
    T.append("  have hX0 : X13 ≠ 0 := by")
    T.append("    intro h0")
    T.append("    rw [h0] at h_d13")
    T.append("    have h2 : v ^ 2 * Q ^ 2 = 0 := by linear_combination -(1 / 3 : ℂ) * h_d13")
    T.append("    have h3 : ‖v‖ ^ 2 * ‖Q‖ ^ 2 = 0 := by rw [← norm_pow, ← norm_pow, ← norm_mul, h2, norm_zero]")
    T.append("    have hv0 : 0 < ‖v‖ := by linarith")
    T.append("    have hQ0 : 0 < ‖Q‖ := by linarith")
    T.append("    have h4 : 0 < ‖v‖ ^ 2 * ‖Q‖ ^ 2 := by positivity")
    T.append("    linarith")
    T.append("  obtain ⟨tau, bh, yh, a, th1, eta, htp, htX, hyhn, hbh0, R_th, R_a, R_bh, R_eta0, R_X⟩ := blowup_exists bp hbp v X13 th eta0 hX0")
    T.append("  have htsq := tau_sq v Q X13 tau htX htp h_d13")
    c3m2 = r_(3 * G["m"] ** 2)
    T.append("  have hm2' : %s ≤ 3 * ‖v‖ ^ 2 * ‖Q‖ ^ 2 := by" % c3m2)
    T.append("    have a1 := pow_le_pow_left₀ (by norm_num) hvn 2")
    T.append("    have a2 := pow_le_pow_left₀ (by norm_num) hQn 2")
    T.append("    have h5 := mul_le_mul a1 a2 (by positivity) (by positivity)")
    T.append("    nlinarith [h5]")
    T.append("  have hsq : ‖v ^ 2 - 1‖ * ‖Q ^ 2 - 1‖ ≤ %s * %s := mul_le_mul hs hq2 (norm_nonneg _) (by norm_num)" % (r_(RS), r_(G["Rq"])))
    T.append("  have htau : tau ≤ %s := by" % r_(G["RTAU"]))
    T.append("    have h1 : tau ^ 2 * %s ≤ %s * %s := by" % (c3m2, r_(RS), r_(G["Rq"])))
    T.append("      calc tau ^ 2 * %s ≤ tau ^ 2 * (3 * ‖v‖ ^ 2 * ‖Q‖ ^ 2) := mul_le_mul_of_nonneg_left hm2' (by positivity)" % c3m2)
    T.append("        _ = ‖v ^ 2 - 1‖ * ‖Q ^ 2 - 1‖ := htsq")
    T.append("        _ ≤ _ := hsq")
    T.append("    have h2 : tau ^ 2 ≤ (%s) ^ 2 := by" % r_(G["RTAU"]))
    T.append("      have h3 : %s * %s ≤ (%s) ^ 2 * %s := by norm_num" % (r_(RS), r_(G["Rq"]), r_(G["RTAU"]), c3m2))
    T.append("      exact le_of_mul_le_mul_right (h1.trans h3) (by norm_num)")
    T.append("    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h2")
    T.append("  have hX13n : ‖X13‖ = 1 / tau := by rw [eq_div_iff htp.ne', mul_comm]; exact htX")
    T.append("  have hvq : ‖v ^ 2 - Q ^ 2‖ ≤ %s * tau ^ 3 := by" % r_(I["K"]))
    T.append("    rw [hX13n] at hK")
    T.append("    have h1 : ‖v ^ 2 - Q ^ 2‖ = ‖v ^ 2 - Q ^ 2‖ * (1 / tau) ^ 3 * tau ^ 3 := by")
    T.append("      rw [mul_assoc, ← mul_pow, one_div_mul_cancel htp.ne', one_pow, mul_one]")
    T.append("    rw [h1]")
    T.append("    exact mul_le_mul_of_nonneg_right hK (pow_nonneg htp.le 3)")
    T.append("  have hprod : 3 * (%s) ^ 2 * tau ^ 2 ≤ ‖v ^ 2 - 1‖ * ‖Q ^ 2 - 1‖ := by" % r_(G["m"]))
    T.append("    rw [← htsq]")
    T.append("    have e : 3 * (%s) ^ 2 = %s := by norm_num" % (r_(G["m"]), c3m2))
    T.append("    rw [e]")
    T.append("    calc %s * tau ^ 2 = tau ^ 2 * %s := mul_comm _ _" % (c3m2, c3m2))
    T.append("      _ ≤ tau ^ 2 * (3 * ‖v‖ ^ 2 * ‖Q‖ ^ 2) := mul_le_mul_of_nonneg_left hm2' (sq_nonneg tau)")
    T.append("  have hs2 : ‖v ^ 2 - 1‖ ≤ ‖Q ^ 2 - 1‖ + %s * tau ^ 3 := by" % r_(I["K"]))
    T.append("    have e : v ^ 2 - 1 = (Q ^ 2 - 1) + (v ^ 2 - Q ^ 2) := by ring")
    T.append("    rw [e]; exact (norm_add_le _ _).trans (by linarith [hvq])")
    T.append("  have hcK : (%s + %s * tau ^ 2) * %s ≤ 3 * (%s) ^ 2 := by" % (r_(G["cq"]), r_(I["K"]), r_(G["cq"]), r_(G["m"])))
    T.append("    have h1 : tau ^ 2 ≤ (%s) ^ 2 := pow_le_pow_left₀ htp.le htau 2" % r_(G["RTAU"]))
    T.append("    have h2 : (%s + %s * (%s) ^ 2) * %s ≤ 3 * (%s) ^ 2 := by norm_num" % (r_(G["cq"]), r_(I["K"]), r_(G["RTAU"]), r_(G["cq"]), r_(G["m"])))
    T.append("    nlinarith [h1, h2]")
    T.append("  have hql := q_lower _ _ tau %s %s %s (norm_nonneg _) (norm_nonneg _) htp (by norm_num) (by norm_num) hprod hs2 hcK" % (r_(I["K"]), r_(G["m"]), r_(G["cq"])))
    T.append("  -- a")
    T.append("  have hasq := a_sq v Q X13 a R_a h_d13")
    T.append("  have hae : (a ^ 2 - 3 * v ^ 2 * Q ^ 2) * (Q ^ 2 - 1) = 3 * v ^ 2 * Q ^ 2 * (v ^ 2 - Q ^ 2) := by linear_combination hasq")
    T.append("  have ha1 : ‖a ^ 2 - 3 * v ^ 2 * Q ^ 2‖ ≤ %s := by" % r_(G["EA2P"]))
    T.append("    have h1 : ‖a ^ 2 - 3 * v ^ 2 * Q ^ 2‖ * ‖Q ^ 2 - 1‖ ≤ 3 * (%s) ^ 2 * (%s * tau ^ 3) := by" % (r_(G["M"]), r_(I["K"])))
    T.append("      rw [← norm_mul, hae, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, h3c]")
    T.append("      have hM : ‖v‖ ^ 2 * ‖Q‖ ^ 2 ≤ (%s) ^ 2 := by" % r_(G["M"]))
    T.append("        have h5 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg v) hvu 2) (pow_le_pow_left₀ (norm_nonneg Q) hQu 2) (by positivity) (by positivity)")
    T.append("        have e2 : (%s) ^ 2 = %s ^ 2 * %s ^ 2 := by norm_num" % (r_(G["M"]), r_(I["vhi"]), r_(G["Qhi"])))
    T.append("        rw [e2]; exact h5")
    T.append("      have h6 := mul_le_mul (mul_le_mul_of_nonneg_left hM (by norm_num : (0 : ℝ) ≤ 3)) hvq (norm_nonneg _) (by positivity)")
    T.append("      nlinarith [h6]")
    T.append("    have h2 : %s * tau ≤ ‖Q ^ 2 - 1‖ := hql" % r_(G["cq"]))
    T.append("    have h3 : ‖a ^ 2 - 3 * v ^ 2 * Q ^ 2‖ * (%s * tau) ≤ 3 * (%s) ^ 2 * (%s * tau ^ 3) :=" % (r_(G["cq"]), r_(G["M"]), r_(I["K"])))
    T.append("      (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans h1")
    T.append("    have h4 : ‖a ^ 2 - 3 * v ^ 2 * Q ^ 2‖ * %s ≤ 3 * (%s) ^ 2 * %s * tau ^ 2 := by" % (r_(G["cq"]), r_(G["M"]), r_(I["K"])))
    T.append("      have e : ‖a ^ 2 - 3 * v ^ 2 * Q ^ 2‖ * (%s * tau) = (‖a ^ 2 - 3 * v ^ 2 * Q ^ 2‖ * %s) * tau := by ring" % (r_(G["cq"]), r_(G["cq"])))
    T.append("      have e2 : 3 * (%s) ^ 2 * (%s * tau ^ 3) = (3 * (%s) ^ 2 * %s * tau ^ 2) * tau := by ring" % (r_(G["M"]), r_(I["K"]), r_(G["M"]), r_(I["K"])))
    T.append("      rw [e, e2] at h3")
    T.append("      exact le_of_mul_le_mul_right h3 htp")
    T.append("    have h5 : 3 * (%s) ^ 2 * %s * tau ^ 2 ≤ 3 * (%s) ^ 2 * %s * (%s) ^ 2 :=" % (r_(G["M"]), r_(I["K"]), r_(G["M"]), r_(I["K"]), r_(G["RTAU"])))
    T.append("      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ htp.le htau 2) (by norm_num)")
    T.append("    have h6 : ‖a ^ 2 - 3 * v ^ 2 * Q ^ 2‖ ≤ 3 * (%s) ^ 2 * %s * (%s) ^ 2 / %s := by" % (r_(G["M"]), r_(I["K"]), r_(G["RTAU"]), r_(G["cq"])))
    T.append("      rw [le_div_iff₀ (by norm_num)]; linarith")
    T.append("    exact h6.trans (by norm_num)")
    DVQ = G["DVQ"]
    T.append("  have h1c : toI ⟨(1 : ℚ), (0 : ℚ)⟩ = 1 := by apply Complex.ext <;> simp [toI]")
    T.append("  have h0c : toI ⟨(0 : ℚ), (0 : ℚ)⟩ = 0 := by apply Complex.ext <;> simp [toI]")
    T.append("  have hz_v : ‖v - toI ⟨(1 : ℚ), (0 : ℚ)⟩‖ ≤ ((%s : ℚ) : ℝ) := by rw [h1c]; push_cast; linarith [hv]" % q(RM["v"]))
    T.append("  have hz_Q : ‖Q - toI ⟨(1 : ℚ), (0 : ℚ)⟩‖ ≤ ((%s : ℚ) : ℝ) := by rw [h1c]; push_cast; linarith [hQ]" % q(RM["Q"]))
    T.append("  have hVQ := %sddmVQ v Q %s %s %s ⟨(0 : ℚ), (0 : ℚ)⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) hz_v hz_Q" % (
        DP, lit_qi([(Fr(1), Fr(0)), (Fr(1), Fr(0))]), lit_qi(G["gVQ"]), lit_q(G["mgVQ"])))
    T.append("  have hBVQ : (%sddmBVQ %s : ℚ) ≤ %s := by decide +kernel" % (DP, lit_q(G["mgVQ"]), q(G["BVQ"])))
    VQz = lean_expr(DVQ.F, DVQ.z, ["v", "Q"])
    T.append("  have hVQ' : ‖v ^ 2 * Q ^ 2 - 1‖ ≤ %s := by" % r_(G["BVQ"]))
    T.append("    have e : v ^ 2 * Q ^ 2 - 1 = %s - toI ⟨(0 : ℚ), (0 : ℚ)⟩ := by rw [h0c]; ring" % VQz)
    T.append("    rw [e]; refine (hVQ.trans (Rat.cast_le.mpr hBVQ)).trans ?_; push_cast; norm_num")
    S3 = r_(S3A)
    T.append("  have ha2 : ‖a ^ 2 - ((%s : ℝ) : ℂ) ^ 2‖ ≤ %s := by" % (S3, r_(G["EA2"])))
    T.append("    have e : a ^ 2 - ((%s : ℝ) : ℂ) ^ 2 = (a ^ 2 - 3 * v ^ 2 * Q ^ 2) + 3 * (v ^ 2 * Q ^ 2 - 1) + ((3 - %s ^ 2 : ℝ) : ℂ) := by push_cast; ring" % (S3, S3))
    T.append("    rw [e]")
    T.append("    have h1 : ‖(3 : ℂ) * (v ^ 2 * Q ^ 2 - 1)‖ ≤ 3 * %s := by rw [norm_mul, h3c]; linarith [hVQ']" % r_(G["BVQ"]))
    T.append("    have h2 : ‖((3 - %s ^ 2 : ℝ) : ℂ)‖ = |3 - %s ^ 2| := by rw [Complex.norm_real, Real.norm_eq_abs]" % (S3, S3))
    T.append("    have h4 : |(3 : ℝ) - %s ^ 2| = 3 - %s ^ 2 := abs_of_nonneg (by norm_num)" % (S3, S3))
    T.append("    have h5 := norm_add_le ((a ^ 2 - 3 * v ^ 2 * Q ^ 2) + 3 * (v ^ 2 * Q ^ 2 - 1)) ((3 - %s ^ 2 : ℝ) : ℂ)" % S3)
    T.append("    have h6 := norm_add_le (a ^ 2 - 3 * v ^ 2 * Q ^ 2) (3 * (v ^ 2 * Q ^ 2 - 1))")
    T.append("    have h7 : %s + 3 * %s + (3 - %s ^ 2) ≤ %s := by norm_num" % (r_(G["EA2P"]), r_(G["BVQ"]), S3, r_(G["EA2"])))
    T.append("    linarith")
    T.append("  have hs3n : ‖((%s : ℝ) : ℂ)‖ = %s := by rw [Complex.norm_real, Real.norm_eq_abs]; norm_num" % (S3, S3))
    T.append("  -- blown-up rows")
    T.append("  have hBR : rEv %s %s = 0 ∧ rEQ %s %s = 0 ∧ rL %s %s = 0 ∧ rR1 %s %s = 0 ∧ rRW %s %s = 0 ∧ rR2 %s %s = 0 ∧ rcomy %s %s = 0 :=" % ((XS, PS) * 7))
    T.append("    blowup_rows mu2 mu3 bp tau bh u v l3 P Q X12 X13 X23 th eta0 yh a th1 eta h_d13 h_lk1 h_row1 h_roww h_row2 h_comy R_th R_a R_bh R_eta0 R_X")
    T.append("  obtain ⟨hEv, hEQ, hL, hR1, hRW, hR2, hcomy⟩ := hBR")
    T.append("  have hLs := L_split %s %s hL" % (XS, PS))
    T.append("  try simp only at hLs")
    T.append("  have hu0 : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hun; norm_num at hun")
    T.append("  have hv0 : v ≠ 0 := by intro h0; rw [h0, norm_zero] at hvn; norm_num at hvn")
    T.append("  have hQ0 : Q ≠ 0 := by intro h0; rw [h0, norm_zero] at hQn; norm_num at hQn")
    T.append("  have hD1 : %s ≠ 0 :=" % DEN)
    T.append("    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu0)) (pow_ne_zero 5 hv0)) (pow_ne_zero 5 hQ0)")
    T.append("  have hD2 : (9 * v ^ 5 * Q ^ 5 : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 5 hv0)) (pow_ne_zero 5 hQ0)")
    T.append("  have hn : %s / %s * %s = %s := div_mul_cancel₀ _ hD1" % (NUM, DEN, DEN, NUM))
    T.append("  have hEq : yh ^ 3 * ((bh : ℂ) - (tau : ℂ) ^ 3 * (%s / %s)) = %s := by" % (NUM, DEN, K0E))
    T.append("    rw [eq_div_iff hD2]")
    T.append("    apply mul_right_cancel₀ (pow_ne_zero 2 hu0)")
    T.append("    linear_combination hLs + (-(yh ^ 3) * (tau : ℂ) ^ 3) * hn")
    T.append("  -- the NF majorant, K0 and the bhat / yhat bounds")
    DNF = G["DNF"]
    T.append("  have hz_mu3 : ‖(mu3 : ℂ) - toI ⟨%s, (0 : ℚ)⟩‖ ≤ ((%s : ℚ) : ℝ) := by rw [norm_real_sub_toI]; push_cast; linarith [hmu3b]" % (q(MU3), q(RM["mu3"])))
    T.append("  have hNF := %sddmNF mu3 Q v %s %s %s ⟨(0 : ℚ), (0 : ℚ)⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) hz_mu3 hz_Q hz_v" % (
        DP, lit_qi([(MU3, Fr(0)), (Fr(1), Fr(0)), (Fr(1), Fr(0))]), lit_qi(G["gNF"]), lit_q(G["mgNF"])))
    T.append("  have hBNF : (%sddmBNF %s : ℚ) ≤ %s := by decide +kernel" % (DP, lit_q(G["mgNF"]), q(G["BNF"])))
    NFz = lean_expr(DNF.F, DNF.z, ["(mu3 : ℂ)", "Q", "v"])
    NFL = "((%s : ℝ) : ℂ) + ((%s : ℝ) : ℂ) * (mu3 : ℂ) * Q ^ 5 * v - ((%s : ℝ) : ℂ) * v ^ 3 * Q ^ 3" % (NFA, NFA, NFB)
    T.append("  have hNF' : ‖%s‖ ≤ ((%s : ℚ) : ℝ) := by" % (NFL, q(G["BNF"])))
    T.append("    have e : %s = %s - toI ⟨(0 : ℚ), (0 : ℚ)⟩ := by rw [h0c]; push_cast; ring" % (NFL, NFz))
    T.append("    rw [e]; exact hNF.trans (Rat.cast_le.mpr hBNF)")
    T.append("  have hvlo : %s ≤ ‖v‖ := by linarith" % r_(G["LO"]))
    T.append("  have hQlo : %s ≤ ‖Q‖ := by linarith" % r_(G["LO"]))
    T.append("  have hF : ‖(1 + (mu3 : ℂ) * Q ^ 5 * v) / (3 * v ^ 3 * Q ^ 3)‖ ≤ %s := by" % r_(G["FM"]))
    T.append("    rw [norm_div]")
    T.append("    have hn1 : ‖(1 : ℂ) + (mu3 : ℂ) * Q ^ 5 * v‖ ≤ 1 + %s * %s ^ 5 * %s := by" % (r_(I["mu3hi"]), r_(G["Qhi"]), r_(I["vhi"])))
    T.append("      have h1 : ‖(mu3 : ℂ) * Q ^ 5 * v‖ ≤ %s * %s ^ 5 * %s := by" % (r_(I["mu3hi"]), r_(G["Qhi"]), r_(I["vhi"])))
    T.append("        rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]")
    T.append("        exact mul_le_mul (mul_le_mul hm3a (pow_le_pow_left₀ (norm_nonneg Q) hQu 5) (by positivity) (by norm_num)) hvu (norm_nonneg _) (by norm_num)")
    T.append("      have h2 := norm_add_le (1 : ℂ) ((mu3 : ℂ) * Q ^ 5 * v)")
    T.append("      rw [norm_one] at h2; linarith")
    T.append("    have hd : 3 * (%s) ^ 6 ≤ ‖(3 : ℂ) * v ^ 3 * Q ^ 3‖ := by" % r_(G["LO"]))
    T.append("      rw [norm_mul, norm_mul, norm_pow, norm_pow, h3c]")
    T.append("      have h5 := mul_le_mul (pow_le_pow_left₀ (by norm_num) hvlo 3) (pow_le_pow_left₀ (by norm_num) hQlo 3) (by positivity) (by positivity)")
    T.append("      nlinarith [h5]")
    T.append("    calc _ ≤ (1 + %s * %s ^ 5 * %s) / ‖(3 : ℂ) * v ^ 3 * Q ^ 3‖ := div_le_div_of_nonneg_right hn1 (norm_nonneg _)" % (
        r_(I["mu3hi"]), r_(G["Qhi"]), r_(I["vhi"])))
    T.append("      _ ≤ (1 + %s * %s ^ 5 * %s) / (3 * (%s) ^ 6) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd" % (
        r_(I["mu3hi"]), r_(G["Qhi"]), r_(I["vhi"]), r_(G["LO"])))
    T.append("      _ ≤ _ := by norm_num")
    T.append("  have hK0 := k0_bound_g a v Q mu3 (%s : ℝ) (%s : ℝ) %s %s ((%s : ℚ) : ℝ) %s (by norm_num) (by norm_num) hvlo hQlo ha1 hNF' hF" % (
        NFA, NFB, r_(G["LO"]), r_(G["EA2P"]), q(G["BNF"]), r_(G["FM"])))
    T.append("  rw [show (%s : ℝ) / (3 * (%s : ℝ)) = %s by norm_num] at hK0" % (NFB, NFA, r_(BH0)))
    T.append("  have hK0' : ‖%s + ((%s : ℝ) : ℂ)‖ ≤ %s := by" % (K0E, r_(BH0)[1:-5], r_(G["EK0"])))
    T.append("    refine hK0.trans ?_; push_cast; norm_num")
    T.append("  have hRp : ‖%s / %s‖ ≤ %s := by" % (NUM, DEN, r_(G["RPM"])))
    T.append("    rw [norm_div]")
    T.append("    have hnum : ‖%s‖ ≤ %s := by" % (NUM, r_(G["RLM"])))
    T.append("      have hvu2 : ‖v ^ 2 - u ^ 2‖ ≤ %s ^ 2 + %s ^ 2 := by" % (r_(I["vhi"]), r_(I["uhi"])))
    T.append("        refine (norm_sub_le _ _).trans ?_; rw [norm_pow, norm_pow]")
    T.append("        exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hvu 2) (pow_le_pow_left₀ (norm_nonneg _) huu 2)")
    T.append("      have hu21 : ‖u ^ 2 - 1‖ ≤ %s ^ 2 + 1 := by" % r_(I["uhi"]))
    T.append("        refine (norm_sub_le _ _).trans ?_; rw [norm_pow, norm_one]")
    T.append("        linarith [pow_le_pow_left₀ (norm_nonneg u) huu 2]")
    T.append("      have t1 : ‖X23 ^ 5 * (v ^ 2 - u ^ 2) ^ 2‖ ≤ %s ^ 5 * (%s ^ 2 + %s ^ 2) ^ 2 := by" % (r_(G["R23"]), r_(I["vhi"]), r_(I["uhi"])))
    T.append("        rw [norm_mul, norm_pow, norm_pow]")
    T.append("        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hX23 5) (pow_le_pow_left₀ (norm_nonneg _) hvu2 2) (by positivity) (by positivity)")
    T.append("      have t2 : ‖(mu3 : ℂ) * v ^ 3 * Q ^ 5 * X12 ^ 5 * (u ^ 2 - 1) ^ 2‖ ≤ %s * %s ^ 3 * %s ^ 5 * %s ^ 5 * (%s ^ 2 + 1) ^ 2 := by" % (
        r_(I["mu3hi"]), r_(I["vhi"]), r_(G["Qhi"]), r_(I["R12"]), r_(I["uhi"])))
    T.append("        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs]")
    T.append("        have a1 := pow_le_pow_left₀ (norm_nonneg v) hvu 3")
    T.append("        have a2 := pow_le_pow_left₀ (norm_nonneg Q) hQu 5")
    T.append("        have a3 := pow_le_pow_left₀ (norm_nonneg X12) hX12 5")
    T.append("        have a4 := pow_le_pow_left₀ (norm_nonneg _) hu21 2")
    T.append("        exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul hm3a a1 (by positivity) (by norm_num)) a2 (by positivity) (by positivity)) a3 (by positivity) (by positivity)) a4 (by positivity) (by positivity)")
    T.append("      have h4 := norm_add_le (X23 ^ 5 * (v ^ 2 - u ^ 2) ^ 2) ((mu3 : ℂ) * v ^ 3 * Q ^ 5 * X12 ^ 5 * (u ^ 2 - 1) ^ 2)")
    T.append("      have h5 : %s ^ 5 * (%s ^ 2 + %s ^ 2) ^ 2 + %s * %s ^ 3 * %s ^ 5 * %s ^ 5 * (%s ^ 2 + 1) ^ 2 ≤ %s := by norm_num" % (
        r_(G["R23"]), r_(I["vhi"]), r_(I["uhi"]), r_(I["mu3hi"]), r_(I["vhi"]), r_(G["Qhi"]), r_(I["R12"]), r_(I["uhi"]), r_(G["RLM"])))
    T.append("      linarith")
    T.append("    have hden : 9 * (%s) ^ 2 * (%s) ^ 10 ≤ ‖%s‖ := by" % (r_(I["ulo"]), r_(G["LO"]), DEN))
    T.append("      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]")
    T.append("      have h9 : ‖(9 : ℂ)‖ = 9 := by norm_num")
    T.append("      rw [h9]")
    T.append("      have a1 := pow_le_pow_left₀ (by norm_num) hun 2")
    T.append("      have a2 := pow_le_pow_left₀ (by norm_num) hvlo 5")
    T.append("      have a3 := pow_le_pow_left₀ (by norm_num) hQlo 5")
    T.append("      have h5 := mul_le_mul (mul_le_mul a1 a2 (by positivity) (by positivity)) a3 (by positivity) (by positivity)")
    T.append("      nlinarith [h5]")
    T.append("    calc _ ≤ %s / ‖%s‖ := div_le_div_of_nonneg_right hnum (norm_nonneg _)" % (r_(G["RLM"]), DEN))
    T.append("      _ ≤ %s / (9 * (%s) ^ 2 * (%s) ^ 10) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden" % (r_(G["RLM"]), r_(I["ulo"]), r_(G["LO"])))
    T.append("      _ ≤ _ := by norm_num")
    T.append("  have hyh1 : ‖yh‖ = 1 := by rw [Complex.norm_def, hyhn, Real.sqrt_one]")
    T.append("  obtain ⟨hbhb, hyh3⟩ := bhyh bh tau %s %s %s %s yh _ _ hyh1 hbh0 htp.le htau hEq hK0' hRp (by norm_num)" % (
        r_(BH0), r_(G["EK0"]), r_(G["RPM"]), r_(G["RTAU"])))
    T.append("  have hRBH : |bh - %s| ≤ %s := hbhb.trans (by norm_num)" % (r_(BH0), r_(G["RBH"])))
    T.append("  have hy3 : ‖(-yh) ^ 3 - (1 : ℂ) ^ 3‖ ≤ %s := by" % r_(G["EY3"]))
    T.append("    rw [show (-yh) ^ 3 - (1 : ℂ) ^ 3 = -(yh ^ 3 + 1) by ring, norm_neg]")
    T.append("    exact hyh3.trans (by norm_num)")
    T.append("  -- labels")
    T.append("  have hBH : ‖1 + (mu2 : ℂ) * u ^ 3 * P + (mu3 : ℂ) * v ^ 3 * Q‖ ≤ %s :=" % r_(G["BM"]))
    T.append("    (bh_bound mu2 mu3 u v P Q %s %s %s %s %s %s hm2hi hm3a huu hvu hPu hQu).trans (by norm_num)" % (
        r_(I["mu2hi"]), r_(I["mu3hi"]), r_(I["uhi"]), r_(I["vhi"]), r_(I["Phi"]), r_(G["Qhi"])))
    T.append("  have hrb1 : rb1 %s %s = 0 := h_b1" % (XS, PS))
    T.append("  have hrb2 : rb2 %s %s = 0 := h_b2" % (XS, PS))
    T.append("  have hrcub : rcub %s %s = 0 := h_cub" % (XS, PS))
    S3c = "((%s : ℝ) : ℂ)" % S3
    T.append("  rcases sq_loc a %s %s %s (by norm_num) hs3n ha2 with ha | ha" % (S3c, S3, r_(G["EA2"])))
    for asg in (1, -1):
        T.append("  · -- a ~ %s sqrt3" % ("+" if asg > 0 else "-"))
        if asg == 1:
            T.append("    have hab : ‖a - %s‖ ≤ %s := (sq_refine a _ %s (%s / %s) %s hs3n ha (by norm_num) ha2).trans (by norm_num)" % (
                S3c, r_(G["RA"]), S3, r_(G["EA2"]), S3, r_(G["EA2"])))
        else:
            T.append("    have ha' : ‖-a - %s‖ ≤ %s / %s := by rw [show -a - %s = -(a + %s) by ring, norm_neg]; exact ha" % (
                S3c, r_(G["EA2"]), S3, S3c, S3c))
            T.append("    have ha2' : ‖(-a) ^ 2 - %s ^ 2‖ ≤ %s := by rw [neg_sq]; exact ha2" % (S3c, r_(G["EA2"])))
            T.append("    have hab0 : ‖-a - %s‖ ≤ %s := (sq_refine (-a) _ %s (%s / %s) %s hs3n ha' (by norm_num) ha2').trans (by norm_num)" % (
                S3c, r_(G["RA"]), S3, r_(G["EA2"]), S3, r_(G["EA2"])))
            T.append("    have hab : ‖a - (-%s)‖ ≤ %s := by rw [show a - (-%s) = -(-a - %s) by ring, norm_neg]; exact hab0" % (
                S3c, r_(G["RA"]), S3c, S3c))
        T.append("    rcases cube_loc wE_rel (-yh) 1 1 %s (by norm_num) (by simp) hy3 with hy | hy | hy" % r_(G["EY3"]))
        for tl, mm, ttm in (("1", 3, "neg_one_mk"), ("wE", 5, "neg_wE_mk"), ("wE ^ 2", 1, "neg_wE2_mk")):
            k = LABELS.index((asg, mm))
            lb = labs[k]; C = lb["C"]
            T.append("    · -- yhat ~ -(%s): label k%d" % (tl, k))
            if tl == "1":
                T.append("      have hy0 : ‖-yh - 1‖ ≤ %s := (cube_refine wE_rel (-yh) 1 %s (4 * %s / (3 * 1 ^ 2)) %s (by simp) (by norm_num) (by norm_num) hy (by norm_num) hy3).trans (by norm_num)" % (
                    r_(G["RY0"]), r_(S3LO), r_(G["EY3"]), r_(G["EY3"])))
                tneg = "(-1 : ℂ)"
            else:
                rel = "wE_rel" if tl == "wE" else "wE2_rel"
                coef = "(wE - 1)" if tl == "wE" else "(wE ^ 4 - wE ^ 3 + wE - 1)"
                T.append("      have ht1 : ‖(1 : ℂ) * %s‖ = 1 := by rw [one_mul]; exact norm_root _ %s" % (tl, rel))
                T.append("      have ht3 : ((1 : ℂ) * %s) ^ 3 = (1 : ℂ) ^ 3 := by rw [one_mul, one_pow]; linear_combination %s * wE_rel" % (tl, coef))
                T.append("      have hy3t : ‖(-yh) ^ 3 - ((1 : ℂ) * %s) ^ 3‖ ≤ %s := by rw [ht3]; exact hy3" % (tl, r_(G["EY3"])))
                T.append("      have hy0' := cube_refine wE_rel (-yh) ((1 : ℂ) * %s) %s (4 * %s / (3 * 1 ^ 2)) %s ht1 (by norm_num) (by norm_num) hy (by norm_num) hy3t" % (
                    tl, r_(S3LO), r_(G["EY3"]), r_(G["EY3"])))
                T.append("      rw [one_mul] at hy0'")
                T.append("      have hy0 : ‖-yh - %s‖ ≤ %s := hy0'.trans (by norm_num)" % (tl, r_(G["RY0"])))
                tneg = "(-%s)" % tl
            NT = NEGT[mm]
            T.append("      have hyb : ‖yh - toI %s‖ ≤ %s := by" % (qi(C["yh"]), r_(lb["RYH"])))
            T.append("        have h1 : ‖yh - %s‖ ≤ %s := by rw [show yh - %s = -(-yh - %s) by ring, norm_neg]; exact hy0" % (tneg, r_(G["RY0"]), tneg, tl))
            T.append("        have h2 : ‖%s - toI %s‖ ≤ ((%s : ℚ) : ℝ) := by rw [%s]; exact gap_sqrt3 (%s) (%s) (%s) (%s) %s (%s) (by norm_num)" % (
                tneg, qi(C["yh"]), qq(lb["gapy"]), ttm, qq(NT[0]), qq(NT[1]), qq(NT[2]), qq(NT[3]), qi(C["yh"]), qq(lb["gapy"])))
            T.append("        exact (norm_sub_tri _ _ _ _ _ h1 h2).trans (by push_cast; norm_num)")
            if asg == 1:
                T.append("      have hab' : ‖a - toI %s‖ ≤ %s := by" % (qi(C["a"]), r_(G["RA"])))
                T.append("        have hc : toI %s = %s := by apply Complex.ext <;> simp [toI] <;> norm_num" % (qi(C["a"]), S3c))
                T.append("        rw [hc]; exact hab")
            else:
                T.append("      have hab' : ‖a - toI %s‖ ≤ %s := by" % (qi(C["a"]), r_(G["RA"])))
                T.append("        have hc : toI %s = -%s := by apply Complex.ext <;> simp [toI] <;> norm_num" % (qi(C["a"]), S3c))
                T.append("        rw [hc]; exact hab")
            T.append("      exact fin_k%d %s %s eta0 th _ (alpha ^ 3 - 1) bp htp htau hmu3b hu hv hl3b hPb hQ hyb hab' hRBH" % (k, XS, PS))
            T.append("        hm hX12 hX23 hrb1 hrb2 hrcub hEv hEQ hL hR1 hRW hR2 hcomy hl3 hyhn h_lock R_eta0 R_th R_bh hBH hA")
    T.append("")
    return "\n".join(T)


def emit_chain(I, G):
    T = []
    cq = qi(I["cth"])
    T.append("theorem chain (mu2 mu3 bp r : ℝ) (u v l3 P Q X12 X13 X23 th eta0 alpha zeta : ℂ)")
    T.append("    (h_b1 : 1 + (mu2 : ℂ) * u + (mu3 : ℂ) * l3 * v = 0)")
    T.append("    (h_b2 : u ^ 2 * v ^ 2 + (mu2 : ℂ) * v ^ 2 + (mu3 : ℂ) * u ^ 2 = 0)")
    T.append("    (h_cub : 1 + (mu2 : ℂ) * u * P ^ 3 + (mu3 : ℂ) * v * Q ^ 3 = 0)")
    T.append("    (h_d12 : X12 ^ 2 * (u ^ 2 - 1) * (P ^ 2 - 1) - 3 * u ^ 2 * P ^ 2 = 0)")
    T.append("    (h_d13 : X13 ^ 2 * (v ^ 2 - 1) * (Q ^ 2 - 1) - 3 * v ^ 2 * Q ^ 2 = 0)")
    T.append("    (h_d23 : X23 ^ 2 * (v ^ 2 - u ^ 2) * (Q ^ 2 - P ^ 2) - 3 * u ^ 2 * v ^ 2 * P ^ 2 * Q ^ 2 = 0)")
    T.append("    (h_lk1 : X23 ^ 5 * (v ^ 2 - u ^ 2) ^ 2 - u ^ 2 * X13 ^ 5 * (v ^ 2 - 1) ^ 2 * (1 + (mu3 : ℂ) * Q ^ 5 * v) + (mu3 : ℂ) * v ^ 3 * Q ^ 5 * X12 ^ 5 * (u ^ 2 - 1) ^ 2 - 9 * (bp : ℂ) * u ^ 2 * v ^ 5 * Q ^ 5 = 0)")
    T.append("    (h_row1 : 3 * u ^ 2 * v ^ 2 * th * (bp : ℂ) + th * ((mu2 : ℂ) * (u ^ 2 - 1) * v ^ 2 * X12 ^ 3 + (mu3 : ℂ) * (v ^ 2 - 1) * u ^ 2 * X13 ^ 3) - 3 * u ^ 2 * v ^ 2 = 0)")
    T.append("    (h_roww : th * ((mu3 : ℂ) * (v ^ 2 - u ^ 2) * X23 ^ 3 - (u ^ 2 - 1) * v ^ 2 * X12 ^ 3) - 3 * v ^ 2 + 3 * v ^ 2 * u ^ 3 * P ^ 3 * th * (bp : ℂ) = 0)")
    T.append("    (h_row2 : 3 * P ^ 2 * Q ^ 2 * (eta0 - th * (bp : ℂ) + 1) - th * ((mu2 : ℂ) * (P ^ 2 - 1) * Q ^ 2 * X12 ^ 3 + (mu3 : ℂ) * (Q ^ 2 - 1) * P ^ 2 * X13 ^ 3) = 0)")
    T.append("    (h_comy : P ^ 2 * Q ^ 2 * ((1 + (mu2 : ℂ) + (mu3 : ℂ)) * eta0 - (1 + (mu2 : ℂ) * u ^ 3 * P + (mu3 : ℂ) * v ^ 3 * Q) * th * (bp : ℂ)) + P ^ 2 * Q ^ 2 + (mu2 : ℂ) * Q ^ 2 + (mu3 : ℂ) * P ^ 2 = 0)")
    T.append("    (h_lock : (Real.sqrt 3 : ℂ) * th * (1 + (mu2 : ℂ) * u ^ 3 * P + (mu3 : ℂ) * v ^ 3 * Q) = (alpha ^ 3 - 1) * eta0)")
    T.append("    (hl3 : Complex.normSq l3 = 1) (hl3im : l3.im < 0) (hmu3 : 0 < mu3) (hbp : 0 < bp) (hr : 0 < r)")
    T.append("    (hr3 : r ^ 3 = (1 - l3.re) / (1 + l3.re))")
    T.append("    (hal2 : (r : ℂ) * alpha ^ 2 = (1 + (r : ℂ)) * (1 + (r : ℂ) * zeta)) (hzt3 : zeta ^ 3 = 1)")
    T.append("    (hm1 : %s ≤ mu2) (hm2 : mu2 ≤ %s) (hu : ‖u - %s‖ ≤ %s) (hPi : ‖1 / P - toI %s‖ ≤ %s) : False := by" % (
        r_(MU2 - DEL), r_(MU2 + DEL), U, r_(d), cq, r_(d)))
    T.append("  have hm : |mu2 - %s| ≤ %s := abs_le.mpr ⟨by linarith, by linarith⟩" % (r_(MU2), r_(DEL)))
    T.append("  obtain ⟨hmu3b, hv, hs, hl3b, hA⟩ := front mu2 mu3 r u v l3 alpha zeta h_b1 h_b2 hl3 hl3im hmu3 hr hr3 hal2 hzt3 hm hu")
    T.append("  obtain ⟨hPb, hQ3, hX12, hth, hroots, hK⟩ := %s.Q1Ch%s.pre mu2 mu3 bp u v P Q X12 X13 th eta0 alpha h_cub h_d12 h_row1 h_row2 h_lock hmu3 hm hu hPi hmu3b hv hA" % (NB, TN))
    T.append("  have hvn : %s ≤ ‖v‖ := by have h := sub_r_le_norm v 1 _ hv; rw [norm_one] at h; linarith" % r_(I["vlo"]))
    T.append("  rcases hroots with hq | hq | hq")
    if BALL.get("QFORM"):
        T.append("  · have hQr : ‖Q - 1‖ ≤ %s :=" % r_(I["RQ"]))
        T.append("      (cube_refine wE_rel Q 1 %s %s %s (by simp) (by norm_num) (by norm_num) hq (by norm_num) (by rw [one_pow]; exact hQ3)).trans (by norm_num)" % (
            r_(S3LO), r_(I["R1Q"]), r_(I["EQ3"])))
        T.append("    exact q1 mu2 mu3 bp u v l3 P Q X12 X13 X23 th eta0 alpha h_b1 h_b2 h_cub h_d13 h_d23 h_lk1 h_row1 h_roww h_row2 h_comy h_lock")
        T.append("      hl3 hmu3 hbp hm hu hmu3b hv hs hl3b hA (hPb.trans (by norm_num)) (hX12.trans (by norm_num)) hth hQr (hK.trans (by norm_num))")
    else:
        T.append("  · exact q1 mu2 mu3 bp u v l3 P Q X12 X13 X23 th eta0 alpha h_b1 h_b2 h_cub h_d13 h_d23 h_lk1 h_row1 h_roww h_row2 h_comy h_lock")
        T.append("      hl3 hmu3 hbp hm hu hmu3b hv hs hl3b hA hPb hQ3 hX12 hth hq hK")
    T.append("  · exact %s.Q1Ch%s.omega_kill v Q X13 wE wE_rel hq hs hvn h_d13 hK" % (NB, TN))
    T.append("  · exact %s.Q1Ch%s.omega_kill v Q X13 (wE ^ 2) wE2_rel hq hs hvn h_d13 hK" % (NB, TN))
    T.append("")
    return "\n".join(T)


if __name__ == "__main__":
    main()
    print("done")
