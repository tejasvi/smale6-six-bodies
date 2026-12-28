"""Writes the file Ch<angle> of one ball: the chain at one angle: P out of 1/P, the three roots Q, X12, the thin bound (pre), and the two
roots near the other cube roots of unity are excluded (omega_kill). Called with the angle: 90, -30 or -150."""
import sys, os, math, json
sys.set_int_max_str_digits(0)
from fractions import Fraction as Fr
import importlib.util

THETA = int(sys.argv[1])
_argv = list(sys.argv); sys.argv = [sys.argv[0]]
spec = importlib.util.spec_from_file_location("cl2", os.path.join(os.path.dirname(os.path.abspath(__file__)), "gen_qb_chlean_v1.py"))
cl2 = importlib.util.module_from_spec(spec); spec.loader.exec_module(cl2)
sys.argv = _argv
chain_mod = cl2.chain_mod
BALL, QBM = cl2.BALL, cl2.QBM
T0, DEXP, DRAT, MB, NB = BALL["T0"], BALL["DEXP"], BALL["DRAT"], BALL["MB"], BALL["NB"]
q, r_, qi, lean_expr, DDM = cl2.q, cl2.r_, cl2.qi, cl2.lean_expr, cl2.DDM
d, DEL = chain_mod.d, chain_mod.DEL
MU2, MU3, BH0, L3C, UC = chain_mod.MU2, chain_mod.MU3, chain_mod.BH0, chain_mod.L3C, chain_mod.UC
S3LO, S3HI, S3A = chain_mod.S3LO, chain_mod.S3HI, chain_mod.S3A
up, dn, sqrt_up, sqrt_dn = chain_mod.up, chain_mod.dn, chain_mod.sqrt_up, chain_mod.sqrt_dn
TN = {90: "90", -30: "m30", -150: "m150"}[THETA]
FR = json.load(open(BALL["RDIR"] + "/front.json"))
RM = {k: Fr(v) for k, v in FR["RM"].items()}
RS = Fr(FR["RS"]); AMIN = Fr(FR["Amin"])
_pj = json.load(open(BALL["RDIR"] + "/params.json"))
assert int(_pj["DEXP"]) == DEXP and Fr(_pj["DRAT"]) == DRAT and Fr(_pj["T0"]) == T0
RADG = {k: Fr(v) * d for k, v in _pj["RAD_D"].items()}
RADP = {k: Fr(v) for k, v in _pj["PRAD"].items()}
APX = cl2.APX
HDR = cl2.HDR
U = "toI ⟨(0 : ℚ), %s⟩" % q(T0)


def pyth_point(m, ang, den=10 ** 7):
    if abs(math.cos(ang) + 1) < 1e-15:
        return (-m, Fr(0))
    s = Fr(round(math.tan(ang / 2) * den), den)
    return (m * (1 - s * s) / (1 + s * s), m * 2 * s / (1 + s * s))


TH1M = Fr(round((1 + T0 ** 6) / 2 * math.sqrt(3) * 10 ** 7), 10 ** 7)
LABELS = [(asg, m) for asg in (1, -1) for m in (1, 3, 5)]


def centre(asg, m):
    angP = -math.radians(THETA)
    yang = math.pi * m / 3
    th1ang = (0.0 if asg > 0 else math.pi) - 2 * yang
    C = {"tau": (Fr(0), Fr(0)), "mu3": (MU3, Fr(0)), "u": (Fr(0), T0), "v": (Fr(1), Fr(0)), "l3": L3C,
         "P": pyth_point((1 / T0), angP), "Q": (Fr(1), Fr(0)), "yh": pyth_point(Fr(1), yang), "a": (asg * S3A, Fr(0)),
         "bh": (BH0, Fr(0)), "th1": pyth_point(TH1M, th1ang)}
    if THETA == 90:
        C["P"] = (Fr(0), -1 / T0)
    return C


def cmul(x, y):
    return chain_mod.cmul(x, y)


def compute():
    C0 = centre(1, 1)
    Pc = C0["P"]
    cth = chain_mod.CTH[THETA]
    c2 = cth[0] ** 2 + cth[1] ** 2
    cn = sqrt_dn(c2)
    invc = (cth[0] / c2, -cth[1] / c2)
    gapP = sqrt_up((invc[0] - Pc[0]) ** 2 + (invc[1] - Pc[1]) ** 2)
    RP = up(d / (cn * (cn - d)) + gapP)
    assert RP <= RM["P"]
    mu3lo, mu3hi = MU3 - RM["mu3"], MU3 + RM["mu3"]
    vlo, vhi = 1 - RM["v"], 1 + RM["v"]
    ulo, uhi = T0 - d, T0 + d
    Plo, Phi = (1 / T0) - RP, (1 / T0) + RP
    mu2hi = MU2 + DEL
    # FQ
    DQ = DDM("FQ", lambda mu2, u, P, mu3, v: 1 + mu2 * u * P ** 3 + mu3 * v,
             [("mu2", True, DEL, MU2), ("u", False, d, T0), ("P", False, RM["P"], (1 / T0)), ("mu3", True, RM["mu3"], MU3), ("v", False, RM["v"], Fr(1))])
    cenQ = [(MU2, Fr(0)), UC, Pc, (MU3, Fr(0)), (Fr(1), Fr(0))]
    gQ_, fcQ = DQ.centre_vals(cenQ); mgQ = DQ.mods_of(gQ_); BFQ = DQ.bound(gQ_)
    gQ = sqrt_up(fcQ[0] ** 2 + fcQ[1] ** 2)
    EQ3 = up((gQ + BFQ) / (mu3lo * vlo))
    R1Q = up(4 * EQ3 / 3)
    assert R1Q < S3LO
    RQ = up(EQ3 / ((S3LO - R1Q) ** 2))
    assert RQ <= RM["Q"]
    Qhi = 1 + R1Q
    # X12
    u2m1 = (1 + T0 ** 2) - d * ((2 * T0) + d)
    Pc2 = cmul(Pc, Pc)
    P2m1c = sqrt_dn((Pc2[0] - 1) ** 2 + Pc2[1] ** 2)
    # second form: the refinement of qform_num_v1 gives |P - Pc| <= RPv on its Q ~ 1 branch.  The zoom pre (Ch) keeps the
    # zoom RP (its ddmFQ needs |P - Pc| <= RM P); Top.q1 / fin run with the q1 constants RPq1 = max(RP, RPv), R12q1, Kq1 (computed below), the
    # zoom chain weakens pre's RP / R12 / K to them, and the Q-form chain (ChQ refineQ) delivers them directly.
    RP_zoom = RP
    QN = None
    if BALL.get("QFORM"):
        import qform_num_v1 as QF
        QN = QF.qnum(T0, RP_zoom, gQ + BFQ, RS, RM["v"], AMIN, S3LO, S3HI, vlo, vhi, ulo, uhi, mu2hi, mu3lo, mu3hi, u2m1, P2m1c,
                     up, dn, sqrt_up, sqrt_dn)
        assert QN["RQv"] <= R1Q, (float(QN["RQv"] / d), float(R1Q / d))     # so |Q| <= 1 + R1Q (Kq1 below) holds on the Q form too
    P2m1 = P2m1c - RP * (2 * (1 / T0) + RP)
    R12 = sqrt_up(up(3 * uhi ** 2 * Phi ** 2 / (u2m1 * P2m1)))
    assert R12 <= RM["X12"] and R12 <= RADP["X12"]
    BHmax = 1 + mu2hi * uhi ** 3 * Phi + mu3hi * vhi ** 3 * Qhi
    K = up((3 * S3HI * (uhi * vhi * Phi * Qhi) ** 2 * BHmax / AMIN + mu2hi * (vhi * Qhi) ** 2 * (uhi ** 2 + Phi ** 2) * R12 ** 3)
           / (mu3lo * (ulo * Plo) ** 2))
    # omega kill
    L0 = S3LO - RS - R1Q * (2 + R1Q)
    Mq = S3HI + R1Q * (2 + R1Q)
    B2 = dn(3 * (vlo * (1 - R1Q)) ** 2 / (RS * Mq))
    s2 = sqrt_dn(B2)
    B3 = B2 * s2
    assert L0 * B3 > K
    print("theta %d: RP %.2f d EQ3 %.3e R1Q %.2f d RQ %.2f d R12 %.4f K %.3f L0 B3 %.1f" % (THETA, float(RP / d), float(EQ3), float(R1Q / d), float(RQ / d), float(R12), float(K), float(L0 * B3)), flush=True)
    RPq1, Ploq1, Phiq1, P2m1q1, R12q1, Kq1, RQq1 = RP, Plo, Phi, P2m1, R12, K, RQ
    if BALL.get("QFORM"):
        RPq1 = max(RP, QN["RPv"])
        assert RPq1 <= RADG["P"], (float(RPq1 / d), float(RADG["P"] / d))
        RQq1 = max(RQ, QN["RQv"])
        assert RQq1 <= RM["Q"] and RQq1 <= RADG["Q"], (float(RQq1 / d), float(RM["Q"] / d), float(RADG["Q"] / d))
        Ploq1, Phiq1 = (1 / T0) - RPq1, (1 / T0) + RPq1
        P2m1q1 = P2m1c - RPq1 * (2 * (1 / T0) + RPq1)
        R12q1 = sqrt_up(up(3 * uhi ** 2 * Phiq1 ** 2 / (u2m1 * P2m1q1)))
        assert R12q1 <= RM["X12"] and R12q1 <= RADP["X12"], (float(R12q1), float(RM["X12"]), float(RADP["X12"]))
        BHq1 = 1 + mu2hi * uhi ** 3 * Phiq1 + mu3hi * vhi ** 3 * Qhi
        Kq1 = up((3 * S3HI * (uhi * vhi * Phiq1 * Qhi) ** 2 * BHq1 / AMIN + mu2hi * (vhi * Qhi) ** 2 * (uhi ** 2 + Phiq1 ** 2) * R12q1 ** 3)
                 / (mu3lo * (ulo * Ploq1) ** 2))
        print("theta %d Q/P form: g %.3e EQ3q %.3e R1Qq %.2f d RPc %.2f d R12c %.4f Kc %.2f B2c %.3e tinyQ %.4f d RQv %.2f d RPv %.2f d "
              "-> q1: RP %.2f d (RADG P %.2f d) R12 %.4f K %.3f; omega: R12w %.4f Kw %.2f L0w B3w %.1f" % (
                  THETA, float(QN["g"]), float(QN["EQ3q"]), float(QN["R1Qq"] / d), float(QN["RPc"] / d), float(QN["R12_c"]), float(QN["K_c"]),
                  float(QN["B2_c"]), float(QN["tinyQ"] / d), float(QN["RQv"] / d), float(QN["RPv"] / d), float(RPq1 / d), float(RADG["P"] / d),
                  float(R12q1), float(Kq1), float(QN["R12_w"]), float(QN["K_w"]), float(QN["L0w"] * QN["B3w"])), flush=True)
    info = dict(Pc=Pc, cth=cth, cn=cn, invc=invc, gapP=gapP, RP=RP, cenQ=cenQ, gQ_=gQ_, fcQ=fcQ, mgQ=mgQ, BFQ=BFQ, gQ=gQ, EQ3=EQ3, R1Q=R1Q, RQ=RQ,
                u2m1=u2m1, P2m1=P2m1, P2m1c=P2m1c, Pc2=Pc2, R12=R12, BHmax=BHmax, K=K, L0=L0, Mq=Mq, B2=B2, s2=s2, B3=B3, Qhi=Qhi,
                mu3lo=mu3lo, mu3hi=mu3hi, vlo=vlo, vhi=vhi, ulo=ulo, uhi=uhi, Plo=Plo, Phi=Phi, mu2hi=mu2hi, DQ=DQ,
                RP_zoom=RP_zoom, RY=RP_zoom, QN=QN, RPq1=RPq1, Ploq1=Ploq1, Phiq1=Phiq1, P2m1q1=P2m1q1, R12q1=R12q1, Kq1=Kq1, RQq1=RQq1)
    return info


def main():
    info = compute()
    L = ["import %s.Front\nimport EqMass.Q1ChainKit4V1\nimport EqMass.Q1CurveBoxV1\nimport EqMass.Q1BlowV1\nimport %s.Lab%s\n" % (MB, MB, TN), HDR,
         "/-! %s.Ch%s (eqMass1, 2026-12-14; generated by py/gen_qb_theta_v1.py, ball t = %s, d = 2^-%d, mu2 window %s d, theta = %d deg):\n"
         "the per-theta NSRegQOne chain (pre: P, Q roots, X12, thin bound; omega kills). -/\n" % (MB, TN, T0, DEXP, DRAT, THETA),
         "namespace %s.Q1Ch%s\n\nopen EqMass.Kit EqMass.Kit2 EqMass.Kit3 EqMass.Q1Kit EqMass.Q1P EqMass.Q1C EqMass.Q1C2 EqMass.Q1C3 EqMass.Q1C4 %s.Q1D %s.Q1Fr "
         "EqMass.Q1Cv EqMass.Q1CB\n\nnoncomputable section\n" % (NB, TN, NB, NB)]
    L.append(emit_pre(info))
    L.append(emit_omega(info))
    L.append("end\n\nend %s.Q1Ch%s\n\n#print axioms %s.Q1Ch%s.pre\n#print axioms %s.Q1Ch%s.omega_kill\n" % (NB, TN, NB, TN, NB, TN))
    open(QBM.mod_path(BALL, "Ch%s" % TN), "w").write("\n".join(L))
    json.dump({k: (str(v) if isinstance(v, Fr) else None) for k, v in info.items() if isinstance(v, Fr)},
              open(BALL["RDIR"] + "/theta_%s.json" % TN, "w"), indent=0)
    print("wrote %s.Ch%s" % (MB, TN))


def emit_pre(I):
    Pcq = qi(I["Pc"]); cq = qi(I["cth"]); invq = qi(I["invc"])
    T = []
    T.append("theorem pre (mu2 mu3 bp : ℝ) (u v P Q X12 X13 th eta0 alpha : ℂ)")
    T.append("    (h_cub : 1 + (mu2 : ℂ) * u * P ^ 3 + (mu3 : ℂ) * v * Q ^ 3 = 0)")
    T.append("    (h_d12 : X12 ^ 2 * (u ^ 2 - 1) * (P ^ 2 - 1) - 3 * u ^ 2 * P ^ 2 = 0)")
    T.append("    (h_row1 : 3 * u ^ 2 * v ^ 2 * th * (bp : ℂ) + th * ((mu2 : ℂ) * (u ^ 2 - 1) * v ^ 2 * X12 ^ 3 + (mu3 : ℂ) * (v ^ 2 - 1) * u ^ 2 * X13 ^ 3) - 3 * u ^ 2 * v ^ 2 = 0)")
    T.append("    (h_row2 : 3 * P ^ 2 * Q ^ 2 * (eta0 - th * (bp : ℂ) + 1) - th * ((mu2 : ℂ) * (P ^ 2 - 1) * Q ^ 2 * X12 ^ 3 + (mu3 : ℂ) * (Q ^ 2 - 1) * P ^ 2 * X13 ^ 3) = 0)")
    T.append("    (h_lock : (Real.sqrt 3 : ℂ) * th * (1 + (mu2 : ℂ) * u ^ 3 * P + (mu3 : ℂ) * v ^ 3 * Q) = (alpha ^ 3 - 1) * eta0)")
    T.append("    (hmu3 : 0 < mu3) (hm : |mu2 - %s| ≤ %s) (hu : ‖u - %s‖ ≤ %s) (hPi : ‖1 / P - toI %s‖ ≤ %s)" % (r_(MU2), r_(DEL), U, r_(d), cq, r_(d)))
    T.append("    (hmu3b : |mu3 - %s| ≤ %s) (hv : ‖v - 1‖ ≤ %s) (hA : %s ≤ ‖alpha ^ 3 - 1‖) :" % (r_(MU3), r_(RM["mu3"]), r_(RM["v"]), r_(AMIN)))
    T.append("    ‖P - toI %s‖ ≤ %s ∧ ‖Q ^ 3 - 1‖ ≤ %s ∧ ‖X12‖ ≤ %s ∧ th ≠ 0 ∧" % (Pcq, r_(I["RP"]), r_(I["EQ3"]), r_(I["R12"])))
    T.append("      (‖Q - 1‖ ≤ %s ∨ ‖Q - wE‖ ≤ %s ∨ ‖Q - wE ^ 2‖ ≤ %s) ∧ ‖v ^ 2 - Q ^ 2‖ * ‖X13‖ ^ 3 ≤ %s := by" % (
        r_(I["R1Q"]), r_(I["R1Q"]), r_(I["R1Q"]), r_(I["K"])))
    T.append("  have hz_mu2 : ‖(mu2 : ℂ) - toI ⟨%s, (0 : ℚ)⟩‖ ≤ ((%s : ℚ) : ℝ) := by rw [norm_real_sub_toI]; push_cast; linarith [hm]" % (q(MU2), q(DEL)))
    T.append("  have hz_u : ‖u - %s‖ ≤ ((%s : ℚ) : ℝ) := by push_cast; linarith [hu]" % (U, q(d)))
    T.append("  have hz_mu3 : ‖(mu3 : ℂ) - toI ⟨%s, (0 : ℚ)⟩‖ ≤ ((%s : ℚ) : ℝ) := by rw [norm_real_sub_toI]; push_cast; linarith [hmu3b]" % (q(MU3), q(RM["mu3"])))
    T.append("  have h1c : toI ⟨(1 : ℚ), (0 : ℚ)⟩ = 1 := by apply Complex.ext <;> simp [toI]")
    T.append("  have hz_v : ‖v - toI ⟨(1 : ℚ), (0 : ℚ)⟩‖ ≤ ((%s : ℚ) : ℝ) := by rw [h1c]; push_cast; linarith [hv]" % q(RM["v"]))
    T.append("  have hucn : ‖%s‖ = %s := by rw [norm_toI_pyth _ (%s) (by norm_num) (by norm_num)]; norm_num" % (U, r_(T0), q(T0)))
    T.append("  have hun : %s ≤ ‖u‖ := by have := sub_r_le_norm u _ _ hu; rw [hucn] at this; linarith" % r_(I["ulo"]))
    T.append("  have huu : ‖u‖ ≤ %s := by have := norm_le_add_r u _ _ hu; rw [hucn] at this; linarith" % r_(I["uhi"]))
    T.append("  have hvn : %s ≤ ‖v‖ := by have := sub_r_le_norm v 1 _ hv; rw [norm_one] at this; linarith" % r_(I["vlo"]))
    T.append("  have hvu : ‖v‖ ≤ %s := by have := norm_le_add_r v 1 _ hv; rw [norm_one] at this; linarith" % r_(I["vhi"]))
    T.append("  have hmlo : %s ≤ mu3 := by linarith [(abs_le.mp hmu3b).1]" % r_(I["mu3lo"]))
    T.append("  have hmhi : mu3 ≤ %s := by linarith [(abs_le.mp hmu3b).2]" % r_(I["mu3hi"]))
    T.append("  have hm2hi : |mu2| ≤ %s := by rw [abs_le]; constructor <;> linarith [(abs_le.mp hm).1, (abs_le.mp hm).2]" % r_(I["mu2hi"]))
    T.append("  have hm3a : |mu3| ≤ %s := by rw [abs_le]; constructor <;> linarith" % r_(I["mu3hi"]))
    T.append("  -- P")
    T.append("  have hcn : ((%s : ℚ) : ℝ) ≤ ‖toI %s‖ := modLower_one _ _ (by norm_num) (by norm_num)" % (q(I["cn"]), cq))
    T.append("  have hcn' : %s ≤ ‖toI %s‖ := by have := hcn; push_cast at this; exact this" % (r_(I["cn"]), cq))
    T.append("  have hPinv := inv_near (1 / P) (toI %s) %s %s (by norm_num) hcn' (by norm_num) hPi" % (cq, r_(d), r_(I["cn"])))
    T.append("  rw [one_div_one_div, inv_toI %s %s (by decide +kernel)] at hPinv" % (cq, invq))
    dq = (I["invc"][0] - I["Pc"][0], I["invc"][1] - I["Pc"][1])
    T.append("  have hgP : ‖toI %s - toI %s‖ ≤ ((%s : ℚ) : ℝ) := by" % (invq, Pcq, q(I["gapP"])))
    T.append("    rw [show toI %s - toI %s = toI %s by apply Complex.ext <;> simp [toI] <;> norm_num]" % (invq, Pcq, qi(dq)))
    T.append("    exact modUpper_one _ _ (by norm_num) (by norm_num)")
    T.append("  have hPb : ‖P - toI %s‖ ≤ %s := by" % (Pcq, r_(I["RP"])))
    T.append("    calc ‖P - toI %s‖ ≤ ‖P - toI %s‖ + ‖toI %s - toI %s‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _" % (Pcq, invq, invq, Pcq))
    T.append("      _ ≤ %s / (%s * (%s - %s)) + ((%s : ℚ) : ℝ) := add_le_add hPinv hgP" % (r_(d), r_(I["cn"]), r_(I["cn"]), r_(d), q(I["gapP"])))
    T.append("      _ ≤ %s := by push_cast; norm_num" % r_(I["RP"]))
    T.append("  have hz_P : ‖P - toI %s‖ ≤ ((%s : ℚ) : ℝ) := by push_cast; linarith [hPb]" % (Pcq, q(RM["P"])))
    T.append("  have hPcn : ‖toI %s‖ = %s := by rw [norm_toI_pyth _ (%s) (by norm_num) (by norm_num)]; norm_num" % (Pcq, r_(1 / T0), q(1 / T0)))
    T.append("  have hPn : %s ≤ ‖P‖ := by have := sub_r_le_norm P _ _ hPb; rw [hPcn] at this; linarith" % r_(I["Plo"]))
    T.append("  have hPu : ‖P‖ ≤ %s := by have := norm_le_add_r P _ _ hPb; rw [hPcn] at this; linarith" % r_(I["Phi"]))
    T.append("  -- Q")
    DQ = I["DQ"]
    lit_qi = cl2.lit_list_qi; lit_q = cl2.lit_list_q
    T.append("  have hFQ := ddmFQ mu2 u P mu3 v %s %s %s %s (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) hz_mu2 hz_u hz_P hz_mu3 hz_v" % (
        lit_qi(I["cenQ"]), lit_qi(I["gQ_"]), lit_q(I["mgQ"]), qi(I["fcQ"])))
    T.append("  have hBFQ : (ddmBFQ %s : ℚ) ≤ %s := by decide +kernel" % (lit_q(I["mgQ"]), q(I["BFQ"])))
    FQz = lean_expr(DQ.F, DQ.z, ["(mu2 : ℂ)", "u", "P", "(mu3 : ℂ)", "v"])
    T.append("  have hFQid : (mu3 : ℂ) * v * (Q ^ 3 - 1) = -(%s) := by linear_combination h_cub" % FQz)
    T.append("  have hfcn : ‖toI %s‖ ≤ ((%s : ℚ) : ℝ) := modUpper_one _ _ (by norm_num) (by norm_num)" % (qi(I["fcQ"]), q(I["gQ"])))
    T.append("  have hFQn : ‖%s‖ ≤ ((%s : ℚ) : ℝ) + ((%s : ℚ) : ℝ) := norm_le_of_sub _ _ _ _ (hFQ.trans (Rat.cast_le.mpr hBFQ)) hfcn" % (FQz, q(I["gQ"]), q(I["BFQ"])))
    T.append("  have hmv : %s ≤ ‖(mu3 : ℂ) * v‖ := by" % r_(I["mu3lo"] * I["vlo"]))
    T.append("    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hmu3]")
    T.append("    calc %s = %s * %s := by norm_num" % (r_(I["mu3lo"] * I["vlo"]), r_(I["mu3lo"]), r_(I["vlo"])))
    T.append("      _ ≤ mu3 * ‖v‖ := mul_le_mul hmlo hvn (by norm_num) (by linarith)")
    T.append("  have hQ3 : ‖Q ^ 3 - 1‖ ≤ %s := by" % r_(I["EQ3"]))
    T.append("    have h1 : ‖Q ^ 3 - 1‖ * ‖(mu3 : ℂ) * v‖ ≤ ((%s : ℚ) : ℝ) + ((%s : ℚ) : ℝ) := by" % (q(I["gQ"]), q(I["BFQ"])))
    T.append("      rw [mul_comm, ← norm_mul, hFQid, norm_neg]; exact hFQn")
    T.append("    exact (div_bound _ _ _ _ (by norm_num) hmv (norm_nonneg _) h1).trans (by push_cast; norm_num)")
    T.append("  have hQ3' : ‖Q ^ 3 - (1 : ℂ) ^ 3‖ ≤ %s := by rw [one_pow]; exact hQ3" % r_(I["EQ3"]))
    T.append("  have hroots := cube_loc wE_rel Q 1 1 %s (by norm_num) (by simp) hQ3'" % r_(I["EQ3"]))
    T.append("  have hr' : ‖Q - 1‖ ≤ %s ∨ ‖Q - wE‖ ≤ %s ∨ ‖Q - wE ^ 2‖ ≤ %s := by" % (r_(I["R1Q"]), r_(I["R1Q"]), r_(I["R1Q"])))
    T.append("    rcases hroots with h | h | h")
    T.append("    · left; exact h.trans (by norm_num)")
    T.append("    · right; left; rw [one_mul] at h; exact h.trans (by norm_num)")
    T.append("    · right; right; rw [one_mul] at h; exact h.trans (by norm_num)")
    T.append("  have hQu : ‖Q‖ ≤ %s := by" % r_(I["Qhi"]))
    T.append("    rcases hr' with h | h | h")
    T.append("    · have := norm_le_add_r Q 1 _ h; rw [norm_one] at this; linarith")
    T.append("    · have := norm_le_add_r Q wE _ h; rw [norm_root wE wE_rel] at this; linarith")
    T.append("    · have := norm_le_add_r Q (wE ^ 2) _ h; rw [norm_root (wE ^ 2) wE2_rel] at this; linarith")
    T.append("  -- X12")
    T.append("  have hu2m1 : %s ≤ ‖u ^ 2 - 1‖ := by" % r_(I["u2m1"]))
    T.append("    have h1 := sq_dist u (%s) _ hu" % U)
    T.append("    rw [hucn] at h1")
    T.append("    have hc : ‖(%s) ^ 2 - 1‖ = %s := by" % (U, r_(1 + T0 ** 2)))
    T.append("      rw [show (%s) ^ 2 - 1 = ((%s : ℝ) : ℂ) by apply Complex.ext <;> simp [toI, sq, Complex.mul_re, Complex.mul_im] <;> norm_num]" % (U, r_(-(1 + T0 ** 2))))
    T.append("      rw [Complex.norm_real, Real.norm_eq_abs]; norm_num")
    T.append("    have h2 : ‖(u ^ 2 - 1) - ((%s) ^ 2 - 1)‖ ≤ %s * (2 * %s + %s) := by rw [show (u ^ 2 - 1) - ((%s) ^ 2 - 1) = u ^ 2 - (%s) ^ 2 by ring]; exact h1" % (
        U, r_(d), r_(T0), r_(d), U, U))
    T.append("    have h3 := sub_r_le_norm (u ^ 2 - 1) _ _ h2")
    T.append("    rw [hc] at h3")
    T.append("    linarith")
    Pc2q = qi((I["Pc2"][0] - 1, I["Pc2"][1]))
    T.append("  have hP2m1 : %s ≤ ‖P ^ 2 - 1‖ := by" % r_(I["P2m1"]))
    T.append("    have h1 := sq_dist P (toI %s) _ hPb" % Pcq)
    T.append("    rw [hPcn] at h1")
    T.append("    have hc : ((%s : ℚ) : ℝ) ≤ ‖(toI %s) ^ 2 - 1‖ := by" % (q(I["P2m1c"]), Pcq))
    T.append("      rw [show (toI %s) ^ 2 - 1 = toI %s by apply Complex.ext <;> simp [toI, sq, Complex.mul_re, Complex.mul_im] <;> norm_num]" % (Pcq, Pc2q))
    T.append("      exact modLower_one _ _ (by norm_num) (by norm_num)")
    T.append("    have h2 : ‖(P ^ 2 - 1) - ((toI %s) ^ 2 - 1)‖ ≤ %s * (2 * %s + %s) := by rw [show (P ^ 2 - 1) - ((toI %s) ^ 2 - 1) = P ^ 2 - (toI %s) ^ 2 by ring]; exact h1" % (
        Pcq, r_(I["RP"]), r_(1 / T0), r_(I["RP"]), Pcq, Pcq))
    T.append("    have h3 := sub_r_le_norm (P ^ 2 - 1) _ _ h2")
    T.append("    push_cast at hc")
    T.append("    linarith")
    T.append("  have hX12 : ‖X12‖ ≤ %s := by" % r_(I["R12"]))
    T.append("    have hd : X12 ^ 2 * ((u ^ 2 - 1) * (P ^ 2 - 1)) = 3 * u ^ 2 * P ^ 2 := by linear_combination h_d12")
    T.append("    have hA2 : %s * %s ≤ ‖(u ^ 2 - 1) * (P ^ 2 - 1)‖ := by rw [norm_mul]; exact mul_le_mul hu2m1 hP2m1 (by norm_num) (by linarith)" % (r_(I["u2m1"]), r_(I["P2m1"])))
    T.append("    have hB2 : ‖3 * u ^ 2 * P ^ 2‖ ≤ 3 * %s ^ 2 * %s ^ 2 := by" % (r_(I["uhi"]), r_(I["Phi"])))
    T.append("      rw [norm_mul, norm_mul, norm_pow, norm_pow]")
    T.append("      have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num")
    T.append("      rw [h3]")
    T.append("      have a1 := pow_le_pow_left₀ (norm_nonneg u) huu 2")
    T.append("      have a2 := pow_le_pow_left₀ (norm_nonneg P) hPu 2")
    T.append("      nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖P‖]")
    T.append("    exact x_from_d X12 _ _ (%s * %s) (3 * %s ^ 2 * %s ^ 2) %s hd (by norm_num) hA2 hB2 (by norm_num) (by norm_num)" % (
        r_(I["u2m1"]), r_(I["P2m1"]), r_(I["uhi"]), r_(I["Phi"]), r_(I["R12"])))
    T.append("  -- th, thin")
    T.append("  have hth : th ≠ 0 := by")
    T.append("    intro h0")
    T.append("    rw [h0] at h_row1")
    T.append("    have h2 : u ^ 2 * v ^ 2 = 0 := by linear_combination -(1 / 3 : ℂ) * h_row1")
    T.append("    have h3 : ‖u‖ ^ 2 * ‖v‖ ^ 2 = 0 := by rw [← norm_pow, ← norm_pow, ← norm_mul, h2, norm_zero]")
    T.append("    have hu0 : 0 < ‖u‖ := by linarith")
    T.append("    have hv0 : 0 < ‖v‖ := by linarith")
    T.append("    have h4 : 0 < ‖u‖ ^ 2 * ‖v‖ ^ 2 := by positivity")
    T.append("    linarith")
    T.append("  have hA1 : alpha ^ 3 - 1 ≠ 0 := by intro h0; rw [h0, norm_zero] at hA; norm_num at hA")
    T.append("  have hthin := thin_identity mu2 mu3 bp u v P Q X12 X13 th eta0 alpha h_row1 h_row2 h_lock hA1 hth")
    T.append("  have hBH := bh_bound mu2 mu3 u v P Q %s %s %s %s %s %s hm2hi hm3a huu hvu hPu hQu" % (
        r_(I["mu2hi"]), r_(I["mu3hi"]), r_(I["uhi"]), r_(I["vhi"]), r_(I["Phi"]), r_(I["Qhi"])))
    T.append("  have hK := thin_bound mu2 mu3 u v P Q X12 X13 _ _ %s %s %s %s %s %s %s %s %s %s %s %s hthin (sqrt3_hi.trans (by norm_num)) (by norm_num) hmlo hm2hi (by norm_num) hun huu hvu (by norm_num) hPn hPu hQu hBH (by norm_num) hA hX12" % (
        r_(S3HI), r_(I["mu3lo"]), r_(I["mu2hi"]), r_(I["ulo"]), r_(I["uhi"]), r_(I["vhi"]), r_(I["Plo"]), r_(I["Phi"]), r_(I["Qhi"]),
        "(1 + %s * %s ^ 3 * %s + %s * %s ^ 3 * %s)" % (r_(I["mu2hi"]), r_(I["uhi"]), r_(I["Phi"]), r_(I["mu3hi"]), r_(I["vhi"]), r_(I["Qhi"])),
        r_(AMIN), r_(I["R12"])))
    T.append("  refine ⟨hPb, hQ3, hX12, hth, hr', hK.trans (by norm_num)⟩")
    return "\n".join(T)


def emit_omega(I):
    T = []
    T.append("theorem omega_kill (v Q X13 t : ℂ) (ht : t ^ 2 + t + 1 = 0) (hq : ‖Q - t‖ ≤ %s) (hs : ‖v ^ 2 - 1‖ ≤ %s)" % (r_(I["R1Q"]), r_(RS)))
    T.append("    (hvn : %s ≤ ‖v‖) (h_d13 : X13 ^ 2 * (v ^ 2 - 1) * (Q ^ 2 - 1) - 3 * v ^ 2 * Q ^ 2 = 0)" % r_(I["vlo"]))
    T.append("    (hK : ‖v ^ 2 - Q ^ 2‖ * ‖X13‖ ^ 3 ≤ %s) : False := by" % r_(I["K"]))
    T.append("  have htn : ‖t‖ = 1 := norm_root t ht")
    T.append("  have hQ2 : ‖Q ^ 2 - t ^ 2‖ ≤ %s * (2 * 1 + %s) := by have := sq_dist Q t _ hq; rw [htn] at this; exact this" % (r_(I["R1Q"]), r_(I["R1Q"])))
    T.append("  have hQn : 1 - %s ≤ ‖Q‖ := by have := sub_r_le_norm Q t _ hq; rw [htn] at this; linarith" % r_(I["R1Q"]))
    T.append("  have h1t : ‖1 - t ^ 2‖ = Real.sqrt 3 := norm_one_sub_sq_root t ht")
    T.append("  have hlo := sqrt3_lo")
    T.append("  have hhi := sqrt3_hi")
    T.append("  have hL0 : %s ≤ ‖v ^ 2 - Q ^ 2‖ := by" % r_(I["L0"]))
    T.append("    have e : (1 : ℂ) - t ^ 2 = -(v ^ 2 - 1) + (v ^ 2 - Q ^ 2) + (Q ^ 2 - t ^ 2) := by ring")
    T.append("    have h2 : ‖(1 : ℂ) - t ^ 2‖ ≤ ‖v ^ 2 - 1‖ + ‖v ^ 2 - Q ^ 2‖ + ‖Q ^ 2 - t ^ 2‖ := by")
    T.append("      rw [e]")
    T.append("      calc ‖-(v ^ 2 - 1) + (v ^ 2 - Q ^ 2) + (Q ^ 2 - t ^ 2)‖ ≤ ‖-(v ^ 2 - 1) + (v ^ 2 - Q ^ 2)‖ + ‖Q ^ 2 - t ^ 2‖ := norm_add_le _ _")
    T.append("        _ ≤ ‖-(v ^ 2 - 1)‖ + ‖v ^ 2 - Q ^ 2‖ + ‖Q ^ 2 - t ^ 2‖ := by linarith [norm_add_le (-(v ^ 2 - 1)) (v ^ 2 - Q ^ 2)]")
    T.append("        _ = ‖v ^ 2 - 1‖ + ‖v ^ 2 - Q ^ 2‖ + ‖Q ^ 2 - t ^ 2‖ := by rw [norm_neg]")
    T.append("    rw [h1t] at h2")
    T.append("    have : %s ≤ Real.sqrt 3 - %s - %s * (2 * 1 + %s) := by linarith" % (r_(I["L0"]), r_(RS), r_(I["R1Q"]), r_(I["R1Q"])))
    T.append("    linarith")
    T.append("  have hq1 : ‖Q ^ 2 - 1‖ ≤ %s := by" % r_(I["Mq"]))
    T.append("    have e : Q ^ 2 - 1 = (Q ^ 2 - t ^ 2) - (1 - t ^ 2) := by ring")
    T.append("    rw [e]")
    T.append("    have := norm_sub_le (Q ^ 2 - t ^ 2) (1 - t ^ 2)")
    T.append("    rw [h1t] at this")
    T.append("    linarith")
    T.append("  have hX2 : %s ≤ ‖X13‖ ^ 2 := by" % r_(I["B2"]))
    T.append("    have hd : X13 ^ 2 * ((v ^ 2 - 1) * (Q ^ 2 - 1)) = 3 * v ^ 2 * Q ^ 2 := by linear_combination h_d13")
    T.append("    have h1 : ‖X13‖ ^ 2 * (‖v ^ 2 - 1‖ * ‖Q ^ 2 - 1‖) = 3 * ‖v‖ ^ 2 * ‖Q‖ ^ 2 := by")
    T.append("      have := congrArg norm hd")
    T.append("      simp only [norm_mul, norm_pow] at this")
    T.append("      have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num")
    T.append("      rw [h3] at this; linarith")
    T.append("    have h2 : 3 * (%s) ^ 2 * (1 - %s) ^ 2 ≤ 3 * ‖v‖ ^ 2 * ‖Q‖ ^ 2 := by" % (r_(I["vlo"]), r_(I["R1Q"])))
    T.append("      have a1 := pow_le_pow_left₀ (by norm_num) hvn 2")
    T.append("      have a2 := pow_le_pow_left₀ (by norm_num) hQn 2")
    T.append("      nlinarith [sq_nonneg ‖v‖, sq_nonneg ‖Q‖]")
    T.append("    have h3 : ‖v ^ 2 - 1‖ * ‖Q ^ 2 - 1‖ ≤ %s * %s := mul_le_mul hs hq1 (norm_nonneg _) (by norm_num)" % (r_(RS), r_(I["Mq"])))
    T.append("    have h4 : 3 * (%s) ^ 2 * (1 - %s) ^ 2 ≤ ‖X13‖ ^ 2 * (%s * %s) := by" % (r_(I["vlo"]), r_(I["R1Q"]), r_(RS), r_(I["Mq"])))
    T.append("      calc _ ≤ 3 * ‖v‖ ^ 2 * ‖Q‖ ^ 2 := h2")
    T.append("        _ = ‖X13‖ ^ 2 * (‖v ^ 2 - 1‖ * ‖Q ^ 2 - 1‖) := h1.symm")
    T.append("        _ ≤ ‖X13‖ ^ 2 * (%s * %s) := mul_le_mul_of_nonneg_left h3 (by positivity)" % (r_(RS), r_(I["Mq"])))
    T.append("    have h5 : %s * (%s * %s) ≤ 3 * (%s) ^ 2 * (1 - %s) ^ 2 := by norm_num" % (r_(I["B2"]), r_(RS), r_(I["Mq"]), r_(I["vlo"]), r_(I["R1Q"])))
    T.append("    have h6 : %s * (%s * %s) ≤ ‖X13‖ ^ 2 * (%s * %s) := h5.trans h4" % (r_(I["B2"]), r_(RS), r_(I["Mq"]), r_(RS), r_(I["Mq"])))
    T.append("    exact le_of_mul_le_mul_right h6 (by norm_num)")
    T.append("  have hX1 : %s ≤ ‖X13‖ := by" % r_(I["s2"]))
    T.append("    have h1 : (%s) ^ 2 ≤ ‖X13‖ ^ 2 := le_trans (by norm_num) hX2" % r_(I["s2"]))
    T.append("    exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) h1")
    T.append("  have hX3 : %s * %s ≤ ‖X13‖ ^ 3 := by" % (r_(I["B2"]), r_(I["s2"])))
    T.append("    calc %s * %s ≤ ‖X13‖ ^ 2 * ‖X13‖ := mul_le_mul hX2 hX1 (by norm_num) (by positivity)" % (r_(I["B2"]), r_(I["s2"])))
    T.append("      _ = ‖X13‖ ^ 3 := by ring")
    T.append("  have hfin : %s * (%s * %s) ≤ ‖v ^ 2 - Q ^ 2‖ * ‖X13‖ ^ 3 := mul_le_mul hL0 hX3 (by norm_num) (norm_nonneg _)" % (r_(I["L0"]), r_(I["B2"]), r_(I["s2"])))
    T.append("  have : %s < %s * (%s * %s) := by norm_num" % (r_(I["K"]), r_(I["L0"]), r_(I["B2"]), r_(I["s2"])))
    T.append("  linarith")
    return "\n".join(T)


if __name__ == "__main__":
    main()
    print("done")
