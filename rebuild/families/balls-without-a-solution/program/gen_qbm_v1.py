"""Writes the files EqMass.QBM.B0<n>: the mirrored case is excluded on ball n (okM : MirExcl zb0<n>), with exact constants for each of the three
angles (data/mirror_constants.json); the lines that bring the equations into the form of the rows are data/mirror_rows.lean. Called with: N [N ..]"""
import json, os, sys
from fractions import Fraction as F

DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "data")
L = os.environ["BALL_WORK"] + "/lean/EqMass"
CONSTS = DATA + "/mirror_constants.json"
BLOCK = DATA + "/mirror_rows.lean"
HDR = "set_option autoImplicit false\nset_option linter.unusedVariables false\nset_option maxHeartbeats 64000000\nset_option maxRecDepth 20000\n"

RAW_BINDERS = """(a1 mu2 mu3 r : ℝ) (u v l3 P Q x12 x13 x23 T eta0 alpha zeta : ℂ)
    (ha1 : 0 < a1) (hmu2 : 1 ≤ mu2) (hmu3 : 0 < mu3) (hr : 0 < r)
    (hu : u ≠ 0) (hv : v ≠ 0) (hP : P ≠ 0) (hQ : Q ≠ 0) (hT : T ≠ 0)
    (hl3_ns : Complex.normSq l3 = 1) (hl3_im : l3.im < 0) (hr3 : r ^ 3 = (1 - l3.re) / (1 + l3.re))
    (hbase1 : 1 + (mu2 : Complex) * u + (mu3 : Complex) * l3 * v = 0)
    (hbase2 : 1 + (mu2 : Complex) * (1 / u) ^ 2 + (mu3 : Complex) * (1 / v) ^ 2 = 0)
    (hcub : 1 + (mu2 : Complex) * u * P ^ 3 + (mu3 : Complex) * v * Q ^ 3 = 0)
    (hd12 : x12 ^ 2 * (1 - (1 / u) ^ 2) * (1 - 1 / P ^ 2) = 1)
    (hd13 : x13 ^ 2 * (1 - (1 / v) ^ 2) * (1 - 1 / Q ^ 2) = 1)
    (hd23 : x23 ^ 2 * ((1 / u) ^ 2 - (1 / v) ^ 2) * (1 / P ^ 2 - 1 / Q ^ 2) = 1)
    (hlk1 : (a1 : Complex) * (x23 ^ 5 * ((1 / u) ^ 2 - (1 / v) ^ 2) ^ 2
      - (1 / u) ^ 2 * x13 ^ 5 * (1 - (1 / v) ^ 2) ^ 2 * (1 + (mu3 : Complex) * Q ^ 5 * v)
      + (mu3 : Complex) * (1 / v) ^ 2 * Q ^ 5 * v * x12 ^ 5 * (1 - (1 / u) ^ 2) ^ 2) = (1 / u) ^ 2 * Q ^ 5 * v)
    (hrow1 : T * (1 + (a1 : Complex) * (mu2 : Complex) * (1 - (1 / u) ^ 2) * x12 ^ 3
      + (a1 : Complex) * (mu3 : Complex) * (1 - (1 / v) ^ 2) * x13 ^ 3) = 1)
    (hroww : (a1 : Complex) * (mu3 : Complex) * ((1 / u) ^ 2 - (1 / v) ^ 2) * x23 ^ 3 * T
      - (1 / u) ^ 2 * (1 - u ^ 3 * P ^ 3 * T) - (a1 : Complex) * (1 - (1 / u) ^ 2) * x12 ^ 3 * T = 0)
    (hrow2 : eta0 = T * (1 + (a1 : Complex) * (mu2 : Complex) * (1 - 1 / P ^ 2) * x12 ^ 3
      + (a1 : Complex) * (mu3 : Complex) * (1 - 1 / Q ^ 2) * x13 ^ 3) - 1)
    (hcomy : (a1 : Complex) * (1 + (mu2 : Complex) + (mu3 : Complex)) * eta0
      - (a1 : Complex) * (1 + (mu2 : Complex) * u ^ 3 * P + (mu3 : Complex) * v ^ 3 * Q) * T
      + (a1 : Complex) * (1 + (mu2 : Complex) / P ^ 2 + (mu3 : Complex) / Q ^ 2) = 0)
    (hlock : (a1 : Complex) * (1 + (mu2 : Complex) * u ^ 3 * P + (mu3 : Complex) * v ^ 3 * Q) * T = (alpha ^ 3 - 1) * eta0)
    (hzt3 : zeta ^ 3 = 1)
    (hal2 : (r : Complex) * alpha ^ 2 = (1 + (r : Complex)) * (1 + (r : Complex) * zeta))"""

ORDER = ["ulo", "uhi", "vlo", "vhi", "Plo", "Phi", "m2hi", "m3lo", "m3hi", "FQb", "RQ", "Qlo", "Qhi", "RQ2", "G0", "U21", "P21", "VU",
         "R12", "R23", "W6lo", "e6", "Aw", "K6", "BHm", "Fm", "A0", "A1", "E0", "E1", "B0", "B1", "M", "sig", "thm", "Zc", "s0", "alo",
         "Kt", "L0", "Mq", "B2", "B3"]
NHYP = 75


def rl(s):
    x = F(s)
    if x.denominator == 1:
        return "(%d : ℝ)" % x.numerator
    return "(%d / %d : ℝ)" % (x.numerator, x.denominator)


def ql(s):
    x = F(s)
    if x.denominator == 1:
        return "(%d : ℚ)" % x.numerator
    return "(%d / %d : ℚ)" % (x.numerator, x.denominator)


def cl(a, b):
    return "(⟨%s, %s⟩ : ℂ)" % (rl(a), rl(b))


def theta_case(c):
    U = "toI ⟨(0 : ℚ), %s⟩" % ql(c["t"])
    C = cl(c["cre"], c["cim"])
    T = []
    T.append("    have hClo : %s ≤ ‖%s‖ := EqMass.QMirN.nrm_mk_ge _ _ _ (by norm_num) (by norm_num)" % (rl(c["Clo"]), C))
    T.append("    have hChi : ‖%s‖ ≤ %s := EqMass.QMirN.nrm_mk_le _ _ _ (by norm_num) (by norm_num)" % (C, rl(c["Chi"])))
    T.append("    have hF0e : 1 + ((%s : ℝ) : ℂ) * %s * %s ^ 3 - ((%s : ℝ) : ℂ) = %s := by" % (rl(c["MU2"]), U, C, rl(c["MU3"]), cl(c["F0re"], c["F0im"])))
    T.append("      apply Complex.ext <;> simp [toI, pow_succ, Complex.mul_re, Complex.mul_im] <;> norm_num")
    T.append("    have hF0 : ‖1 + ((%s : ℝ) : ℂ) * %s * %s ^ 3 - ((%s : ℝ) : ℂ)‖ ≤ %s := by" % (rl(c["MU2"]), U, C, rl(c["MU3"]), rl(c["F0n"])))
    T.append("      rw [hF0e]; exact EqMass.QMirN.nrm_mk_le _ _ _ (by norm_num) (by norm_num)")
    T.append("    have hE0e : %s ^ 3 * %s ^ 3 + ((%s : ℝ) : ℂ) = %s := by" % (U, C, rl(c["tau6"]), cl(c["E0re"], c["E0im"])))
    T.append("      apply Complex.ext <;> simp [toI, pow_succ, Complex.mul_re, Complex.mul_im] <;> norm_num")
    T.append("    have hE0 : ‖%s ^ 3 * %s ^ 3 + ((%s : ℝ) : ℂ)‖ ≤ %s := by" % (U, C, rl(c["tau6"]), rl(c["e60"])))
    T.append("      rw [hE0e]; exact EqMass.QMirN.nrm_mk_le _ _ _ (by norm_num) (by norm_num)")
    T.append("    have hCPe : %s ^ 2 - 1 = %s := by" % (C, cl(c["CPre"], c["CPim"])))
    T.append("      apply Complex.ext <;> simp [pow_succ, Complex.mul_re, Complex.mul_im] <;> norm_num")
    T.append("    have hcP : %s ≤ ‖%s ^ 2 - 1‖ := by" % (rl(c["cP"]), C))
    T.append("      rw [hCPe]; exact EqMass.QMirN.nrm_mk_ge _ _ _ (by norm_num) (by norm_num)")
    args = " ".join(rl(c[x]) for x in ORDER)
    T.append("    exact EqMass.QMirC.mirror_kill mu2 mu3 bp u v P Q X12 X13 X23 th eta0 alpha hcub h_d12 h_d13 h_d23 h_lk1 h_row1 h_roww h_row2 h_comy")
    T.append("      h_lock hmu3 (%s) %s %s %s %s %s %s %s %s %s" % (U, C, rl(c["MU2"]), rl(c["MU3"]), rl(c["d"]), rl(c["DEL"]), rl(c["rm3"]), rl(c["rv"]), rl(c["RS"]), rl(c["AMIN"])))
    T.append("      %s %s %s %s %s %s %s %s" % (rl(c["Un"]), rl(c["Clo"]), rl(c["Chi"]), rl(c["F0n"]), rl(c["tau6"]), rl(c["e60"]), rl(c["cU"]), rl(c["cP"])))
    T.append("      hm hu' hP hmu3b hv hs hA hUn hClo hChi hF0 hE0 hcU hcP")
    T.append("      " + args)
    T.append("      " + " ".join(["(by norm_num)"] * NHYP))
    return "\n".join(T)


def ball(k, cs):
    c0 = cs[0]
    t, d = c0["t"], c0["d"]
    U = "toI ⟨(0 : ℚ), %s⟩" % ql(t)
    blk = open(BLOCK).read().rstrip("\n")
    cen = {x["th"]: x for x in cs}
    Lr = ["import EqMass.QB.B0%d.Front\nimport EqMass.QMirCombV1\nimport EqMass.QMirDefsV1\nimport EqMass.QMirNumV1\n" % k, HDR,
          "/-! EqMass.QBM.B0%d (eqMass1, 2026-12-17; generated by py/gen_qbm_v1.py): the pch 1 MIRROR exclusion on zoom ball zb0%d" % (k, k),
          "(t = %s, d = %s): okM : MirExcl zb0%d.  K3 rows exactly as in the zoom Glue (block copied verbatim), the ball's front" % (t, d, k),
          "EqMass.QB.B0%d.Q1Fr.front, then EqMass.QMirC.mirror_kill per theta with the exact constants of runs/qmirror/consts_v1.json. -/\n" % k,
          "namespace EqMass.QBM.B0%d\n" % k, "open EqMass.Q1Kit EqMass.QOne EqMass.QMirror\n", "noncomputable section\n",
          "theorem kill " + RAW_BINDERS,
          "    (hm1 : %s ≤ mu2) (hm2 : mu2 ≤ %s) (hu' : ‖u - (⟨0, %s⟩ : ℂ)‖ ≤ %s)" % (rl(c0["m1"]), rl(c0["m2"]), rl(t), rl(d)),
          "    (hP' : ‖P - %s‖ ≤ %s ∨ ‖P - %s‖ ≤ %s ∨ ‖P - %s‖ ≤ %s) : False := by" % (
              cl(cen[90]["cre"], cen[90]["cim"]), rl(d), cl(cen[-30]["cre"], cen[-30]["cim"]), rl(d), cl(cen[-150]["cre"], cen[-150]["cim"]), rl(d)),
          blk,
          "  have hm : |mu2 - %s| ≤ %s := abs_le.mpr ⟨by linarith, by linarith⟩" % (rl(c0["MU2"]), rl(c0["DEL"])),
          "  have hcu : (⟨0, %s⟩ : ℂ) = %s := by apply Complex.ext <;> simp [toI] <;> norm_num" % (rl(t), U),
          "  rw [hcu] at hu'",
          "  obtain ⟨hmu3b, hv, hs, _, hA⟩ := EqMass.QB.B0%d.Q1Fr.front mu2 mu3 r u v l3 alpha zeta hbase1 h_b2 hl3_ns hl3_im hmu3 hr hr3 hal2 hzt3 hm hu'" % k,
          "  have hUn : ‖%s‖ = %s := by rw [norm_toI_pyth _ %s (by norm_num) (by norm_num)]; norm_num" % (U, rl(t), ql(t)),
          "  have hU2 : %s ^ 2 - 1 = (⟨-(%s) ^ 2 - 1, 0⟩ : ℂ) := by apply Complex.ext <;> simp [toI, pow_two] <;> norm_num" % (U, rl(t)),
          "  have hcU : %s ≤ ‖%s ^ 2 - 1‖ := by rw [hU2]; exact EqMass.QMirN.nrm_mk_ge _ _ _ (by norm_num) (by norm_num)" % (rl(c0["cU"]), U),
          "  rcases hP' with hP | hP | hP"]
    for th in (90, -30, -150):
        Lr.append("  · -- theta = %d" % th)
        Lr.append(theta_case(cen[th]))
    Lr.append("\ntheorem okM : MirExcl zb0%d := by" % k)
    Lr.append("  intro a1 mu2 mu3 r u v l3 P Q x12 x13 x23 T eta0 alpha zeta ha1 hmu2 hmu3 hr hu hv hP hQ hT hl3_ns hl3_im hr3 hbase1 hbase2")
    Lr.append("    hcub hd12 hd13 hd23 hlk1 hrow1 hroww hrow2 hcomy hlock hzt3 hal2 hb")
    Lr.append("  obtain ⟨hm1, hm2, hu', hP'⟩ := memZfM_lit zb0%d mu2 u P %s %s %s %s %s %s %s %s %s %s" % (
        k, rl(t), rl(d), rl(c0["m1"]), rl(c0["m2"]), rl(cen[90]["cre"]), rl(cen[90]["cim"]), rl(cen[-30]["cre"]), rl(cen[-30]["cim"]),
        rl(cen[-150]["cre"]), rl(cen[-150]["cim"])))
    Lr.append("    (by norm_num [zb0%d]) (by norm_num [zb0%d]) (by norm_num [zb0%d]) (by norm_num [zb0%d]) (by norm_num [zb0%d]) (by norm_num [zb0%d])" % ((k,) * 6))
    Lr.append("    (by norm_num [zb0%d]) (by norm_num [zb0%d]) (by norm_num [zb0%d]) (by norm_num [zb0%d]) hb" % ((k,) * 4))
    Lr.append("  exact kill a1 mu2 mu3 r u v l3 P Q x12 x13 x23 T eta0 alpha zeta ha1 hmu2 hmu3 hr hu hv hP hQ hT hl3_ns hl3_im hr3 hbase1 hbase2")
    Lr.append("    hcub hd12 hd13 hd23 hlk1 hrow1 hroww hrow2 hcomy hlock hzt3 hal2 hm1 hm2 hu' hP'")
    Lr.append("\nend\n\nend EqMass.QBM.B0%d\n\n#print axioms EqMass.QBM.B0%d.okM\n" % (k, k))
    return "\n".join(Lr)


if __name__ == "__main__":
    byk = {}
    for c in json.load(open(CONSTS)):
        byk.setdefault(int(c["k"]), []).append(c)
    os.makedirs(L + "/QBM", exist_ok=True)
    for k in (int(x) for x in sys.argv[1:]):
        open(L + "/QBM/B0%d.lean" % k, "w").write(ball(k, byk[k]))
