"""Writes the files Ddm and Front of one ball: the bounds of first divided differences of the functions E, G, F, FQ, VQ, NF, N1, D1, and
the first part of the chain (mu3, v, |v^2 - 1|, l3 and |alpha^3 - 1| out of the first two equations and the ball).
The radii are those of gen_q1chain_v3 with a margin of 2 percent, 5 percent for tau, a, bhat, yhat; they go to front.json."""
import sys, os, math, json
sys.set_int_max_str_digits(0)
from fractions import Fraction as Fr
import sympy as sp
import importlib.util

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import qb_ball_v1 as QBM
BALL = QBM.ball()
T0, DEXP, DRAT = BALL["T0"], BALL["DEXP"], BALL["DRAT"]
MB, NB = BALL["MB"], BALL["NB"]
os.makedirs(BALL["LDIR"], exist_ok=True); os.makedirs(BALL["RDIR"], exist_ok=True)
_argv = list(sys.argv); sys.argv = [sys.argv[0], str(DEXP), str(DRAT), str(T0)]
spec = importlib.util.spec_from_file_location("ch3", os.path.join(os.path.dirname(os.path.abspath(__file__)), "gen_q1chain_v3.py"))
chain_mod = importlib.util.module_from_spec(spec); spec.loader.exec_module(chain_mod)
sys.argv = _argv
d = chain_mod.d; DEL = chain_mod.DEL
MU2, MU3, BH0, L3C, UC = chain_mod.MU2, chain_mod.MU3, chain_mod.BH0, chain_mod.L3C, chain_mod.UC
NFA, NFB = chain_mod.NFA, chain_mod.NFB
APX = Fr(1, 2 ** 40)
HDR = "set_option autoImplicit false\nset_option linter.unusedVariables false\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 20000\n"


def q(x):
    x = Fr(x)
    return "(%d : ℚ)" % x.numerator if x.denominator == 1 else "(%d / %d : ℚ)" % (x.numerator, x.denominator)


def r_(x):
    x = Fr(x)
    return "(%d : ℝ)" % x.numerator if x.denominator == 1 else "(%d / %d : ℝ)" % (x.numerator, x.denominator)


def qi(c):
    return "⟨%s, %s⟩" % (q(c[0]), q(c[1]))


def poly_lit(terms):
    return "[%s]" % ", ".join("([%s], %d)" % (", ".join(str(x) for x in mm), c) for mm, c in terms)


def lean_expr(G, gens, names):
    e = sp.expand(G)
    if e == 0:
        return "(0 : ℂ)"
    p = sp.Poly(e, *gens)
    parts = []
    for mm, c in p.terms():
        fac = []
        for nmx, ex in zip(names, mm):
            if ex:
                fac.append(("%s ^ %d" % (nmx, ex)) if ex > 1 else nmx)
        parts.append("(%d : ℂ) * %s" % (int(c), " * ".join(fac)) if fac else "(%d : ℂ)" % int(c))
    return " + ".join(parts)


def round_up(x, den=2 ** 40):
    x = Fr(x)
    return Fr(-((-x.numerator * den) // x.denominator), den)


class DDM:
    """one first-order DD majorant lemma.  slots: list of (name, is_real, radius, modulus)"""

    def __init__(self, name, expr_fn, slots):
        self.name = name; self.slots = slots
        self.z = [sp.Symbol("z_" + s[0]) for s in slots]
        self.s = [sp.Symbol("s_" + s[0]) for s in slots]
        self.F = sp.expand(expr_fn(*self.z))
        self.Fterms = [(list(m), int(c)) for m, c in sp.Poly(self.F, *self.z).terms()]
        self.G = []
        for j in range(len(slots)):
            Fk = sp.expand(self.F.subs({self.z[i]: self.s[i] for i in range(j)}))
            p = sp.Poly(Fk, self.z[j])
            G = sp.Integer(0)
            for (deg,), c in p.terms():
                if deg:
                    G += c * sum(self.z[j] ** t * self.s[j] ** (deg - 1 - t) for t in range(deg))
            self.G.append(sp.expand(G))
        gens = self.z + self.s
        self.Gterms = [[(list(m), int(c)) for m, c in sp.Poly(G, *gens).terms()] if G != 0 else [] for G in self.G]
        mods = [s[3] for s in slots] * 2
        rads = [s[2] for s in slots] + [Fr(0)] * len(slots)
        self.mods, self.rads = mods, rads
        self.D = []
        for terms in self.Gterms:
            D = Fr(0)
            for mm, c in terms:
                pa = Fr(1); pb = Fr(1)
                for e_, m_, r0 in zip(mm, mods, rads):
                    if e_:
                        pa *= m_ ** e_; pb *= (m_ + r0) ** e_
                D += abs(c) * (pb - pa)
            self.D.append(round_up(D) + Fr(1, 2 ** 40))

    def centre_vals(self, cen):
        cen2 = list(cen) * 2
        g = []
        for terms in self.Gterms:
            ex = chain_mod.ev_terms(terms, cen2)
            g.append((Fr(round(ex[0] * 2 ** 44), 2 ** 44), Fr(round(ex[1] * 2 ** 44), 2 ** 44)))
            assert abs(g[-1][0] - ex[0]) + abs(g[-1][1] - ex[1]) <= APX
        fc = chain_mod.ev_terms(self.Fterms, list(cen))
        return g, fc

    def mods_of(self, g):
        return [chain_mod.sqrt_up(gg[0] * gg[0] + gg[1] * gg[1]) for gg in g]

    def bound(self, g):
        mg = self.mods_of(g)
        return sum(s[2] * (m + D + APX) for s, m, D in zip(self.slots, mg, self.D))

    def emit(self):
        n = self.name; k = len(self.slots)
        L = []
        L.append("/-! DD majorant %s: slots %s -/" % (n, [s[0] for s in self.slots]))
        for j, terms in enumerate(self.Gterms):
            L.append("def G%s_%d : Poly := %s" % (n, j, poly_lit(terms)))
        L.append("def Gs%s : List Poly := [%s]" % (n, ", ".join("G%s_%d" % (n, j) for j in range(k))))
        L.append("def F%s : Poly := %s" % (n, poly_lit(self.Fterms)))
        L.append("def mod%s : List ℚ := [%s]" % (n, ", ".join(q(x) for x in self.mods)))
        L.append("def rad%s : List ℚ := [%s]" % (n, ", ".join(q(x) for x in self.rads)))
        L.append("def bnd%s : List ℚ := [%s]" % (n, ", ".join(q(a + b) for a, b in zip(self.mods, self.rads))))
        L.append("def cc%s (cen : List QI) : List QI := [%s]" % (n, ", ".join(["cen.getD %d QI.zero" % j for j in range(k)] * 2)))
        for j in range(k):
            L.append("theorem mass%s_%d : dmassQ G%s_%d (fun t => mod%s.getD t 0) (fun t => bnd%s.getD t 0) ≤ %s := by decide +kernel"
                     % (n, j, n, j, n, n, q(self.D[j])))
        L.append("def ddmB%s (mgL : List ℚ) : ℚ := %s" % (n, " + ".join(
            "%s * (mgL.getD %d 0 + (%s + %s))" % (q(s[2]), j, q(self.D[j]), q(APX))
            for j, s in enumerate(self.slots))))
        zv = []
        binders = []
        for s in self.slots:
            if s[1]:
                binders.append("(%s : ℝ)" % s[0]); zv.append("(%s : ℂ)" % s[0])
            else:
                binders.append("(%s : ℂ)" % s[0]); zv.append(s[0])
        cv = ["toI (cen.getD %d QI.zero)" % j for j in range(k)]
        hyps = ["(hz%d : ‖%s - toI (cen.getD %d QI.zero)‖ ≤ ((%s : ℚ) : ℝ))" % (j, zv[j], j, q(s[2])) for j, s in enumerate(self.slots)]
        Fz = lean_expr(self.F, self.z, zv)
        L.append("theorem ddm%s %s (cen gL : List QI) (mgL : List ℚ) (fc : QI)" % (n, " ".join(binders)))
        L.append("    (hC : pythCheck (cc%s cen) mod%s = true) (hA : apxCheck Gs%s (cc%s cen) gL %s = true)" % (n, n, n, n, q(APX)))
        L.append("    (hM : modCheck gL mgL = true) (hgl : gL.length = %d)" % k)
        L.append("    (hF : qpevalI F%s (fun t => cen.getD t QI.zero) = fc)" % n)
        L.append("    %s :" % "\n    ".join(hyps))
        L.append("    ‖%s - toI fc‖ ≤ ((ddmB%s mgL : ℚ) : ℝ) := by" % (Fz, n))
        L.append("  let V : ℕ → ℂ := fun t => [%s].getD t 0" % ", ".join(zv + cv))
        L.append("  let cc := cc%s cen" % n)
        L.append("  let ρ : ℕ → ℝ := fun t => ((rad%s.getD t 0 : ℚ) : ℝ)" % n)
        L.append("  have hz : ∀ t, ‖V t - toI (cc.getD t QI.zero)‖ ≤ ρ t := by")
        L.append("    intro t")
        L.append("    rcases t with %s" % " | ".join(["_"] * (2 * k) + ["t"]))
        for j in range(k):
            L.append("    · simpa [V, cc, ρ, cc%s, rad%s] using hz%d" % (n, n, j))
        for j in range(k):
            L.append("    · simp [V, cc, ρ, cc%s, rad%s]" % (n, n))
        L.append("    · simp [V, cc, ρ, cc%s, rad%s, toI_zero]" % (n, n))
        L.append("  have ha : ∀ t, ‖toI (cc.getD t QI.zero)‖ = ((mod%s.getD t 0 : ℚ) : ℝ) := cen_norm_I _ _ hC" % n)
        L.append("  have hb : ∀ t, ‖toI (cc.getD t QI.zero)‖ + ρ t = ((bnd%s.getD t 0 : ℚ) : ℝ) := by" % n)
        L.append("    intro t; rw [ha t]")
        L.append("    rcases t with %s" % " | ".join(["_"] * (2 * k) + ["t"]))
        L.append("    all_goals simp [ρ, mod%s, rad%s, bnd%s]" % (n, n, n))
        L.append("    all_goals norm_num")
        for j in range(k):
            L.append("  have hD_%d := cen_val G%s_%d cc (gL.getD %d QI.zero) V ρ mod%s bnd%s _ _ hz ha hb (mass%s_%d)"
                     " (apx_entry Gs%s cc gL _ hA %d (by decide))" % (j, n, j, j, n, n, n, j, n, j))
        gens = self.z + self.s
        names = zv + cv
        for j, G in enumerate(self.G):
            L.append("  have hG_%d : qpeval G%s_%d V = %s := by" % (j, n, j, lean_expr(G, gens, names)))
            L.append("    simp [G%s_%d, qpeval, qmono, V]" % (n, j))
            L.append("    try ring")
        Fc = lean_expr(self.F, self.z, cv)
        L.append("  have hFc : %s = toI fc := by" % Fc)
        L.append("    have h := qpeval_I (fun t => cen.getD t QI.zero) F%s" % n)
        L.append("    rw [hF] at h")
        L.append("    rw [← h]")
        L.append("    simp [F%s, qpeval, qmono]" % n)
        L.append("    try ring")
        dz = ["(%s - %s)" % (zv[j], cv[j]) for j in range(k)]
        dd = " + ".join("%s * qpeval G%s_%d V" % (dz[j], n, j) for j in range(k))
        L.append("  have hid : %s - toI fc = %s := by" % (Fz, dd))
        L.append("    rw [← hFc, %s]" % ", ".join("hG_%d" % j for j in range(k)))
        L.append("    ring")
        for j in range(k):
            L.append("  have hn_%d : ‖qpeval G%s_%d V‖ ≤ ((mgL.getD %d 0 : ℚ) : ℝ) + ((%s + %s : ℚ) : ℝ) := by"
                     % (j, n, j, j, q(self.D[j]), q(APX)))
            L.append("    have h1 := EqMass.Q1C2.modCheck_spec gL mgL hM %d (by rw [hgl]; norm_num)" % j)
            L.append("    exact norm_le_add_of_sub _ _ _ _ hD_%d h1" % j)
        pairs = ", ".join("(%s, qpeval G%s_%d V)" % (dz[j], n, j) for j in range(k))
        bnds = ", ".join("(((%s : ℚ) : ℝ), ((mgL.getD %d 0 : ℚ) : ℝ) + ((%s + %s : ℚ) : ℝ))"
                         % (q(s[2]), j, q(self.D[j]), q(APX)) for j, s in enumerate(self.slots))
        fa = ["⟨hz%d, hn_%d⟩" % (j, j) for j in range(k)]
        L.append("  have hsb := sum_bound [%s] [%s] (%s)" % (pairs, bnds, "".join("List.Forall₂.cons %s (" % f for f in fa) + "List.Forall₂.nil" + ")" * k))
        L.append("  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hsb")
        L.append("  rw [hid]")
        L.append("  have e : %s = %s + 0 := by ring" % (dd, dd))
        L.append("  rw [e]")
        L.append("  refine le_trans (by simpa only [add_assoc] using hsb) (le_of_eq ?_)")
        L.append("  simp only [ddmB%s]" % n)
        L.append("  push_cast; ring")
        L.append("")
        return "\n".join(L)


def marg(x):
    return chain_mod.up(Fr(x) * Fr(51, 50))


def marg5(x):
    """2026-12-14: 5 % margin for tau, a, bhat and yhat (the Lean-side top chain bounds them through majorants that use
    the 2 % RM radii, so 2 % left no room: gen_q1top_v1 asserts RBH <= RM bh (unit q1t2) and RA <= RM a (q1v2a, theta -30)
    failed).  These radii feed only the N1 / D1 majorants (theta1)."""
    return chain_mod.up(Fr(x) * Fr(21, 20))


def lit_list_qi(cen):
    return "[%s]" % ", ".join(qi(c) for c in cen)


def lit_list_q(xs):
    return "[%s]" % ", ".join(q(x) for x in xs)


def ddm_call(D_, name, args, cen, hz_terms):
    """returns (lean term string, bound) for an application of ddm<name> at the fixed centre list cen"""
    g, fc = D_.centre_vals(cen)
    mg = D_.mods_of(g)
    B = D_.bound(g)
    term = "ddm%s %s %s %s %s %s (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) %s" % (
        name, " ".join(args), lit_list_qi(cen), lit_list_qi(g), lit_list_q(mg), qi(fc), " ".join(hz_terms))
    return term, B, g, fc, mg


def main():
    import io, contextlib
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        chain_mod.main()
    R = json.load(open(os.environ["BALL_WORK"] + "/chain_T%d_%d_D%d_R%s.json" % (
        T0.numerator, T0.denominator, DEXP, str(DRAT).replace("/", "_"))))
    F = lambda x: Fr(x)
    TH = ("90", "-30", "-150")
    RM = {"mu3": marg(R["rho_mu3"]), "v": marg(R["rho_v"]), "l3": marg(R["rho_l3"]),
          "P": marg(max(F(R[t]["rho_P"]) for t in TH)), "Q": marg(max(F(R[t]["rho_Q"]) for t in TH)),
          "tau": marg5(max(F(R[t]["rho_tau"]) for t in TH)), "a": marg5(max(F(R[t]["rho_a"]) for t in TH)),
          "bh": marg5(max(F(R[t]["bh_dev"]) for t in TH)),
          "yh": marg5(max(F(L["rho_yh"]) for t in TH for L in R[t]["labels"].values())),
          "X12": marg(max(F(R[t]["R12"]) for t in TH))}
    if BALL.get("QFORM"):
        # the second form pins Q to v (|Q - 1| <= RM v + tiny), so the Q slot radius must also cover 1.03 rho_v
        RM["Q"] = marg(max(max(F(R[t]["rho_Q"]) for t in TH), Fr(103, 100) * F(R["rho_v"])))
    S3A = chain_mod.S3A
    l3c2 = chain_mod.cmul(L3C, L3C)
    Wc = (MU3 ** 3 * l3c2[0], MU3 ** 3 * l3c2[1])
    DE = DDM("E", lambda mu2, u, W: (1 + mu2 * u) ** 2 * (u ** 2 + mu2) + W * u ** 2,
             [("mu2", True, DEL, MU2), ("u", False, d, T0), ("W", False, Fr(0), MU3 ** 3)])
    DG = DDM("G", lambda mu3, u, mu2: mu3 * u ** 2 + u ** 2 + mu2,
             [("mu3", True, RM["mu3"], MU3), ("u", False, d, T0), ("mu2", True, DEL, MU2)])
    DF = DDM("F", lambda mu2, u, mu3, v, Lc: 1 + mu2 * u + mu3 * v * Lc,
             [("mu2", True, DEL, MU2), ("u", False, d, T0), ("mu3", True, RM["mu3"], MU3), ("v", False, RM["v"], Fr(1)), ("Lc", False, Fr(0), Fr(1))])
    ddms = [DE, DG, DF,
            DDM("FQ", lambda mu2, u, P, mu3, v: 1 + mu2 * u * P ** 3 + mu3 * v,
                [("mu2", True, DEL, MU2), ("u", False, d, T0), ("P", False, RM["P"], (1 / T0)), ("mu3", True, RM["mu3"], MU3), ("v", False, RM["v"], Fr(1))]),
            DDM("VQ", lambda v, Q: v ** 2 * Q ** 2 - 1, [("v", False, RM["v"], Fr(1)), ("Q", False, RM["Q"], Fr(1))]),
            DDM("NF", lambda mu3, Q, v: NFA + NFA * mu3 * Q ** 5 * v - NFB * v ** 3 * Q ** 3,
                [("mu3", True, RM["mu3"], MU3), ("Q", False, RM["Q"], Fr(1)), ("v", False, RM["v"], Fr(1))]),
            DDM("N1", lambda mu3, u, a, tau, mu2, v, X12, yh: mu3 * u ** 2 * a + tau ** 2 * mu2 * (u ** 2 - 1) * v ** 2 * X12 ** 3 * yh ** 2,
                [("mu3", True, RM["mu3"], MU3), ("u", False, d, T0), ("a", False, RM["a"], S3A), ("tau", True, RM["tau"], Fr(0)),
                 ("mu2", True, DEL, MU2), ("v", False, RM["v"], Fr(1)), ("X12", False, RM["X12"], Fr(0)), ("yh", False, RM["yh"], Fr(1))]),
            DDM("D1", lambda u, v, bh, yh, tau, mu3, a, mu2, X12: 3 * u ** 2 * v ** 2 * bh * yh ** 2 + tau * mu3 * u ** 2 * a
                + tau ** 3 * mu2 * (u ** 2 - 1) * v ** 2 * X12 ** 3 * yh ** 2,
                [("u", False, d, T0), ("v", False, RM["v"], Fr(1)), ("bh", True, RM["bh"], BH0), ("yh", False, RM["yh"], Fr(1)),
                 ("tau", True, RM["tau"], Fr(0)), ("mu3", True, RM["mu3"], MU3), ("a", False, RM["a"], S3A), ("mu2", True, DEL, MU2),
                 ("X12", False, RM["X12"], Fr(0))])]
    L = ["import EqMass.Q1ChainKit2V1\n", HDR,
         "/-! %s.Ddm (eqMass1, 2026-12-14; generated by py/gen_qb_chlean_v1.py, ball t = %s, d = 2^-%d, mu2 window %s d): first-order\n"
         "divided-difference majorants |F(z) - F(c)| <= sum_j r_j (|G_j(c, c)| + D_j) for the a-priori chain, generic in the centre list. -/\n" % (MB, T0, DEXP, DRAT),
         "namespace %s.Q1D\n\nopen EqMass.Kit EqMass.Kit2 EqMass.Kit3 EqMass.Q1Kit EqMass.Q1P EqMass.Q1C2\n\nnoncomputable section\n" % NB]
    for D_ in ddms:
        L.append(D_.emit())
    L.append("end\n\nend %s.Q1D\n" % NB)
    open(QBM.mod_path(BALL, "Ddm"), "w").write(QBM.nc("\n".join(L)))
    # ---------------- front chain with the Lean-side bounds ----------------
    uLo = T0 - d
    tE, BE, gE, fcE, mgE = ddm_call(DE, "E", ["mu2", "u", "(toI %s)" % qi(Wc)], [(MU2, Fr(0)), UC, Wc], ["hz_mu2", "hz_u", "(by simp)"])
    epsW = chain_mod.up(BE / uLo ** 2)
    mu3lo0 = chain_mod.cbrt_dn(MU3 ** 3 - epsW)
    rmu3 = chain_mod.up(epsW / (mu3lo0 ** 2 + mu3lo0 * MU3 + MU3 ** 2))
    assert rmu3 <= RM["mu3"], (float(rmu3 / d), float(RM["mu3"] / d))
    tG, BG, gG, fcG, mgG = ddm_call(DG, "G", ["mu3", "u", "mu2"], [(MU3, Fr(0)), UC, (MU2, Fr(0))], ["hz_mu3", "hz_u", "hz_mu2"])
    u2mu2 = (MU2 - T0 ** 2) - d * ((2 * T0) + d) - DEL
    RS = chain_mod.up(BG / u2mu2)
    rv = chain_mod.up(RS / (2 - RS))
    assert rv <= RM["v"], (float(rv / d), float(RM["v"] / d))
    tF, BF, gF, fcF, mgF = ddm_call(DF, "F", ["mu2", "u", "mu3", "w", "(toI %s)" % qi(L3C)], [(MU2, Fr(0)), UC, (MU3, Fr(0)), (Fr(1), Fr(0)), L3C],
                                    ["hz_mu2", "hz_u", "hz_mu3", "hz_w", "(by simp)"])
    rl3 = chain_mod.up(BF / ((MU3 - RM["mu3"]) * (1 - RM["v"])))
    assert rl3 <= RM["l3"], (float(rl3 / d), float(RM["l3"] / d))
    assert -L3C[1] - RM["l3"] > 0
    xlo, xhi = L3C[0] - RM["l3"], L3C[0] + RM["l3"]
    rlo, rhi = chain_mod.cbrt_dn((1 - xhi) / (1 + xhi)), chain_mod.cbrt_up((1 - xlo) / (1 + xlo))
    Wlo = chain_mod.dn((1 + rlo + rlo ** 3 + rlo ** 4) / rhi ** 2)
    m3 = Fr(math.floor(float(Wlo) ** 0.75 * 10 ** 6) - 1, 10 ** 6)
    assert m3 ** 4 <= Wlo ** 3 and m3 <= 8 and m3 > 1
    Amin = m3 - 1
    print("FRONT (Lean bounds): BE %.2f d  mu3 %.2f d (radius %.2f d)  |v^2-1| %.2f d  v %.2f d (radius %.2f d)  l3 %.2f d (radius %.2f d)  Amin %.4f" % (
        float(BE / d), float(rmu3 / d), float(RM["mu3"] / d), float(RS / d), float(rv / d), float(RM["v"] / d), float(rl3 / d), float(RM["l3"] / d), float(Amin)),
          flush=True)
    U = "toI ⟨(0 : ℚ), %s⟩" % q(T0)
    LL = ["import %s.Ddm\n" % MB, HDR,
          "/-! %s.Front (eqMass1, 2026-12-14; generated by py/gen_qb_chlean_v1.py, ball t = %s, d = 2^-%d, mu2 window %s d): the theta-free\n"
          "front of the NSRegQOne a-priori chain: mu3, v, |v^2 - 1|, l3 and |alpha^3 - 1| >= Amin from b1, b2, the lock data and the ball. -/\n" % (MB, T0, DEXP, DRAT),
          "namespace %s.Q1Fr\n\nopen EqMass.Kit EqMass.Kit2 EqMass.Kit3 EqMass.Q1Kit EqMass.Q1P EqMass.Q1C EqMass.Q1C2 %s.Q1D\n\nnoncomputable section\n" % (NB, NB)]
    T = []
    T.append("theorem front (mu2 mu3 r : ℝ) (u v l3 alpha zeta : ℂ)")
    T.append("    (h_b1 : 1 + (mu2 : ℂ) * u + (mu3 : ℂ) * l3 * v = 0)")
    T.append("    (h_b2 : u ^ 2 * v ^ 2 + (mu2 : ℂ) * v ^ 2 + (mu3 : ℂ) * u ^ 2 = 0)")
    T.append("    (hl3 : Complex.normSq l3 = 1) (hl3im : l3.im < 0) (hmu3 : 0 < mu3) (hr : 0 < r)")
    T.append("    (hr3 : r ^ 3 = (1 - l3.re) / (1 + l3.re))")
    T.append("    (hal2 : (r : ℂ) * alpha ^ 2 = (1 + (r : ℂ)) * (1 + (r : ℂ) * zeta)) (hzt3 : zeta ^ 3 = 1)")
    T.append("    (hm : |mu2 - %s| ≤ %s) (hu : ‖u - %s‖ ≤ %s) :" % (r_(MU2), r_(DEL), U, r_(d)))
    T.append("    |mu3 - %s| ≤ %s ∧ ‖v - 1‖ ≤ %s ∧ ‖v ^ 2 - 1‖ ≤ %s ∧ ‖l3 - toI %s‖ ≤ %s ∧ %s ≤ ‖alpha ^ 3 - 1‖ := by" % (
        r_(MU3), r_(RM["mu3"]), r_(RM["v"]), r_(RS), qi(L3C), r_(RM["l3"]), r_(Amin)))
    T.append("  have hz_mu2 : ‖(mu2 : ℂ) - toI ⟨%s, (0 : ℚ)⟩‖ ≤ ((%s : ℚ) : ℝ) := by" % (q(MU2), q(DEL)))
    T.append("    rw [norm_real_sub_toI]; push_cast; linarith [hm]")
    T.append("  have hz_u : ‖u - %s‖ ≤ ((%s : ℚ) : ℝ) := by push_cast; linarith [hu]" % (U, q(d)))
    T.append("  have hl3n : ‖l3‖ = 1 := by rw [Complex.norm_def, hl3, Real.sqrt_one]")
    T.append("  have hucn : ‖%s‖ = %s := by rw [norm_toI_pyth _ (%s) (by norm_num) (by norm_num)]; norm_num" % (U, r_(T0), q(T0)))
    T.append("  have hun : %s ≤ ‖u‖ := by" % r_(uLo))
    T.append("    have h1 := norm_sub_norm_le (%s) u" % U)
    T.append("    rw [hucn, norm_sub_rev] at h1")
    T.append("    linarith")
    T.append("  -- E: (mu3^3 l3^2 - Wc) u^2 = -E")
    T.append("  have hE := %s" % tE)
    Ez = lean_expr(DE.F, DE.z, ["(mu2 : ℂ)", "u", "(toI %s)" % qi(Wc)])
    T.append("  have hEid : ((mu3 : ℂ) ^ 3 * l3 ^ 2 - toI %s) * u ^ 2 = -(%s) := by" % (qi(Wc), Ez))
    T.append("    linear_combination ((mu3 : ℂ) ^ 2 * l3 ^ 2) * h_b2 - ((u ^ 2 + (mu2 : ℂ)) * ((mu3 : ℂ) * l3 * v - 1 - (mu2 : ℂ) * u)) * h_b1")
    T.append("  have hBE : (ddmBE %s : ℚ) ≤ %s := by decide +kernel" % (lit_list_q(mgE), q(BE)))
    T.append("  have hE' : ‖(mu3 : ℂ) ^ 3 * l3 ^ 2 - toI %s‖ * ‖u‖ ^ 2 ≤ ((%s : ℚ) : ℝ) := by" % (qi(Wc), q(BE)))
    T.append("    rw [← norm_pow, ← norm_mul, hEid, norm_neg]")
    T.append("    have h0 : toI %s = 0 := toI_zero" % qi(fcE))
    T.append("    rw [h0, sub_zero] at hE")
    T.append("    exact hE.trans (Rat.cast_le.mpr hBE)")
    T.append("  have hW : ‖(mu3 : ℂ) ^ 3 * l3 ^ 2 - toI %s‖ ≤ %s :=" % (qi(Wc), r_(epsW)))
    T.append("    (div_sq_bound _ _ _ _ (by norm_num) hun (norm_nonneg _) hE').trans (by push_cast; norm_num)")
    T.append("  -- mu3")
    T.append("  have hn1 : ‖(mu3 : ℂ) ^ 3 * l3 ^ 2‖ = mu3 ^ 3 := by")
    T.append("    rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hmu3, hl3n, one_pow, mul_one]")
    T.append("  have hn2 : ‖toI %s‖ = %s ^ 3 := by" % (qi(Wc), r_(MU3)))
    T.append("    rw [norm_toI_pyth _ (%s) (by norm_num) (by norm_num)]; norm_num" % q(MU3 ** 3))
    T.append("  have hm3a : |mu3 ^ 3 - %s ^ 3| ≤ %s := by" % (r_(MU3), r_(epsW)))
    T.append("    rw [← hn1, ← hn2]; exact (abs_norm_sub_norm_le _ _).trans hW")
    T.append("  have hlo : %s ≤ mu3 := by" % r_(mu3lo0))
    T.append("    apply le_of_cube_le hmu3.le")
    T.append("    have := (abs_le.mp hm3a).1")
    T.append("    have h2 : (%s) ^ 3 ≤ %s ^ 3 - %s := by norm_num" % (r_(mu3lo0), r_(MU3), r_(epsW)))
    T.append("    linarith")
    T.append("  have hmu3b : |mu3 - %s| ≤ %s := by" % (r_(MU3), r_(RM["mu3"])))
    T.append("    have h := cube_real_near_lo mu3 %s %s %s (by norm_num) hlo (by norm_num) hm3a" % (r_(MU3), r_(mu3lo0), r_(epsW)))
    T.append("    exact h.trans (by norm_num)")
    T.append("  have hz_mu3 : ‖(mu3 : ℂ) - toI ⟨%s, (0 : ℚ)⟩‖ ≤ ((%s : ℚ) : ℝ) := by" % (q(MU3), q(RM["mu3"])))
    T.append("    rw [norm_real_sub_toI]; push_cast; linarith [hmu3b]")
    T.append("  -- v")
    T.append("  have hG := %s" % tG)
    Gz = lean_expr(DG.F, DG.z, ["(mu3 : ℂ)", "u", "(mu2 : ℂ)"])
    T.append("  have hBG : (ddmBG %s : ℚ) ≤ %s := by decide +kernel" % (lit_list_q(mgG), q(BG)))
    T.append("  have hGid : (v ^ 2 - 1) * (u ^ 2 + (mu2 : ℂ)) = -(%s) := by linear_combination h_b2" % Gz)
    T.append("  have hu2m : %s ≤ ‖u ^ 2 + (mu2 : ℂ)‖ := by" % r_(u2mu2))
    T.append("    have hc : ‖(%s) ^ 2 + ((%s : ℝ) : ℂ)‖ = %s := by" % (U, r_(MU2), r_(MU2 - T0 ** 2)))
    T.append("      rw [show (%s) ^ 2 + ((%s : ℝ) : ℂ) = ((%s : ℝ) : ℂ) by apply Complex.ext <;> simp [toI, sq, Complex.mul_re, Complex.mul_im] <;> norm_num]" % (U, r_(MU2), r_(MU2 - T0 ** 2)))
    T.append("      rw [Complex.norm_real, Real.norm_eq_abs]; norm_num")
    T.append("    have h2U : ‖(2 : ℂ) * %s‖ = %s := by rw [norm_mul, hucn]; norm_num" % (U, r_((2 * T0))))
    T.append("    have h1 : ‖u + %s‖ ≤ %s + %s := by" % (U, r_((2 * T0)), r_(d)))
    T.append("      calc ‖u + %s‖ = ‖(u - %s) + 2 * %s‖ := by congr 1; ring" % (U, U, U))
    T.append("        _ ≤ ‖u - %s‖ + ‖2 * %s‖ := norm_add_le _ _" % (U, U))
    T.append("        _ ≤ %s + %s := by rw [h2U]; linarith [hu]" % (r_(d), r_((2 * T0))))
    T.append("        _ = %s + %s := by ring" % (r_((2 * T0)), r_(d)))
    T.append("    have hd1 : ‖u ^ 2 - (%s) ^ 2‖ ≤ %s * (%s + %s) := by" % (U, r_(d), r_((2 * T0)), r_(d)))
    T.append("      rw [show u ^ 2 - (%s) ^ 2 = (u - %s) * (u + %s) by ring, norm_mul]" % (U, U, U))
    T.append("      exact mul_le_mul hu h1 (norm_nonneg _) (by norm_num)")
    T.append("    have hd2 : ‖((mu2 : ℝ) : ℂ) - ((%s : ℝ) : ℂ)‖ ≤ %s := by rw [real_norm_sub]; exact hm" % (r_(MU2), r_(DEL)))
    T.append("    have hdiff : ‖((%s) ^ 2 + ((%s : ℝ) : ℂ)) - (u ^ 2 + (mu2 : ℂ))‖ ≤ %s * (%s + %s) + %s := by" % (U, r_(MU2), r_(d), r_((2 * T0)), r_(d), r_(DEL)))
    T.append("      calc ‖((%s) ^ 2 + ((%s : ℝ) : ℂ)) - (u ^ 2 + (mu2 : ℂ))‖ = ‖(u ^ 2 - (%s) ^ 2) + (((mu2 : ℝ) : ℂ) - ((%s : ℝ) : ℂ))‖ := by" % (U, r_(MU2), U, r_(MU2)))
    T.append("            rw [← norm_neg]; congr 1; ring")
    T.append("        _ ≤ ‖u ^ 2 - (%s) ^ 2‖ + ‖((mu2 : ℝ) : ℂ) - ((%s : ℝ) : ℂ)‖ := norm_add_le _ _" % (U, r_(MU2)))
    T.append("        _ ≤ %s * (%s + %s) + %s := add_le_add hd1 hd2" % (r_(d), r_((2 * T0)), r_(d), r_(DEL)))
    T.append("    have h3 := norm_sub_norm_le ((%s) ^ 2 + ((%s : ℝ) : ℂ)) (u ^ 2 + (mu2 : ℂ))" % (U, r_(MU2)))
    T.append("    rw [hc] at h3")
    T.append("    have h4 : %s - (%s * (%s + %s) + %s) ≤ %s := by norm_num" % (r_(MU2 - T0 ** 2), r_(d), r_((2 * T0)), r_(d), r_(DEL), r_(u2mu2)))
    T.append("    linarith")
    T.append("  have hs : ‖v ^ 2 - 1‖ ≤ %s := by" % r_(RS))
    T.append("    have h1 : ‖v ^ 2 - 1‖ * ‖u ^ 2 + (mu2 : ℂ)‖ ≤ ((%s : ℚ) : ℝ) := by" % q(BG))
    T.append("      rw [← norm_mul, hGid, norm_neg]")
    T.append("      have h0 : toI %s = 0 := toI_zero" % qi(fcG))
    T.append("      rw [h0, sub_zero] at hG")
    T.append("      exact hG.trans (Rat.cast_le.mpr hBG)")
    T.append("    exact (div_bound _ _ _ _ (by norm_num) hu2m (norm_nonneg _) h1).trans (by push_cast; norm_num)")
    T.append("  -- l3 from b1 for any (w, l3') with 1 + mu2 u + mu3 l3' w = 0 and |w - 1| <= Rv")
    T.append("  have hl3step : ∀ w l3' : ℂ, 1 + (mu2 : ℂ) * u + (mu3 : ℂ) * l3' * w = 0 → ‖w - 1‖ ≤ %s → ‖l3' - toI %s‖ ≤ %s := by" % (r_(RM["v"]), qi(L3C), r_(RM["l3"])))
    T.append("    intro w l3' hb hw")
    T.append("    have hz_w : ‖w - toI ⟨(1 : ℚ), (0 : ℚ)⟩‖ ≤ ((%s : ℚ) : ℝ) := by" % q(RM["v"]))
    T.append("      rw [show toI ⟨(1 : ℚ), (0 : ℚ)⟩ = 1 by apply Complex.ext <;> simp [toI]]; push_cast; linarith [hw]")
    T.append("    have hF := %s" % tF)
    Fzz = lean_expr(DF.F, DF.z, ["(mu2 : ℂ)", "u", "(mu3 : ℂ)", "w", "(toI %s)" % qi(L3C)])
    T.append("    have hBF : (ddmBF %s : ℚ) ≤ %s := by decide +kernel" % (lit_list_q(mgF), q(BF)))
    T.append("    have hFid : (mu3 : ℂ) * w * (l3' - toI %s) = -(%s) := by linear_combination hb" % (qi(L3C), Fzz))
    T.append("    have hwn : %s ≤ ‖w‖ := by" % r_(1 - RM["v"]))
    T.append("      have h1 := norm_sub_norm_le (1 : ℂ) w")
    T.append("      rw [norm_one, norm_sub_rev] at h1")
    T.append("      linarith")
    T.append("    have hmw : %s ≤ ‖(mu3 : ℂ) * w‖ := by" % r_((MU3 - RM["mu3"]) * (1 - RM["v"])))
    T.append("      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hmu3]")
    T.append("      have hm' : %s ≤ mu3 := by linarith [(abs_le.mp hmu3b).1]" % r_(MU3 - RM["mu3"]))
    T.append("      calc %s = %s * %s := by norm_num" % (r_((MU3 - RM["mu3"]) * (1 - RM["v"])), r_(MU3 - RM["mu3"]), r_(1 - RM["v"])))
    T.append("        _ ≤ mu3 * ‖w‖ := mul_le_mul hm' hwn (by norm_num) (by linarith)")
    T.append("    have h1 : ‖l3' - toI %s‖ * ‖(mu3 : ℂ) * w‖ ≤ ((%s : ℚ) : ℝ) := by" % (qi(L3C), q(BF)))
    T.append("      rw [mul_comm, ← norm_mul, hFid, norm_neg]")
    T.append("      have h0 : toI %s = 0 := toI_zero" % qi(fcF))
    T.append("      rw [h0, sub_zero] at hF")
    T.append("      exact hF.trans (Rat.cast_le.mpr hBF)")
    T.append("    exact (div_bound _ _ _ _ (by norm_num) hmw (norm_nonneg _) h1).trans (by push_cast; norm_num)")
    T.append("  -- the sign of v")
    T.append("  have hs' : ‖v ^ 2 - (1 : ℂ) ^ 2‖ ≤ %s := by rw [one_pow]; exact hs" % r_(RS))
    T.append("  rcases sq_loc v 1 1 %s (by norm_num) (by simp) hs' with hv1 | hv1" % r_(RS))
    T.append("  · have hv : ‖v - 1‖ ≤ %s := by" % r_(RM["v"]))
    T.append("      have h := sq_refine v 1 1 (%s / 1) %s (by simp) hv1 (by norm_num) hs'" % (r_(RS), r_(RS)))
    T.append("      exact h.trans (by norm_num)")
    T.append("    have hl3b := hl3step v l3 h_b1 hv")
    T.append("    have hre : |l3.re - %s| ≤ %s := by" % (r_(L3C[0]), r_(RM["l3"])))
    T.append("      have h := abs_re_le (l3 - toI %s)" % qi(L3C))
    T.append("      rw [Complex.sub_re, toI_re] at h")
    T.append("      push_cast at h")
    T.append("      exact h.trans hl3b")
    T.append("    have hx := abs_le.mp hre")
    T.append("    have hrr := r_range l3.re r %s %s %s %s (by linarith [hx.1]) (by linarith [hx.2]) (by norm_num) (by norm_num) hr hr3" % (
        r_(xlo), r_(xhi), r_(rlo), r_(rhi)))
    T.append("      (by norm_num) (by norm_num) (by norm_num) (by norm_num)")
    T.append("    have hW' := W_lower r %s %s %s hrr.1 hrr.2 (by norm_num) (by norm_num) (by norm_num)" % (r_(rlo), r_(rhi), r_(Wlo)))
    T.append("    have hA := alpha3_lower_Q1 alpha zeta r %s %s hr hal2 hzt3 hW' (by norm_num) (by norm_num) (by norm_num) (by norm_num)" % (r_(Wlo), r_(m3)))
    T.append("    refine ⟨hmu3b, hv, hs, hl3b, ?_⟩")
    T.append("    linarith [hA]")
    T.append("  · exfalso")
    T.append("    have hb' : 1 + (mu2 : ℂ) * u + (mu3 : ℂ) * (-l3) * (-v) = 0 := by linear_combination h_b1")
    T.append("    have hs2 : ‖(-v) ^ 2 - (1 : ℂ) ^ 2‖ ≤ %s := by rw [neg_sq]; exact hs'" % r_(RS))
    T.append("    have hv1' : ‖-v - 1‖ ≤ %s / 1 := by rw [show -v - 1 = -(v + 1) by ring, norm_neg]; exact hv1" % r_(RS))
    T.append("    have hv : ‖-v - 1‖ ≤ %s := (sq_refine (-v) 1 1 (%s / 1) %s (by simp) hv1' (by norm_num) hs2).trans (by norm_num)" % (
        r_(RM["v"]), r_(RS), r_(RS)))
    T.append("    have hl3b := hl3step (-v) (-l3) hb' hv")
    T.append("    have him := abs_im_le (-l3 - toI %s)" % qi(L3C))
    T.append("    rw [Complex.sub_im, Complex.neg_im, toI_im] at him")
    T.append("    push_cast at him")
    T.append("    have := (abs_le.mp (him.trans hl3b)).2")
    T.append("    linarith")
    LL.append("\n".join(T))
    LL.append("\nend\n\nend %s.Q1Fr\n\n#print axioms %s.Q1Fr.front\n" % (NB, NB))
    open(QBM.mod_path(BALL, "Front"), "w").write("\n".join(LL))
    out = {"RM": {k: str(v) for k, v in RM.items()}, "BE": str(BE), "epsW": str(epsW), "rmu3": str(rmu3), "RS": str(RS), "rv": str(rv),
           "rl3": str(rl3), "rlo": str(rlo), "rhi": str(rhi), "Wlo": str(Wlo), "m3": str(m3), "Amin": str(Amin),
           "T0": str(T0), "DEXP": DEXP, "DRAT": str(DRAT), "tag": BALL["tag"]}
    json.dump(out, open(BALL["RDIR"] + "/front.json", "w"), indent=0)
    print("wrote %s.Ddm, %s.Front" % (MB, MB), flush=True)


if __name__ == "__main__":
    main()
    print("done")
