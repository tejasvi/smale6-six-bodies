import PE2
import CB
import RD
import HB2

set_option autoImplicit false

/-!
# HC.lean: the program at the kites with `H = 0`, first solution and cubic number

`St`: the first stages of the program at a kite (`st_of`: from `IsKit`, `IsKitE`). `pcq`: the columns of `col` (the first part of the proof of `pc` in RD.lean).
* `first_prog`: the stage `so` is the vector of the first solution (times `theta`); `disp_prog`: the stage `di` is the displacement of a vector in the gauge `dz_2 = 0`.
* `first_sol`: the full proof's solution in the gauge `dz_2 = 0` in the numbers of the frame. `K0_prog`: `36 K M^2 K0 = theta^3 s^5 Th`.
-/

namespace KSL

open KS

/-- the columns `Q (., F2)` and `Q (., z)`, `z = F3 + om Xw + al Xa` -/
structure PQ (k : KD) (g : SForm ℝ) (c : SCol ℝ) : Prop where
  wD : c.wD = k.t0 * k.T ^ 2 * g.Dh
  f2 : c.f2 = k.F2.e01
  z : k.comb 0 c.om c.al 0 1 = ⟨c.f3, c.r3, c.j3, 0, 0, 0, 0, c.om, c.al⟩
  p0 : k.T * k.Q k.F2 k.Xe = k.K * c.a0
  p1 : k.T * k.Q k.F2 k.Xw = k.K * c.a1
  p2 : k.Q k.F2 k.Xa = k.K * c.a2
  s0 : k.T * k.Q (k.comb 0 c.om c.al 0 1) k.Xe = k.K * c.b0
  s1 : k.T * k.Q (k.comb 0 c.om c.al 0 1) k.Xw = k.K * c.b1
  s2 : k.Q (k.comb 0 c.om c.al 0 1) k.Xa = k.K * c.b2

theorem pcq {k : KD} {xi S : ℝ} {q : SKit ℝ} {l : SKitE ℝ} {f : SPrF ℝ} {j : SPrK ℝ} {a : SPrM ℝ} {g : SForm ℝ} {c : SCol ℝ} (h : Fx k xi S) (hq : IsKit k q) (hl : IsKitE k l)
    (hf : PF k S f) (hj : PK k xi f j) (ha : PM k f j a) (hg : PG k q g) (e : Ecol q l f j a g c) : PQ k g c := by
  have hE : k.E * k.E⁻¹ = 1 := mul_inv_cancel₀ h.E0.ne'
  have hB : k.B2 * k.B2⁻¹ = 1 := mul_inv_cancel₀ h.B2.ne'
  have hv : k.v * k.v⁻¹ = 1 := mul_inv_cancel₀ k.hv
  have hK := hg.Kka
  have r2 := hl.R2
  have l2 := hl.L2
  -- the numbers of `col`
  have iv : c.iv = k.v⁻¹ := by rw [e.iv, hq.v]
  have TK : c.TK = 1 / 2 * (k.T * k.K * (k.B2 * k.B3)) := by rw [e.TK, hq.T, hf.K, hg.BB]
  have SB : c.SB = k.K * (k.S22 * (k.B3 * k.B3)) := by rw [e.SB, hf.K, hq.S22, hq.B3]
  have cc : c.cc = 12 * (k.t0 * q.ka * k.E⁻¹) := by rw [e.cc, hg.t0, hg.iE]
  have TL : c.TL = k.T * l.L2 := by rw [e.TL, hq.T]
  have hh : c.h = k.X3 - k.B3 * k.B2⁻¹ * k.T := by rw [e.h, hj.X3, hg.x, hq.T]
  have gg : c.gg = k.u * k.v⁻¹ := by rw [e.gg, hq.u, iv]
  have f2 : c.f2 = -(1 / 2 * (k.m * (1 + k.x2 * k.x2))) := by rw [e.f2, ha.m, hj.x2]
  have f3 : c.f3 = -(1 / 2 * (k.n * (c.h * c.h + k.B3 * k.B2⁻¹ * (k.B3 * k.B2⁻¹)))) := by rw [e.f3, ha.n, hg.x]
  have r3 : c.r3 = -(k.u * k.v⁻¹ * (k.B3 * k.B2⁻¹)) := by rw [e.r3, gg, hg.x]
  have j3 : c.j3 = k.u * k.v⁻¹ * c.h := by rw [e.j3, gg]
  have om : c.om = -(k.v⁻¹ * k.B2⁻¹) := by rw [e.om, iv, hf.iB2]
  have al : c.al = k.X3 * k.v⁻¹ := by rw [e.al, hj.X3, iv]
  have mu : c.mu = 2 * (k.m * k.u) := by rw [e.mu, ha.m, hq.u]
  have mB : c.mB = 2 * (k.m * k.u) * k.B3 := by rw [e.mB, mu, hq.B3]
  have tuE : c.tuE = k.t0 * k.pi⁻¹ ^ 5 * (1 - k.T ^ 2) * k.E⁻¹ := by rw [e.tuE, hg.tk, hg.us, hg.iE]
  have tB : c.tB = k.t0 * k.pi⁻¹ ^ 5 * (k.B2 + k.B3) := by rw [e.tB, hg.tk, hg.Bs]
  have tT : c.tT = 2 * (k.t0 * k.pi⁻¹ ^ 5 * k.T * k.E⁻¹) := by rw [e.tT, hg.tk, hq.T, hg.iE]
  have ao : c.ao = c.al + 1 / 2 * (k.T * k.K * (k.B2 * k.B3)) * c.om := by rw [e.ao, TK]
  -- the vector `z = F3 - Xw / (v B2) + (X3 / v) Xa`
  have hz : k.comb 0 c.om c.al 0 1 = ⟨c.f3, c.r3, c.j3, 0, 0, 0, 0, c.om, c.al⟩ := by
    have h5 : 2 * k.t0 * k.v⁻¹ * k.B2 = -(k.n * k.E * (k.B2 - k.B3)) := by
      linear_combination k.v⁻¹ * h.nv - (k.n * k.E * (k.B2 - k.B3)) * hv
    have hx3 := k.hx3
    simp only [KD.comb, KD.Xe, KD.Xw, KD.Xa, KD.F2, KD.F3, KD.Vec.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [f3, hh, om, al, hx3]
      have h6 : k.E = 1 + k.T ^ 2 := rfl
      linear_combination ((-(k.B2⁻¹ * (k.B2 + k.B3)) + 2 * k.X3 * k.T * k.E⁻¹) * k.B2⁻¹ / 2) * h5 - ((-(k.B2⁻¹ * (k.B2 + k.B3)) + 2 * k.X3 * k.T * k.E⁻¹) * k.t0 * k.v⁻¹) * hB -
        (k.n * k.X3 * k.T * k.B2⁻¹ * (k.B2 - k.B3)) * hE + (k.n / 2 * (k.E * (k.B2 * k.B2⁻¹ + 1) - 2 * k.X3 * k.T)) * hB + (k.n / 2 * (1 - k.B2⁻¹ ^ 2 * k.B3 ^ 2)) * h6
    · rw [r3, om]; ring
    · rw [j3, hh, om, al]; ring
    · rw [om]; linear_combination -(k.B2 * k.B2⁻¹) * hv - hB
    · rw [om, al, hx3]; linear_combination -(k.B2 * k.B2⁻¹ * k.T) * hv - k.T * hB + k.X3 * hv
    · ring
    · ring
    · ring
    · ring
  -- the products with `F2`
  obtain ⟨a0, ha0⟩ : ∃ t, t = c.tuE * c.f2 + c.mu * (l.R2 + j.x2 * c.TL) := ⟨_, rfl⟩
  obtain ⟨a1, ha1⟩ : ∃ t, t = c.tB * c.f2 + c.mB * ((1 + q.T * j.x2) * l.R2 + (j.x2 - q.T) * c.TL) := ⟨_, rfl⟩
  have ea0 : c.a0 = k.T * a0 := by rw [e.a0, ha0, hq.T]
  have ea1 : c.a1 = k.T * a1 := by rw [e.a1, ha1, hq.T]
  have p0 : k.Q k.F2 k.Xe = k.K * a0 := by
    simp only [KD.Q, KD.AC, KD.Xe, KD.F2]
    rw [← r2, ← l2, ha0, tuE, f2, mu, TL, hj.x2]; ring
  have p1 : k.Q k.F2 k.Xw = k.K * a1 := by
    simp only [KD.Q, KD.AC, KD.Xw, KD.F2]
    rw [← r2, ← l2, ha1, tB, f2, mB, TL, hj.x2, hq.T]; ring
  have p2 : k.Q k.F2 k.Xa = k.K * c.a2 := by
    simp only [KD.Q, KD.AC, KD.Xa, KD.F2]
    rw [← r2, ← l2, e.a2, tT, f2, mu, TL, hj.x2]; ring
  -- the products with `z`
  obtain ⟨b0, hb0⟩ : ∃ t, t = c.tuE * c.f3 + c.mu * (c.r3 * l.R2 - c.j3 * c.TL) + c.cc * (q.T * c.ao) := ⟨_, rfl⟩
  obtain ⟨b1, hb1⟩ : ∃ t, t = c.tB * c.f3 + c.mB * ((c.r3 - q.T * c.j3) * l.R2 - (c.j3 + q.T * c.r3) * c.TL) - c.cc * (c.TK * c.al - c.SB * c.om) := ⟨_, rfl⟩
  have eb0 : c.b0 = k.T * b0 := by rw [e.b0, hb0, hq.T]
  have eb1 : c.b1 = k.T * b1 := by rw [e.b1, hb1, hq.T]
  obtain ⟨z, hzd⟩ : ∃ z, z = k.comb 0 c.om c.al 0 1 := ⟨_, rfl⟩
  have s0 : k.Q z k.Xe = k.K * b0 := by
    rw [hzd, hz]
    simp only [KD.Q, KD.AC, KD.Xe]
    rw [← r2, ← l2, hb0, tuE, mu, TL, cc, ao, hq.T]
    linear_combination -(12 * k.t0 * k.E⁻¹ * k.T * (c.al + 1 / 2 * (k.T * k.K * (k.B2 * k.B3)) * c.om)) * hK
  have s1 : k.Q z k.Xw = k.K * b1 := by
    rw [hzd, hz]
    simp only [KD.Q, KD.AC, KD.Xw]
    rw [← r2, ← l2, hb1, tB, mB, TL, cc, TK, SB, hq.T]
    linear_combination (12 * k.t0 * k.E⁻¹ * (1 / 2 * (k.T * k.K * (k.B2 * k.B3)) * c.al - k.K * (k.S22 * (k.B3 * k.B3)) * c.om)) * hK
  have s2 : k.Q z k.Xa = k.K * c.b2 := by
    rw [hzd, hz]
    simp only [KD.Q, KD.AC, KD.Xa]
    rw [← r2, ← l2, e.b2, tT, mu, TL, cc, ao]
    linear_combination (12 * k.t0 * k.E⁻¹ * (c.al + 1 / 2 * (k.T * k.K * (k.B2 * k.B3)) * c.om)) * hK
  have wD : c.wD = k.t0 * k.T ^ 2 * g.Dh := by rw [e.wD, hg.t0, hq.s]
  have e2 : c.f2 = k.F2.e01 := by rw [f2]; simp only [KD.F2]; ring
  refine ⟨wD, e2, hz, ?_, ?_, p2, ?_, ?_, ?_⟩
  · rw [p0, ea0]; ring
  · rw [p1, ea1]; ring
  · rw [← hzd, s0, eb0]; ring
  · rw [← hzd, s1, eb1]; ring
  · rw [← hzd, s2]

/-! ### the stage `fr` -/

/-- the numbers of the frame -/
structure PFr (k : KD) (xi : ℝ) (n : SFr ℝ) : Prop where
  th : 3 * n.th = 1
  ip : n.ip = k.pi⁻¹
  ip5 : n.ip5 = k.pi⁻¹ ^ 5
  ip8 : n.ip8 = k.pi⁻¹ ^ 8
  ga : n.ga = k.g⁻¹
  ga8 : n.ga8 = k.g⁻¹ ^ 8
  t3 : n.t3 = k.t3
  eta : n.eta = k.T * k.K - xi
  W2 : n.W2 = k.W2
  W3 : n.W3 = k.W3
  i2 : (k.x2 - k.W2) * n.i2 = 1
  i3 : (k.x3 - k.W3) * n.i3 = 1
  iz2 : k.z2 * n.iz2 = 1
  p2r : n.p2r = k.a2 ^ 2 - k.b2 ^ 2
  p2i : n.p2i = 2 * k.a2 * k.b2
  p3r : n.p3r = k.a3 ^ 2 - k.b3 ^ 2
  p3i : n.p3i = 2 * k.a3 * k.b3
  K23 : 3 * n.K23 = 2 * k.K
  iE : n.iE = k.E⁻¹
  t2 : n.t2 = k.ta
  t3_ : n.t3_ = k.tb

theorem pfr {k : KD} {xi S : ℝ} {q : SKit ℝ} {f : SPrF ℝ} {j : SPrK ℝ} {a : SPrM ℝ} {n : SFr ℝ} (h : Fx k xi S) (h2 : 0 < k.a2) (h3 : 0 < k.a3) (hp : 0 < k.pi) (hq : IsKit k q)
    (hf : PF k S f) (hj : PK k xi f j) (rt : j.rt = 2 * xi - k.T * k.K) (ha : PM k f j a) (e : Efr q f j a k.ta k.tb n) : PFr k xi n := by
  have hpi := k.pi_ne
  have ip : n.ip = k.pi⁻¹ := by
    rw [e.ip, hq.ka, hf.iq, abs_of_pos hp]; unfold KD.K; field_simp; norm_num
  have ga : n.ga = k.g⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    apply mul_right_cancel₀ h.B2.ne'
    rw [e.ga, hq.d]
    linear_combination h.gd + (k.g * (k.B2 - k.B3)) * hf.nu
  have th : 3 * n.th = 1 := by rw [e.th]; norm_num
  have eta : n.eta = k.T * k.K - xi := by rw [e.eta, hj.A, hj.xi]
  have X2 := h.X2
  have X3 := h.X3
  have Y2 := h.Y2
  have Y3 := h.Y3
  have r2 : j.rt * q.B2 = k.x2 - k.W2 := by rw [rt, hq.B2, k.hx2, k.hW2, X2, Y2]; ring
  have r3 : j.rt * q.B3 = k.x3 - k.W3 := by rw [rt, hq.B3, k.hx3, k.hW3, X3, Y3]; ring
  have t2 := ta_mul h2
  have t3 := tb_mul h3
  refine ⟨th, ip, ?_, ?_, ga, ?_, ?_, eta, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, e.t2, e.t3_⟩
  · rw [e.ip5, e.ip4, e.ip2, ip]; ring
  · rw [e.ip8, e.ip4, e.ip2, ip]; ring
  · rw [e.ga8, e.ga4, e.ga2, ga]; ring
  · rw [e.t3, inv_eq_of_mul_eq_one_left hf.g3]; unfold KD.t3; ring
  · rw [e.W2, eta, hq.B2, hq.T, ← Y2]; exact k.hW2.symm
  · rw [e.W3, eta, hq.B3, hq.T, ← Y3]; exact k.hW3.symm
  · rw [e.i2, r2]; exact mul_inv_cancel₀ k.d2_ne
  · rw [e.i3, r3]; exact mul_inv_cancel₀ k.d3_ne
  · rw [e.iz2, ha.z2]; exact mul_inv_cancel₀ (ne_of_gt k.kz2)
  · rw [e.p2r, e.aa2, hq.a2, hq.s]; linear_combination -(k.ta * (k.T * k.a2) + k.b2) * t2
  · rw [e.p2i, e.aa2, hq.a2, hq.T]; linear_combination (2 * k.a2) * t2
  · rw [e.p3r, e.aa3, hq.a3, hq.s]; linear_combination -(k.tb * (k.T * k.a3) + k.b3) * t3
  · rw [e.p3i, e.aa3, hq.a3, hq.T]; linear_combination (2 * k.a3) * t3
  · rw [e.K23, hf.K]; linear_combination (2 * k.K) * th
  · rw [e.iE, hq.E]

/-! ### all first stages together -/

/-- the first stages of the program at a kite `K` -/
structure St (K : KT) (xi : ℝ) (q : SKit ℝ) (l : SKitE ℝ) (f : SPrF ℝ) (j : SPrK ℝ) (a : SPrM ℝ) (r : SPrR ℝ) (g : SForm ℝ) (c : SCol ℝ) (n : SFr ℝ) : Prop where
  hx : Fx K.toKD xi (Real.sqrt K.toKD.S22)
  hp : 0 < K.pi
  a2 : 0 < K.a2
  a3 : 0 < K.a3
  hq : IsKit K.toKD q
  hl : IsKitE K.toKD l
  pF : PF K.toKD (Real.sqrt K.toKD.S22) f
  pJ : PK K.toKD xi f j
  rt : j.rt = 2 * xi - K.T * K.toKD.K
  pA : PM K.toKD f j a
  pR : PR K r
  pG : PG K.toKD q g
  eg : Eform q l f a g
  pQ : PQ K.toKD g c
  ec : Ecol q l f j a g c
  pN : PFr K.toKD xi n

theorem st_of {K : KT} {q : SKit ℝ} {l : SKitE ℝ} (hT : Tyr K.toKD) (hp : 0 < K.pi) (hq : IsKit K.toKD q) (hl : IsKitE K.toKD l) {f : SPrF ℝ} {j : SPrK ℝ} {a : SPrM ℝ} {r : SPrR ℝ}
    {g : SForm ℝ} {c : SCol ℝ} {n : SFr ℝ} (ef : EprF q f) (ej : EprK q f j) (ea : EprM q f j a) (er : EprR j a r) (eg : Eform q l f a g) (ec : Ecol q l f j a g c)
    (en : Efr q f j a K.toKD.ta K.toKD.tb n) : ∃ xi, St K xi q l f j a r g c n := by
  obtain ⟨xi, hx⟩ := facts (br_of_tyr hT)
  have pF := pf hp hx hq ef
  have pJ := pk hx hq pF ej
  have rt : j.rt = 2 * xi - K.T * K.toKD.K := by have h1 := ej.xi; rw [pJ.xi, pJ.A] at h1; linarith
  have pA := pm hx hq pF pJ ea
  have pR := pr pJ pA er
  have pG := pg hx hq hl hp pF pA eg
  exact ⟨xi, hx, hp, hT.a2, hT.a3, hq, hl, pF, pJ, rt, pA, pR, pG, eg, pcq hx hq hl pF pJ pA pG ec, ec, pfr hx hT.a2 hT.a3 hp hq pF pJ rt pA en⟩

variable {K : KT} {xi : ℝ} {q : SKit ℝ} {l : SKitE ℝ} {f : SPrF ℝ} {j : SPrK ℝ} {a : SPrM ℝ} {r : SPrR ℝ} {g : SForm ℝ} {c : SCol ℝ} {n : SFr ℝ}

/-! ### the vector of the first solution -/

/-- `x = theta (e01, r2 + i j2, r3 + i j3, e23)` -/
structure VEq (x : KD.Vec) (θ e1 r2 j2 r3 j3 e4 : ℝ) : Prop where
  e01 : x.e01 = θ * e1
  r02 : x.r02 = θ * r2
  j02 : x.j02 = θ * j2
  r03 : x.r03 = θ * r3
  j03 : x.j03 = θ * j3
  e23 : x.e23 = θ * e4

/-- the three equations of the numbers `C` in the program -/
theorem so_eqs (S : St K xi q l f j a r g c n) {sc : ℝ} {ph : SPhi ℝ} {e : SSo ℝ} (ee : Eso sc q f j c ph n e) :
    e.C0 * K.toKD.Q K.toKD.Xe K.toKD.Xe + e.C1 * K.toKD.Q K.toKD.Xw K.toKD.Xe + e.C2 * K.toKD.Q K.toKD.Xa K.toKD.Xe + e.c4 * K.toKD.Q K.toKD.F2 K.toKD.Xe +
        e.c5 * K.toKD.Q (K.toKD.comb 0 c.om c.al 0 1) K.toKD.Xe = 0 ∧
      e.C0 * K.toKD.Q K.toKD.Xe K.toKD.Xw + e.C1 * K.toKD.Q K.toKD.Xw K.toKD.Xw + e.C2 * K.toKD.Q K.toKD.Xa K.toKD.Xw + e.c4 * K.toKD.Q K.toKD.F2 K.toKD.Xw +
        e.c5 * K.toKD.Q (K.toKD.comb 0 c.om c.al 0 1) K.toKD.Xw = 0 ∧
      e.C0 * K.toKD.Q K.toKD.Xe K.toKD.Xa + e.C1 * K.toKD.Q K.toKD.Xw K.toKD.Xa + e.C2 * K.toKD.Q K.toKD.Xa K.toKD.Xa + e.c4 * K.toKD.Q K.toKD.F2 K.toKD.Xa +
        e.c5 * K.toKD.Q (K.toKD.comb 0 c.om c.al 0 1) K.toKD.Xa = 0 := by
  have hT := K.hT
  have hqT : q.T = K.T := S.hq.T
  have eg := S.eg
  have ec := S.ec
  have Q1 := K.toKD.Q_symm K.toKD.Xw K.toKD.Xe
  have Q2 := K.toKD.Q_symm K.toKD.Xa K.toKD.Xe
  have Q3 := K.toKD.Q_symm K.toKD.Xa K.toKD.Xw
  have a1 : c.d0 * g.ee + c.d1 * g.ew + c.d2 * g.ea = g.Dh * c.a0 := by rw [ec.d0, ec.d1, ec.d2, eg.Dh, eg.c11, eg.c12, eg.c13, eg.c22, eg.c23, eg.c33]; ring
  have a2 : c.d0 * g.ew + c.d1 * g.ww + c.d2 * g.wa = g.Dh * c.a1 := by rw [ec.d0, ec.d1, ec.d2, eg.Dh, eg.c11, eg.c12, eg.c13, eg.c22, eg.c23, eg.c33]; ring
  have a3 : c.d0 * g.ea + c.d1 * g.wa + c.d2 * g.aa = g.Dh * c.a2 := by rw [ec.d0, ec.d1, ec.d2, eg.Dh, eg.c11, eg.c12, eg.c13, eg.c22, eg.c23, eg.c33]; ring
  have b1 : c.e0 * g.ee + c.e1 * g.ew + c.e2 * g.ea = g.Dh * c.b0 := by rw [ec.e0, ec.e1, ec.e2, eg.Dh, eg.c11, eg.c12, eg.c13, eg.c22, eg.c23, eg.c33]; ring
  have b2 : c.e0 * g.ew + c.e1 * g.ww + c.e2 * g.wa = g.Dh * c.b1 := by rw [ec.e0, ec.e1, ec.e2, eg.Dh, eg.c11, eg.c12, eg.c13, eg.c22, eg.c23, eg.c33]; ring
  have b3 : c.e0 * g.ea + c.e1 * g.wa + c.e2 * g.aa = g.Dh * c.b2 := by rw [ec.e0, ec.e1, ec.e2, eg.Dh, eg.c11, eg.c12, eg.c13, eg.c22, eg.c23, eg.c33]; ring
  have h4 : e.c4 = e.A * (K.toKD.t0 * K.T ^ 2 * g.Dh) := by rw [ee.c4, S.pQ.wD]
  have h5 : e.c5 = e.B * (K.toKD.t0 * K.T ^ 2 * g.Dh) := by rw [ee.c5, S.pQ.wD]
  have p0 := S.pQ.p0
  have p1 := S.pQ.p1
  have p2 := S.pQ.p2
  have s0 := S.pQ.s0
  have s1 := S.pQ.s1
  have s2 := S.pQ.s2
  refine ⟨?_, ?_, ?_⟩
  · apply mul_left_cancel₀ hT
    rw [Q1, Q2, S.pG.ee, S.pG.ew, S.pG.ea, ee.C0, ee.C1, ee.C2, hqT, h4, h5]
    linear_combination (e.A * (K.toKD.t0 * K.T ^ 2 * g.Dh)) * p0 + (e.B * (K.toKD.t0 * K.T ^ 2 * g.Dh)) * s0 - (K.toKD.K * K.toKD.t0 * K.T ^ 2) * (e.A * a1 + e.B * b1)
  · apply mul_left_cancel₀ hT
    rw [Q3, S.pG.ew, S.pG.ww, S.pG.wa, ee.C0, ee.C1, ee.C2, hqT, h4, h5]
    linear_combination (e.A * (K.toKD.t0 * K.T ^ 2 * g.Dh)) * p1 + (e.B * (K.toKD.t0 * K.T ^ 2 * g.Dh)) * s1 - (K.toKD.K * K.toKD.t0 * K.T ^ 2) * (e.A * a2 + e.B * b2)
  · rw [S.pG.ea, S.pG.wa, S.pG.aa, ee.C0, ee.C1, ee.C2, hqT, h4, h5]
    linear_combination (e.A * (K.toKD.t0 * K.T ^ 2 * g.Dh)) * p2 + (e.B * (K.toKD.t0 * K.T ^ 2 * g.Dh)) * s2 - (K.toKD.K * K.toKD.t0 * K.T ^ 2) * (e.A * a3 + e.B * b3)

/-- **the stage `so` is the first solution**: a vector with the forcing `theta la (F2, F3)` in the rows W, `a_ = F2 B3`, `b_ = F3 B2` -/
theorem first_prog (S : St K xi q l f j a r g c n) (hD : K.toKD.D3 ≠ 0) {sc : ℝ} {ph : SPhi ℝ} {e : SSo ℝ} (ee : Eso sc q f j c ph n e) {F2 F3 : ℝ} (ha : ph.a_ = F2 * K.toKD.B3)
    (hb : ph.b_ = F3 * K.toKD.B2) {x : KD.Vec} {d b ρ d' b' ρ' θ f0 : ℝ} (hx : K.toKD.IsX x d b ρ d' b' ρ')
    (hr : KD.RowsG K.toKD x (θ * (e.la * F2)) (θ * (e.la * F3)) f0 0 0 0) : VEq x θ e.e01 e.r2 e.j2 e.r3 e.j3 e.e23 := by
  obtain ⟨q1, q2, q3⟩ := so_eqs S ee
  have hz := S.pQ.z
  have r2 : j.rt * K.toKD.B2 = K.x2 - K.W2 := by rw [S.rt, K.toKD.hx2, K.toKD.hW2, S.hx.X2, S.hx.Y2]; ring
  have r3 : j.rt * K.toKD.B3 = K.x3 - K.W3 := by rw [S.rt, K.toKD.hx3, K.toKD.hW3, S.hx.X3, S.hx.Y3]; ring
  have hc4 : 2 * (K.x2 - K.W2) * e.c4 = e.la * F2 := by rw [ee.la, ee.c4, ee.A, ha, S.hq.B2, S.hq.B3, ← r2]; ring
  have hc5 : 2 * (K.x3 - K.W3) * e.c5 = e.la * F3 := by rw [ee.la, ee.c5, ee.B, hb, S.hq.B2, S.hq.B3, ← r3]; ring
  have hy : KD.Fpart K.toKD (θ * (e.la * F2)) (θ * (e.la * F3)) f0 0 0 0 (θ * (e.c4 * K.toKD.F2.e01 + e.c5 * K.toKD.F3.e01)) (θ * e.c4) (θ * -(e.c4 * K.x2)) (θ * e.c5) (θ * -(e.c5 * K.x3)) := by
    refine ⟨by ring, by linear_combination -θ * hc4, by ring, by linear_combination -θ * hc5, Or.inr ?_⟩
    simp only [KD.F2, KD.F3]; ring
  have hv : KD.yV (θ * (e.c4 * K.toKD.F2.e01 + e.c5 * K.toKD.F3.e01)) (θ * e.c4) (θ * -(e.c4 * K.x2)) (θ * e.c5) (θ * -(e.c5 * K.x3)) = K.toKD.comb 0 0 0 (θ * e.c4) (θ * e.c5) := by
    simp only [KD.yV, KD.comb, KD.Xe, KD.Xw, KD.Xa, KD.F2, KD.F3, KD.Vec.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have hC : KD.Csol K.toKD (θ * e.C0) (θ * (e.C1 + e.c5 * c.om)) (θ * (e.C2 + e.c5 * c.al)) (θ * (e.c4 * K.toKD.F2.e01 + e.c5 * K.toKD.F3.e01)) (θ * e.c4) (θ * -(e.c4 * K.x2)) (θ * e.c5) (θ * -(e.c5 * K.x3)) := by
    rw [KD.Q_comb] at q1 q2 q3
    constructor <;> rw [hv, KD.Q_comb]
    · linear_combination θ * q1
    · linear_combination θ * q2
    · linear_combination θ * q3
  have h := KD.rep_solve hD hx hr hy hC
  have hh := S.pQ.f2
  simp only [KD.comb, KD.Vec.mk.injEq] at hz
  obtain ⟨z1, z2, z3, z4, z5, -, -, -, -⟩ := hz
  have hE : K.toKD.E * K.toKD.E⁻¹ = 1 := mul_inv_cancel₀ S.hx.E0.ne'
  constructor
  · rw [h.e01, ee.e01, hh, ← z1, ee.tE, S.pF.t0, S.pN.iE, S.hq.s, S.hq.B2, S.hq.B3, S.hq.T]
    simp only [KD.Xe, KD.Xw, KD.Xa]; ring
  · rw [h.r02, ee.r2, ← z2, ee.uB, S.hq.u, S.hq.B3]
    simp only [KD.Xe, KD.Xw, KD.Xa, KD.F2, KD.F3]; ring
  · rw [h.j02, ee.j2, ← z3, ee.uB, S.hq.u, S.hq.B3, S.hq.T, S.pJ.x2]
    simp only [KD.Xe, KD.Xw, KD.Xa, KD.F2, KD.F3]; ring
  · rw [h.r03, ee.r3, ee.vB, S.hq.v, S.hq.B2]
    simp only [KD.Xe, KD.Xw, KD.Xa, KD.F2, KD.F3] at z4 ⊢; linear_combination (θ * e.c5) * z4
  · rw [h.j03, ee.j3, ee.vB, S.hq.v, S.hq.B2, S.hq.T]
    simp only [KD.Xe, KD.Xw, KD.Xa, KD.F2, KD.F3] at z5 ⊢; linear_combination (θ * e.c5) * z5
  · rw [h.e23, ee.e23, S.pN.t3]; ring

/-- **the stage `di` is the displacement** of a vector in the gauge `dz_2 = 0` (first and second solution) -/
theorem disp_prog (S : St K xi q l f j a r g c n) {e1 r2 j2 r3 j3 e4 θ : ℝ} {o : SDi ℝ} (ed : Edi e1 r2 j2 r3 j3 q l f j a n o) {x : KD.Vec} {d b ρ d' b' ρ' : ℝ}
    (hx : K.toKD.IsX x d b ρ d' b' ρ') (hv : VEq x θ e1 r2 j2 r3 j3 e4) (hg : (2 + K.n) * d = K.n * b) :
    d = θ * o.a_ ∧ b = θ * o.b_ ∧ ρ = θ * o.q ∧ d' = θ * o.a1 ∧ b' = θ * o.b1 ∧ ρ' = θ * o.q1 := by
  have ip : K.pi * K.pi⁻¹ = 1 := mul_inv_cancel₀ K.toKD.pi_ne
  have ip5 : K.pi ^ 5 * K.pi⁻¹ ^ 5 = 1 := by rw [← mul_pow, ip, one_pow]
  have T2 : o.TL2 = KD.k5i K.a2 K.b2 := by rw [ed.TL2, S.hq.T]; exact S.hl.L2
  have T3 : o.TL3 = KD.k5i K.a3 K.b3 := by rw [ed.TL3, S.hq.T]; exact S.hl.L3
  have R2 := S.hl.R2
  have R3 := S.hl.R3
  have th := S.pN.th
  have k23 := S.pN.K23
  obtain ⟨v1, v2, v3, v4, v5⟩ := KD.disp_vals hx (s := θ * o.s01) (S2 := θ * o.S2) (U2 := θ * o.U2) (S3 := θ * o.S3) (U3 := θ * o.U3)
    (by rw [ed.s01, hv.e01, S.pF.K, S.pN.ip5]; linear_combination -(θ * K.toKD.K * e1) * ip5 - (θ * K.toKD.K * e1 * K.pi ^ 5 * K.pi⁻¹ ^ 5) * th)
    (by rw [ed.S2, hv.r02, hv.j02, T2, R2]; linear_combination (θ * (r2 * KD.k5r K.a2 K.b2 - j2 * KD.k5i K.a2 K.b2)) * k23)
    (by rw [ed.U2, hv.r02, hv.j02, T2, R2]; linear_combination (θ * (r2 * KD.k5i K.a2 K.b2 + j2 * KD.k5r K.a2 K.b2)) * k23)
    (by rw [ed.S3, hv.r03, hv.j03, T3, R3]; linear_combination (θ * (r3 * KD.k5r K.a3 K.b3 - j3 * KD.k5i K.a3 K.b3)) * k23)
    (by rw [ed.U3, hv.r03, hv.j03, T3, R3]; linear_combination (θ * (r3 * KD.k5i K.a3 K.b3 + j3 * KD.k5r K.a3 K.b3)) * k23)
  have i2 := S.pN.i2
  have i3 := S.pN.i3
  have iz := S.pN.iz2
  have eT : d + K.x2 * ρ = θ * o.aT := by rw [ed.aT, S.pJ.x2]; linear_combination n.i2 * v2 - (d + K.x2 * ρ) * i2
  have eT' : b + K.x3 * ρ = θ * o.bT := by rw [ed.bT, S.pJ.x3]; linear_combination n.i3 * v3 - (b + K.x3 * ρ) * i3
  have hz : K.toKD.z2 = (2 + K.n) * K.x2 - K.n * K.x3 := by unfold KD.z2; ring
  have eq : ρ = θ * o.q := by
    rw [ed.q, S.pA.n]
    rw [hz] at iz
    linear_combination -ρ * iz + (n.iz2 * (2 + K.n)) * eT - (n.iz2 * K.n) * eT' - n.iz2 * hg
  refine ⟨?_, ?_, eq, ?_, ?_, ?_⟩
  · rw [ed.a_, S.pJ.x2]; linear_combination eT - K.x2 * eq
  · rw [ed.b_, S.pJ.x3]; linear_combination eT' - K.x3 * eq
  · rw [v4, ed.a1, S.pJ.x2, S.pN.W2]; linear_combination -eT + K.W2 * eq
  · rw [v5, ed.b1, S.pJ.x3, S.pN.W3]; linear_combination -eT' + K.W3 * eq
  · rw [ed.q1]; linear_combination v1 - eq

end KSL

#print axioms KSL.pcq
#print axioms KSL.st_of
#print axioms KSL.first_prog
#print axioms KSL.disp_prog
