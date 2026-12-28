import RB

set_option autoImplicit false

/-!
# RD.lean: the form of the program is the form `Q` of the kite

`pg`: the entries of `form` are `Q (X, Y) / (K t0)` on `(Xe, Xw, Xa / T)`; `D3_eq`: `D3 = (K t0)^3 T^2 Dh`.
`pc`: `col` gives the bordered determinants: `N (F2, F2)`, `N (F2, F3)`, `N (F3, F3)` are `K^4 t0^2` times `n22, n23, n33`
(the column `F3` is replaced by `F3 - Xw / (v B2) + (X3 / v) Xa`, whose components 03 and 23 vanish).
-/

namespace KSL

open KS

/-! ### the entries -/

structure PG (k : KD) (q : SKit ℝ) (g : SForm ℝ) : Prop where
  t0 : g.t0 = k.t0
  k1 : g.k1 = k.pi⁻¹ ^ 5
  iE : g.iE = k.E⁻¹
  x : g.x = k.B3 * k.B2⁻¹
  tk : g.tk = k.t0 * k.pi⁻¹ ^ 5
  us : g.us = 1 - k.T ^ 2
  Bs : g.Bs = k.B2 + k.B3
  BB : g.BB = k.B2 * k.B3
  Kka : k.K * q.ka = 1
  ee : k.Q k.Xe k.Xe = k.K * k.t0 * g.ee
  ew : k.Q k.Xe k.Xw = k.K * k.t0 * g.ew
  ea : k.Q k.Xe k.Xa = k.K * k.t0 * (k.T * g.ea)
  ww : k.Q k.Xw k.Xw = k.K * k.t0 * g.ww
  wa : k.Q k.Xw k.Xa = k.K * k.t0 * (k.T * g.wa)
  aa : k.Q k.Xa k.Xa = k.K * k.t0 * (k.T ^ 2 * g.aa)

theorem pg {k : KD} {xi S : ℝ} {q : SKit ℝ} {l : SKitE ℝ} {f : SPrF ℝ} {j : SPrK ℝ} {a : SPrM ℝ} {g : SForm ℝ} (h : Fx k xi S) (hq : IsKit k q) (hl : IsKitE k l)
    (hp : 0 < k.pi) (hf : PF k S f) (ha : PM k f j a) (e : Eform q l f a g) : PG k q g := by
  have io : f.om * f.om⁻¹ = 1 := mul_inv_cancel₀ hf.om0.ne'
  have hE : k.E * k.E⁻¹ = 1 := mul_inv_cancel₀ h.E0.ne'
  have hd : (k.B2 - k.B3) * (k.B2 - k.B3)⁻¹ = 1 := mul_inv_cancel₀ h.d.ne'
  have hB : k.B2 * k.B2⁻¹ = 1 := mul_inv_cancel₀ h.B2.ne'
  have hK : k.K * k.K⁻¹ = 1 := mul_inv_cancel₀ h.K0.ne'
  have hpi : k.pi * k.pi⁻¹ = 1 := mul_inv_cancel₀ k.pi_ne
  have ka : q.ka = k.K⁻¹ := by rw [hq.ka, one_div]
  have t0 : g.t0 = k.t0 := by
    rw [e.t0, hq.u, hq.v, hq.E, ha.io]; linear_combination -f.om⁻¹ * hf.t0om + k.t0 * io
  have k1 : g.k1 = k.pi⁻¹ ^ 5 := by
    have h1 : k.K⁻¹ = k.pi⁻¹ ^ 2 / 4 := by unfold KD.K; rw [mul_inv, inv_pow]; ring
    rw [e.k1, ka, hf.iq, abs_of_pos hp, h1]; linear_combination k.pi⁻¹ ^ 5 * hpi
  have iE : g.iE = k.E⁻¹ := by rw [e.iE, hq.E]
  have id : g.id = (k.B2 - k.B3)⁻¹ := by rw [e.id, hq.d]
  have x : g.x = k.B3 * k.B2⁻¹ := by rw [e.x, hq.B3, hf.iB2]
  have tk : g.tk = k.t0 * k.pi⁻¹ ^ 5 := by rw [e.tk, t0, k1]
  have us : g.us = 1 - k.T ^ 2 := by rw [e.us, hq.s]
  have uE : g.uE = (1 - k.T ^ 2) * k.E⁻¹ := by rw [e.uE, us, iE]
  have Bs : g.Bs = k.B2 + k.B3 := by rw [e.Bs, hq.B2, hq.B3]
  have BB : g.BB = k.B2 * k.B3 := by rw [e.BB, hq.B2, hq.B3]
  have P2 : g.P2 = 4 * (k.E⁻¹ * (k.B2 - k.B3)⁻¹) * (k.u * k.B3) := by rw [e.P2, e.w, iE, id, hq.u, hq.B3]
  have P3 : g.P3 = 4 * (k.E⁻¹ * (k.B2 - k.B3)⁻¹) * (k.v * k.B2) := by rw [e.P3, e.w, iE, id, hq.v, hq.B2]
  have h1 : 2 * k.m * k.u ^ 2 = k.t0 * g.P2 := by
    rw [P2]
    linear_combination (2 * k.u * k.E⁻¹ * (k.B2 - k.B3)⁻¹) * h.mu - (2 * k.m * k.u ^ 2 * (k.B2 - k.B3) * (k.B2 - k.B3)⁻¹) * hE - (2 * k.m * k.u ^ 2) * hd
  have h2 : 2 * k.n * k.v ^ 2 = -(k.t0 * g.P3) := by
    rw [P3]
    linear_combination (2 * k.v * k.E⁻¹ * (k.B2 - k.B3)⁻¹) * h.nv - (2 * k.n * k.v ^ 2 * (k.B2 - k.B3) * (k.B2 - k.B3)⁻¹) * hE - (2 * k.n * k.v ^ 2) * hd
  have hS : k.S22 * k.g ^ 2 * (k.B2 - k.B3) ^ 2 = k.B2 ^ 2 := by
    rw [← h.S2]; linear_combination (k.g * S * (k.B2 - k.B3) + k.B2) * h.gd
  have h03 : k.t0 * (k.g ^ 3 - 1) = k.u * k.v * k.E := k.t03
  have h4 : k.m * k.n / k.g ^ 5 * (k.t3 * k.t3) = -(4 * k.t0 * (f.om * (k.S22 * (k.B3 * k.B2⁻¹))) * k.E⁻¹) := by
    rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 5 k.g_ne)]
    apply mul_right_cancel₀ (pow_ne_zero 2 h.d.ne')
    change k.m * k.n * ((k.g ^ 3 - 1) * (k.g ^ 3 - 1)) * (k.B2 - k.B3) ^ 2 = _
    linear_combination (k.n * (k.g ^ 3 - 1) * (k.B2 - k.B3)) * h.md + (2 * k.v * k.B3) * h.nd +
      (4 * k.t0 * (k.B3 * k.B2⁻¹) * k.E⁻¹ * k.S22 * k.g ^ 2 * (k.B2 - k.B3) ^ 2) * hf.omg + (4 * k.t0 * (k.B3 * k.B2⁻¹) * k.E⁻¹ * (k.g ^ 3 - 1)) * hS +
      (4 * (k.B3 * k.B2⁻¹) * k.E⁻¹ * k.B2 ^ 2) * h03 + (4 * (k.B3 * k.B2⁻¹) * k.B2 ^ 2 * k.u * k.v) * hE + (4 * k.B2 * k.u * k.v * k.B3) * hB
  have r2 := hl.R2
  have r3 := hl.R3
  have l2 := hl.L2
  have l3 := hl.L3
  have he2 := hl.et2
  have he3 := hl.et3
  rw [← r2, div_eq_mul_inv 2 k.K] at he2
  rw [← r3, div_eq_mul_inv 2 k.K] at he3
  refine ⟨t0, k1, iE, x, tk, us, Bs, BB, by rw [ka]; exact hK, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [KD.Q, KD.AC, KD.Xe]
    rw [← r2, ← l2, ← r3, ← l3, h4, e.ee, tk, uE, iE, x, hq.S22, hq.s, ka]
    linear_combination (k.K * l.R2) * h1 + (k.K * l.R3) * h2 + (12 * k.t0 * k.E⁻¹ * k.T ^ 2) * hK
  · simp only [KD.Q, KD.AC, KD.Xe, KD.Xw]
    rw [← r2, ← l2, ← r3, ← l3, e.ew, e.P2b, e.P3b, e.sL2, e.sL3, tk, uE, iE, Bs, BB, hq.B2, hq.B3, hq.s]
    linear_combination (k.K * k.B3 * (l.R2 - k.T ^ 2 * l.L2)) * h1 + (k.K * k.B2 * (l.R3 - k.T ^ 2 * l.L3)) * h2
  · simp only [KD.Q, KD.AC, KD.Xe, KD.Xa]
    rw [← r2, ← l2, ← r3, ← l3, e.ea, tk, uE, iE, ka]
    linear_combination -(k.K * k.T * l.L2) * h1 - (k.K * k.T * l.L3) * h2 - (12 * k.t0 * k.T * k.E⁻¹) * hK
  · simp only [KD.Q, KD.AC, KD.Xw]
    rw [← r2, ← l2, ← r3, ← l3, e.ww, e.P2b, e.P3b, e.sL2, e.sL3, tk, us, iE, Bs, hq.B2, hq.B3, hq.s, hq.S22]
    linear_combination (k.K * k.B3 ^ 2 * ((1 - k.T ^ 2) * l.R2 - 2 * k.T ^ 2 * l.L2)) * h1 + (k.K * k.B2 ^ 2 * ((1 - k.T ^ 2) * l.R3 - 2 * k.T ^ 2 * l.L3)) * h2
  · simp only [KD.Q, KD.AC, KD.Xw, KD.Xa]
    rw [← r2, ← l2, ← r3, ← l3, e.wa, e.P2b, e.P3b, tk, iE, Bs, BB, hq.B2, hq.B3]
    linear_combination -(k.K * k.T * k.B3 * (l.R2 + l.L2)) * h1 - (k.K * k.T * k.B2 * (l.R3 + l.L3)) * h2
  · simp only [KD.Q, KD.AC, KD.Xa]
    rw [← r2, ← l2, ← r3, ← l3, e.aa, tk, iE, id, hq.B2, hq.B3]
    rw [P2] at h1
    rw [P3] at h2
    linear_combination -(k.K * l.R2) * h1 - (k.K * l.R3) * h2 + (4 * k.K * k.t0 * k.E⁻¹ * (k.B2 - k.B3)⁻¹ * k.B3) * he2 - (4 * k.K * k.t0 * k.E⁻¹ * (k.B2 - k.B3)⁻¹ * k.B2) * he3 +
      (12 * k.t0 * k.E⁻¹ * (k.B2 - k.B3) * (k.B2 - k.B3)⁻¹) * hK + (12 * k.t0 * k.E⁻¹) * hd

theorem D3_eq {k : KD} {q : SKit ℝ} {l : SKitE ℝ} {f : SPrF ℝ} {a : SPrM ℝ} {g : SForm ℝ} (h : PG k q g) (e : Eform q l f a g) :
    k.D3 = (k.K * k.t0) ^ 3 * k.T ^ 2 * g.Dh := by
  unfold KD.D3
  rw [KD.det3, k.Q_symm k.Xw k.Xe, k.Q_symm k.Xa k.Xe, k.Q_symm k.Xa k.Xw, h.ee, h.ew, h.ea, h.ww, h.wa, h.aa, e.Dh, e.c11, e.c12, e.c13]
  ring

/-! ### the bordered determinants -/

theorem bord (K t0 T ee ew ea ww wa aa a0 a1 a2 b0 b1 b2 q : ℝ) :
    Matrix.det !![K * t0 * ee, K * t0 * ew, K * t0 * (T * ea), K * a0; K * t0 * ew, K * t0 * ww, K * t0 * (T * wa), K * a1;
      K * t0 * (T * ea), K * t0 * (T * wa), K * t0 * (T ^ 2 * aa), K * a2; K * b0, K * b1, K * b2, K * q] =
    K ^ 4 * t0 ^ 2 * (t0 * T ^ 2 * (ee * (ww * aa - wa * wa) + ew * (wa * ea - ew * aa) + ea * (ew * wa - ww * ea)) * q -
      T * b0 * ((ww * aa - wa * wa) * (T * a0) + (wa * ea - ew * aa) * (T * a1) + (ew * wa - ww * ea) * a2) -
      T * b1 * ((wa * ea - ew * aa) * (T * a0) + (ee * aa - ea * ea) * (T * a1) + (ew * ea - ee * wa) * a2) -
      b2 * ((ew * wa - ww * ea) * (T * a0) + (ew * ea - ee * wa) * (T * a1) + (ee * ww - ew * ew) * a2)) := by
  rw [KD.det4]; ring

/-- a row operation: `F3` plus multiples of `Xw`, `Xa` in the last row -/
theorem N_row (k : KD) (y : KD.Vec) (β γ : ℝ) : k.N y (k.comb 0 β γ 0 1) = k.N y k.F3 := by
  unfold KD.N
  rw [KD.det4, KD.det4, k.Q_comb, k.Q_comb, k.Q_comb, k.Q_comb]
  ring

structure PC (k : KD) (c : SCol ℝ) : Prop where
  n22 : k.N k.F2 k.F2 = k.K ^ 4 * k.t0 ^ 2 * c.n22
  n23 : k.N k.F2 k.F3 = k.K ^ 4 * k.t0 ^ 2 * c.n23
  n33 : k.N k.F3 k.F3 = k.K ^ 4 * k.t0 ^ 2 * c.n33

theorem pc {k : KD} {xi S : ℝ} {q : SKit ℝ} {l : SKitE ℝ} {f : SPrF ℝ} {j : SPrK ℝ} {a : SPrM ℝ} {g : SForm ℝ} {c : SCol ℝ} (h : Fx k xi S) (hq : IsKit k q) (hl : IsKitE k l)
    (hf : PF k S f) (hj : PK k xi f j) (ha : PM k f j a) (hg : PG k q g) (eg : Eform q l f a g) (e : Ecol q l f j a g c) : PC k c := by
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
  have p22 : k.Q k.F2 k.F2 = k.K * c.q22 := by
    simp only [KD.Q, KD.AC, KD.F2]
    rw [← r2, ← l2, e.q22, hg.k1, f2, TL, hj.x2, ha.m]; ring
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
  have s23 : k.Q z k.F2 = k.K * c.q23 := by
    rw [hzd, hz]
    simp only [KD.Q, KD.AC, KD.F2]
    rw [← r2, ← l2, e.q23, hg.k1, f2, TL, hj.x2, ha.m]; ring
  have s33 : k.Q z z = k.K * c.q33 := by
    rw [hzd, hz]
    simp only [KD.Q, KD.AC]
    rw [← r2, ← l2, e.q33, hg.k1, TL, ha.m, cc, TK, SB]
    linear_combination (12 * k.t0 * k.E⁻¹ * (c.al * c.al + 2 * (1 / 2 * (k.T * k.K * (k.B2 * k.B3)) * (c.al * c.om)) - k.K * (k.S22 * (k.B3 * k.B3)) * (c.om * c.om))) * hK
  -- the three determinants
  have wD : c.wD = k.t0 * k.T ^ 2 * g.Dh := by rw [e.wD, hg.t0, hq.s]
  have n22 : k.N k.F2 k.F2 = k.K ^ 4 * k.t0 ^ 2 * c.n22 := by
    unfold KD.N
    rw [k.Q_symm k.Xw k.Xe, k.Q_symm k.Xa k.Xe, k.Q_symm k.Xa k.Xw, k.Q_symm k.Xe k.F2, k.Q_symm k.Xw k.F2, k.Q_symm k.Xa k.F2, hg.ee, hg.ew, hg.ea, hg.ww, hg.wa, hg.aa,
      p0, p1, p2, p22, bord, e.n22, wD, eg.Dh, e.d0, e.d1, e.d2, eg.c11, eg.c12, eg.c13, eg.c22, eg.c23, eg.c33, ea0, ea1] <;> ring
  have n23 : k.N k.F2 z = k.K ^ 4 * k.t0 ^ 2 * c.n23 := by
    unfold KD.N
    rw [k.Q_symm k.Xw k.Xe, k.Q_symm k.Xa k.Xe, k.Q_symm k.Xa k.Xw, k.Q_symm k.Xe k.F2, k.Q_symm k.Xw k.F2, k.Q_symm k.Xa k.F2, hg.ee, hg.ew, hg.ea, hg.ww, hg.wa, hg.aa,
      p0, p1, p2, s0, s1, s2, s23, bord, e.n23, wD, eg.Dh, e.d0, e.d1, e.d2, eg.c11, eg.c12, eg.c13, eg.c22, eg.c23, eg.c33, ea0, ea1, eb0, eb1] <;> ring
  have n33 : k.N z z = k.K ^ 4 * k.t0 ^ 2 * c.n33 := by
    unfold KD.N
    rw [k.Q_symm k.Xw k.Xe, k.Q_symm k.Xa k.Xe, k.Q_symm k.Xa k.Xw, k.Q_symm k.Xe z, k.Q_symm k.Xw z, k.Q_symm k.Xa z, hg.ee, hg.ew, hg.ea, hg.ww, hg.wa, hg.aa,
      s0, s1, s2, s33, bord, e.n33, wD, eg.Dh, e.e0, e.e1, e.e2, eg.c11, eg.c12, eg.c13, eg.c22, eg.c23, eg.c33, eb0, eb1] <;> ring
  refine ⟨n22, ?_, ?_⟩
  · rw [← n23, hzd, N_row]
  · rw [← n33, hzd, N_row, k.N_symm (k.comb 0 c.om c.al 0 1) k.F3, N_row]

end KSL

#print axioms KSL.pg
#print axioms KSL.D3_eq
#print axioms KSL.pc
