import K40G.SumV1
import K40W.FoldDualV1
import PT.Ser

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-!
# `K40G.RegTV1` (hDiagLead1, 2026-12-23): registers with two derivatives, for the general machine of the scaled charts of cell 40

* `TR`: a floating register with the registers of its two derivatives (`none` = 0); `HoT μ t z`: at the point `μ` it holds the first-order number `z : K40W.D2` (value, direction 1, direction 2);
* `cbF`: cube root of a register (`K40W.Flt` has the inverse and the inverse square root), numbers made by the kernel (`crt`, no proof needed);
* the operations on `TR`: `addT`, `subT`, `mulT`, `shT` (divided by `2 ^ e`), `invT` (`z v = 1`), `isqT` (`z ^ 2 v = 1`), `cbT` (`z ^ 3 = v`), each with its lemma.
-/

namespace K40G

open K40W K40W.Flt K40J.Sh PT PT.L35 TrivSqZeroExt

/-! ## 1. cube root of a register -/

/-- `(1 + η)^(1/3)`, `|η| <= 1/4` -/
def pcbF {A : Type} (e : FR) (K : FR → Option A) : Option A :=
  frc (tm e.m) fun E => onlyIf (Nat.ble (Nat.mul 4 E) (Nat.shiftLeft 1 e.q)) (mulF (natF 5 29) e fun a1 => subF (natF 9 28) a1 fun a2 => mulF e a2 fun a3 => subF (natF 27 27) a3 fun a4 => mulF e a4 fun a5 =>
    addF (natF 81 25) a5 fun a6 => invF (natF 81 25) fun i => mulF i a6 fun p => slkF p (rem4 E e.q p.q) K)

theorem pcbF_ok {A : Type} {e : FR} {K : FR → Option A} {r : A} (h : pcbF e K = some r) : ∃ z : FR, K z = some r ∧ ∀ μ : ℕ → ℂ, Mo y μ → ∀ η : ℂ, Ho μ e η → ‖η‖ ≤ 1 / 4 ∧ Ho μ z (cb η) := by
  unfold pcbF at h
  rw [frc_eq] at h
  obtain ⟨c, h⟩ := onlyIf_ok h
  obtain ⟨a1, h, H1⟩ := mulF_ok h
  obtain ⟨a2, h, H2⟩ := subF_ok h
  obtain ⟨a3, h, H3⟩ := mulF_ok h
  obtain ⟨a4, h, H4⟩ := subF_ok h
  obtain ⟨a5, h, H5⟩ := mulF_ok h
  obtain ⟨a6, h, H6⟩ := addF_ok h
  obtain ⟨i, h, H7⟩ := invF_ok h
  obtain ⟨p, h, H8⟩ := mulF_ok h
  obtain ⟨z, h, H9⟩ := slkF_ok h
  refine ⟨z, h, fun μ hμ η hη => ?_⟩
  have m : ∀ _ : Unit, Mo y μ := fun _ => hμ
  have hc : 4 * tm e.m ≤ 2 ^ e.q := by
    have := Nat.le_of_ble_eq_true c
    rwa [Nat.shiftLeft_eq', Nat.shiftLeft_eq, one_mul] at this
  obtain ⟨b1, b2⟩ := tot_le hμ (hη ()).1 rfl hc
  have n5 := natF_ok (P := Unit) (μ := fun _ => μ) m (n := 5) (e := 29) (by decide +kernel) (by decide +kernel)
  have n9 := natF_ok (P := Unit) (μ := fun _ => μ) m (n := 9) (e := 28) (by decide +kernel) (by decide +kernel)
  have n27 := natF_ok (P := Unit) (μ := fun _ => μ) m (n := 27) (e := 27) (by decide +kernel) (by decide +kernel)
  have n81 := natF_ok (P := Unit) (μ := fun _ => μ) m (n := 81) (e := 25) (by decide +kernel) (by decide +kernel)
  have g1 := H1 (fun _ : Unit => μ) m _ _ n5 hη
  have g2 := H2 (fun _ : Unit => μ) m _ _ n9 g1
  have g3 := H3 (fun _ : Unit => μ) m _ _ hη g2
  have g4 := H4 (fun _ : Unit => μ) m _ _ n27 g3
  have g5 := H5 (fun _ : Unit => μ) m _ _ hη g4
  have g6 := H6 (fun _ : Unit => μ) m _ _ n81 g5
  obtain ⟨-, g7⟩ := H7 (fun _ : Unit => μ) m _ n81
  have g8 := H8 (fun _ : Unit => μ) m _ _ g7 g6
  refine ⟨b1.trans b2, H9 (fun _ : Unit => μ) m _ (fun _ => cb η) g8 fun _ => ?_⟩
  have s := cb_ser b1 (b2.trans (by norm_num))
  have t := rem4_ge (tm e.m) e.q p.q
  have e0 : 0 ≤ (tm e.m : ℝ) / 2 ^ e.q := by positivity
  generalize (tm e.m : ℝ) / 2 ^ e.q = ε at s e0 b2 t
  have k : 10 / 243 * ε ^ 4 / (1 - ε) ≤ 4 / 3 * ε ^ 4 := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ ε ^ 4 := by positivity
    nlinarith
  have e1 : cb η - ((81 : ℕ) : ℂ)⁻¹ * (((81 : ℕ) : ℂ) + η * (((27 : ℕ) : ℂ) - η * (((9 : ℕ) : ℂ) - ((5 : ℕ) : ℂ) * η))) = cb η - (81 + η * (27 - η * (9 - 5 * η))) / 81 := by push_cast; ring
  show ‖cb η - ((81 : ℕ) : ℂ)⁻¹ * (((81 : ℕ) : ℂ) + η * (((27 : ℕ) : ℂ) - η * (((9 : ℕ) : ℂ) - ((5 : ℕ) : ℂ) * η)))‖ * 2 ^ p.q ≤ _
  rw [e1]
  exact (mul_le_mul_of_nonneg_right (s.trans k) (by positivity)).trans t

/-- one Newton step for the cube root of `(Vx + i Vy) / 2^30`, whole numbers, rough (no proof) -/
def crs (Vx Vy : ℤ) (c : ℤ × ℤ) : ℤ × ℤ :=
  let x := c.1; let y := c.2
  let a := (x * x - y * y) / 1073741824; let b := 2 * x * y / 1073741824
  let n := a * a + b * b + 1
  ((2 * x + (Vx * a + Vy * b) * 1073741824 / n) / 3, (2 * y + (Vy * a - Vx * b) * 1073741824 / n) / 3)

/-- `x < 0` -/
def Int.blt' (x : ℤ) : Bool := match x with
  | Int.ofNat _ => false
  | Int.negSucc _ => true

def crn (Vx Vy : ℤ) : ℕ → ℤ × ℤ → ℤ × ℤ
  | 0, c => c
  | n + 1, c => crn Vx Vy n (crs Vx Vy c)

/-- start value by the sector of 45 degrees, modulus 1.4 (no proof) -/
def cr0 (Vx Vy : ℤ) : ℤ × ℤ :=
  let w := Nat.ble Vy.natAbs Vx.natAbs
  let c : ℤ × ℤ := bsel (Int.blt' Vx) (bsel w (915113000, 1192597000) (1192597000, 915113000)) (bsel w (1490373000, 196215000) (1388812000, 575263000))
  bsel (Int.blt' Vy) (c.1, -c.2) c

/-- a register for an approximation of `v^(1/3)`: a constant made by the kernel -/
def crt {A : Type} (x : FR) (K : FR → Option A) : Option A :=
  frc (Nat.div (Nat.sub x.q 29) 3) fun s => frc (cz x.a) fun ca => frc (cz x.b) fun cb =>
    let e : ℤ := 32 + 3 * (s : ℤ) - (x.q : ℤ)
    let sc : ℤ → ℤ := fun t => if 0 ≤ e then t * 2 ^ e.toNat / 4 else t / 2 ^ (2 - e).toNat
    let Vx := sc ((ca : ℤ) - (OF : ℤ)); let Vy := sc ((cb : ℤ) - (OF : ℤ))
    let c := crn Vx Vy 4 (cr0 Vx Vy)
    frc c.1.toNat fun a1 => frc (-c.1).toNat fun a2 => frc c.2.toNat fun b1 => frc (-c.2).toNat fun b2 => cstF a1 a2 b1 b2 (Nat.add 30 s) K

theorem crt_ok {A : Type} {x : FR} {K : FR → Option A} {r : A} (h : crt x K = some r) : ∃ (z : FR) (lam : ℂ), K z = some r ∧ ∀ μ : ℕ → ℂ, Mo y μ → Ho μ z lam := by
  unfold crt at h
  rw [frc_eq, frc_eq, frc_eq] at h
  dsimp only at h
  rw [frc_eq, frc_eq, frc_eq, frc_eq] at h
  obtain ⟨z, hz, H⟩ := cstF_ok h
  exact ⟨z, _, hz, fun μ hμ => H _ fun _ => hμ⟩

/-- **some `c` with `c ^ 3 = v`** -/
def cbF {A : Type} (x : FR) (K : FR → Option A) : Option A :=
  crt x fun l => mulF l l fun l2 => mulF l2 l fun l3 => invF l3 fun i => mulF i x fun g => subF g oneF fun e => pcbF e fun u => mulF l u K

theorem cbF_ok {A : Type} {x : FR} {K : FR → Option A} {r : A} (h : cbF x K = some r) : ∃ z : FR, K z = some r ∧
    ∀ μ : ℕ → ℂ, Mo y μ → ∀ v : ℂ, Ho μ x v → ∃ c : ℂ, c ^ 3 = v ∧ Ho μ z c := by
  unfold cbF at h
  obtain ⟨l, lam, h, H0⟩ := crt_ok h
  obtain ⟨l2, h, H1⟩ := mulF_ok h
  obtain ⟨l3, h, H2⟩ := mulF_ok h
  obtain ⟨i, h, H3⟩ := invF_ok h
  obtain ⟨g, h, H4⟩ := mulF_ok h
  obtain ⟨e, h, H5⟩ := subF_ok h
  obtain ⟨u, h, H6⟩ := pcbF_ok h
  obtain ⟨z, h, H7⟩ := mulF_ok h
  refine ⟨z, h, fun μ hμ v hv => ?_⟩
  have m : ∀ _ : Unit, Mo y μ := fun _ => hμ
  have g0 := H0 μ hμ
  have g1 := H1 (fun _ : Unit => μ) m _ _ g0 g0
  have g2 := H2 (fun _ : Unit => μ) m _ _ g1 g0
  obtain ⟨n3, g3⟩ := H3 (fun _ : Unit => μ) m _ g2
  have g4 := H4 (fun _ : Unit => μ) m _ _ g3 hv
  have g5 := H5 (fun _ : Unit => μ) m _ _ g4 (oneF_ok m)
  obtain ⟨-, g6⟩ := H6 μ hμ _ g5
  have g7 := H7 (fun _ : Unit => μ) m _ _ g0 g6
  refine ⟨_, ?_, g7⟩
  have n := n3 ()
  calc (lam * cb ((lam * lam * lam)⁻¹ * v - 1)) ^ 3 = lam * lam * lam * cb ((lam * lam * lam)⁻¹ * v - 1) ^ 3 := by ring
    _ = lam * lam * lam * (1 + ((lam * lam * lam)⁻¹ * v - 1)) := by rw [cb_cb]
    _ = lam * lam * lam * (lam * lam * lam)⁻¹ * v := by ring
    _ = v := by rw [mul_inv_cancel₀ n, one_mul]

/-! ## 2. registers with derivatives -/

/-- a register that may be 0 -/
def HoO (μ : ℕ → ℂ) (o : Option FR) (z : ℂ) : Prop :=
  match o with
  | none => z = 0
  | some x => Ho μ x z

/-- value, derivative in direction 1, derivative in direction 2 -/
structure TR where
  v : FR
  d1 : Option FR
  d2 : Option FR

/-- **the register holds the first-order number** -/
structure HoT (μ : ℕ → ℂ) (t : TR) (z : D2) : Prop where
  v : Ho μ t.v z.fst
  d1 : HoO μ t.d1 z.snd.1
  d2 : HoO μ t.d2 z.snd.2

section Opt

variable {A : Type}

def mulO (x : FR) (o : Option FR) (K : Option FR → Option A) : Option A :=
  match o with
  | none => K none
  | some d => mulF x d fun z => K (some z)

theorem mulO_ok {x : FR} {o : Option FR} {K : Option FR → Option A} {r : A} (h : mulO x o K = some r) : ∃ z, K z = some r ∧ ∀ μ : ℕ → ℂ, Mo y μ → ∀ a b : ℂ, Ho μ x a → HoO μ o b → HoO μ z (a * b) := by
  cases o with
  | none => exact ⟨none, h, fun μ _ a b _ hb => by have : b = 0 := hb; show a * b = 0; rw [this, mul_zero]⟩
  | some d =>
    obtain ⟨z, hz, H⟩ := mulF_ok (show mulF x d (fun z => K (some z)) = some r from h)
    exact ⟨some z, hz, fun μ hμ a b ha hb => H (fun _ : Unit => μ) (fun _ => hμ) (fun _ => a) (fun _ => b) ha hb⟩

def addO (o o' : Option FR) (K : Option FR → Option A) : Option A :=
  match o, o' with
  | none, none => K none
  | none, some d => K (some d)
  | some d, none => K (some d)
  | some d, some d' => addG d d' fun z => K (some z)

theorem addO_ok {o o' : Option FR} {K : Option FR → Option A} {r : A} (h : addO o o' K = some r) : ∃ z, K z = some r ∧ ∀ μ : ℕ → ℂ, Mo y μ → ∀ a b : ℂ, HoO μ o a → HoO μ o' b → HoO μ z (a + b) := by
  cases o with
  | none => cases o' with
    | none => exact ⟨none, h, fun μ _ a b ha hb => by have e : a = 0 := ha; have e' : b = 0 := hb; show a + b = 0; rw [e, e', add_zero]⟩
    | some d => exact ⟨some d, h, fun μ _ a b ha hb => by have e : a = 0 := ha; rw [e, zero_add]; exact hb⟩
  | some d => cases o' with
    | none => exact ⟨some d, h, fun μ _ a b ha hb => by have e : b = 0 := hb; rw [e, add_zero]; exact ha⟩
    | some d' =>
      obtain ⟨z, hz, H⟩ := addG_ok (show addG d d' (fun z => K (some z)) = some r from h)
      exact ⟨some z, hz, fun μ hμ a b ha hb => H (fun _ : Unit => μ) (fun _ => hμ) (fun _ => a) (fun _ => b) ha hb⟩

def subO (o o' : Option FR) (K : Option FR → Option A) : Option A :=
  match o, o' with
  | none, none => K none
  | none, some d => negF d fun z => K (some z)
  | some d, none => K (some d)
  | some d, some d' => subG d d' fun z => K (some z)

theorem subO_ok {o o' : Option FR} {K : Option FR → Option A} {r : A} (h : subO o o' K = some r) : ∃ z, K z = some r ∧ ∀ μ : ℕ → ℂ, Mo y μ → ∀ a b : ℂ, HoO μ o a → HoO μ o' b → HoO μ z (a - b) := by
  cases o with
  | none => cases o' with
    | none => exact ⟨none, h, fun μ _ a b ha hb => by have e : a = 0 := ha; have e' : b = 0 := hb; show a - b = 0; rw [e, e', sub_zero]⟩
    | some d =>
      obtain ⟨z, hz, H⟩ := negF_ok (show negF d (fun z => K (some z)) = some r from h)
      exact ⟨some z, hz, fun μ hμ a b ha hb => by have e : a = 0 := ha; rw [e]; exact H (fun _ : Unit => μ) (fun _ => hμ) (fun _ => b) hb⟩
  | some d => cases o' with
    | none => exact ⟨some d, h, fun μ _ a b ha hb => by have e : b = 0 := hb; rw [e, sub_zero]; exact ha⟩
    | some d' =>
      obtain ⟨z, hz, H⟩ := subG_ok (show subG d d' (fun z => K (some z)) = some r from h)
      exact ⟨some z, hz, fun μ hμ a b ha hb => H (fun _ : Unit => μ) (fun _ => hμ) (fun _ => a) (fun _ => b) ha hb⟩

def shO (o : Option FR) (e : ℕ) : Option FR :=
  match o with
  | none => none
  | some d => some (shF d e)

theorem shO_ok {o : Option FR} {e : ℕ} {μ : ℕ → ℂ} {a : ℂ} (h : HoO μ o a) : HoO μ (shO o e) (a / 2 ^ e) := by
  cases o with
  | none => have e' : a = 0 := h; show a / 2 ^ e = 0; rw [e', zero_div]
  | some d => exact shF_ok (P := Unit) (f := fun _ => a) h e

/-- both derivatives times one number, which is made only if it is needed -/
def derO (o1 o2 : Option FR) (co : (FR → Option A) → Option A) (K : Option FR → Option FR → Option A) : Option A :=
  match o1, o2 with
  | none, none => K none none
  | o1, o2 => co fun c => mulO c o1 fun d1 => mulO c o2 fun d2 => K d1 d2

theorem derO_ok {o1 o2 : Option FR} {co : (FR → Option A) → Option A} {K : Option FR → Option FR → Option A} {r : A} {Q N : (ℕ → ℂ) → ℂ → Prop}
    (hco : ∀ k, co k = some r → ∃ c, k c = some r ∧ ∀ μ : ℕ → ℂ, Mo y μ → ∀ w, Q μ w → N μ w ∧ Ho μ c w) (h : derO o1 o2 co K = some r) :
    ∃ d1 d2, K d1 d2 = some r ∧ ∀ μ : ℕ → ℂ, Mo y μ → ∀ w a b : ℂ, Q μ w → HoO μ o1 a → HoO μ o2 b → (N μ w ∨ (a = 0 ∧ b = 0)) ∧ HoO μ d1 (w * a) ∧ HoO μ d2 (w * b) := by
  have main : ∀ o1 o2 : Option FR, co (fun c => mulO c o1 fun d1 => mulO c o2 fun d2 => K d1 d2) = some r →
      ∃ d1 d2, K d1 d2 = some r ∧ ∀ μ : ℕ → ℂ, Mo y μ → ∀ w a b : ℂ, Q μ w → HoO μ o1 a → HoO μ o2 b → (N μ w ∨ (a = 0 ∧ b = 0)) ∧ HoO μ d1 (w * a) ∧ HoO μ d2 (w * b) := by
    intro o1 o2 h
    obtain ⟨c, h, H⟩ := hco _ h
    obtain ⟨d1, h, H1⟩ := mulO_ok h
    obtain ⟨d2, h, H2⟩ := mulO_ok h
    exact ⟨d1, d2, h, fun μ hμ w a b hw ha hb => ⟨Or.inl (H μ hμ w hw).1, H1 μ hμ _ _ (H μ hμ w hw).2 ha, H2 μ hμ _ _ (H μ hμ w hw).2 hb⟩⟩
  cases o1 with
  | none => cases o2 with
    | none => exact ⟨none, none, h, fun μ _ w a b _ ha hb => by have e : a = 0 := ha; have e' : b = 0 := hb; exact ⟨Or.inr ⟨e, e'⟩, by show w * a = 0; rw [e, mul_zero], by show w * b = 0; rw [e', mul_zero]⟩⟩
    | some d => exact main none (some d) h
  | some d => cases o2 with
    | none => exact main (some d) none h
    | some d' => exact main (some d) (some d') h

/-! ## 3. the operations -/

def addT (x x' : TR) (K : TR → Option A) : Option A := addG x.v x'.v fun v => addO x.d1 x'.d1 fun d1 => addO x.d2 x'.d2 fun d2 => K ⟨v, d1, d2⟩
def subT (x x' : TR) (K : TR → Option A) : Option A := subG x.v x'.v fun v => subO x.d1 x'.d1 fun d1 => subO x.d2 x'.d2 fun d2 => K ⟨v, d1, d2⟩
def mulT (x x' : TR) (K : TR → Option A) : Option A :=
  mulF x.v x'.v fun v => mulO x.v x'.d1 fun a => mulO x'.v x.d1 fun b => addO a b fun d1 => mulO x.v x'.d2 fun a' => mulO x'.v x.d2 fun b' => addO a' b' fun d2 => K ⟨v, d1, d2⟩
def shT (x : TR) (e : ℕ) : TR := ⟨shF x.v e, shO x.d1 e, shO x.d2 e⟩

variable {r : A} {x x' : TR} {K : TR → Option A}

theorem addT_ok (h : addT x x' K = some r) : ∃ t, K t = some r ∧ ∀ μ : ℕ → ℂ, Mo y μ → ∀ a b : D2, HoT μ x a → HoT μ x' b → HoT μ t (a + b) := by
  unfold addT at h
  obtain ⟨v, h, H⟩ := addG_ok h
  obtain ⟨d1, h, H1⟩ := addO_ok h
  obtain ⟨d2, h, H2⟩ := addO_ok h
  exact ⟨_, h, fun μ hμ a b ha hb => ⟨H (fun _ : Unit => μ) (fun _ => hμ) _ _ ha.v hb.v, H1 μ hμ _ _ ha.d1 hb.d1, H2 μ hμ _ _ ha.d2 hb.d2⟩⟩

theorem subT_ok (h : subT x x' K = some r) : ∃ t, K t = some r ∧ ∀ μ : ℕ → ℂ, Mo y μ → ∀ a b : D2, HoT μ x a → HoT μ x' b → HoT μ t (a - b) := by
  unfold subT at h
  obtain ⟨v, h, H⟩ := subG_ok h
  obtain ⟨d1, h, H1⟩ := subO_ok h
  obtain ⟨d2, h, H2⟩ := subO_ok h
  exact ⟨_, h, fun μ hμ a b ha hb => ⟨H (fun _ : Unit => μ) (fun _ => hμ) _ _ ha.v hb.v, H1 μ hμ _ _ ha.d1 hb.d1, H2 μ hμ _ _ ha.d2 hb.d2⟩⟩

theorem mulT_ok (h : mulT x x' K = some r) : ∃ t, K t = some r ∧ ∀ μ : ℕ → ℂ, Mo y μ → ∀ a b : D2, HoT μ x a → HoT μ x' b → HoT μ t (a * b) := by
  unfold mulT at h
  obtain ⟨v, h, H⟩ := mulF_ok h
  obtain ⟨p, h, H1⟩ := mulO_ok h
  obtain ⟨q, h, H2⟩ := mulO_ok h
  obtain ⟨d1, h, H3⟩ := addO_ok h
  obtain ⟨p', h, H4⟩ := mulO_ok h
  obtain ⟨q', h, H5⟩ := mulO_ok h
  obtain ⟨d2, h, H6⟩ := addO_ok h
  refine ⟨_, h, fun μ hμ a b ha hb => ⟨?_, ?_, ?_⟩⟩
  · rw [fst_mul]; exact H (fun _ : Unit => μ) (fun _ => hμ) _ _ ha.v hb.v
  · rw [D2.mul1, mul_comm a.snd.1]; exact H3 μ hμ _ _ (H1 μ hμ _ _ ha.v hb.d1) (H2 μ hμ _ _ hb.v ha.d1)
  · rw [D2.mul2, mul_comm a.snd.2]; exact H6 μ hμ _ _ (H4 μ hμ _ _ ha.v hb.d2) (H5 μ hμ _ _ hb.v ha.d2)

/-- the number `2 ^ e` as a first-order number -/
theorem shT_ok {e : ℕ} {μ : ℕ → ℂ} {a : D2} (h : HoT μ x a) : ∃ z : D2, z * (2 : D2) ^ e = a ∧ HoT μ (shT x e) z := by
  have p : (2 : ℂ) ^ e ≠ 0 := pow_ne_zero _ two_ne_zero
  have e2 : (2 : D2) ^ e = mk2 (2 ^ e) 0 0 := by
    have h0 : (2 : D2) = mk2 2 0 0 := rfl
    rw [h0]
    have : ∀ n : ℕ, (mk2 2 0 0 : D2) ^ n = mk2 (2 ^ n) 0 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ, ih]
        refine D2.ext ?_ ?_ ?_
        · rw [fst_mul, mk2_fst, mk2_fst, mk2_fst, pow_succ]
        · rw [D2.mul1, mk2_1, mk2_1, mk2_1, mul_zero, zero_mul, add_zero]
        · rw [D2.mul2, mk2_2, mk2_2, mk2_2, mul_zero, zero_mul, add_zero]
    exact this e
  refine ⟨mk2 (a.fst / 2 ^ e) (a.snd.1 / 2 ^ e) (a.snd.2 / 2 ^ e), ?_, ⟨shF_ok (P := Unit) (f := fun _ => a.fst) h.v e, shO_ok h.d1, shO_ok h.d2⟩⟩
  rw [e2]
  refine D2.ext ?_ ?_ ?_
  · rw [fst_mul, mk2_fst, mk2_fst, div_mul_cancel₀ _ p]
  · rw [D2.mul1, mk2_fst, mk2_fst, mk2_1, mk2_1, mul_zero, zero_add, div_mul_cancel₀ _ p]
  · rw [D2.mul2, mk2_fst, mk2_fst, mk2_2, mk2_2, mul_zero, zero_add, div_mul_cancel₀ _ p]

/-- inverse -/
def invT (x : TR) (K : TR → Option A) : Option A :=
  invF x.v fun v => derO x.d1 x.d2 (fun k => mulF v v fun w => negF w k) fun d1 d2 => K ⟨v, d1, d2⟩

theorem invT_ok (h : invT x K = some r) : ∃ t, K t = some r ∧ ∀ μ : ℕ → ℂ, Mo y μ → ∀ a : D2, HoT μ x a → ∃ z : D2, z * a = 1 ∧ HoT μ t z := by
  unfold invT at h
  obtain ⟨v, h, H⟩ := invF_ok h
  obtain ⟨d1, d2, h, H1⟩ := derO_ok (Q := fun μ w => ∃ u, Ho μ v u ∧ w = 0 - u * u) (N := fun _ _ => True) (fun k hk => by
    obtain ⟨w, hk, G1⟩ := mulF_ok hk
    obtain ⟨c, hk, G2⟩ := negF_ok hk
    exact ⟨c, hk, fun μ hμ w' hw => by
      obtain ⟨u, hu, rfl⟩ := hw
      exact ⟨trivial, G2 (fun _ : Unit => μ) (fun _ => hμ) (fun _ => u * u) (G1 (fun _ : Unit => μ) (fun _ => hμ) (fun _ => u) (fun _ => u) hu hu)⟩⟩) h
  refine ⟨_, h, fun μ hμ a ha => ?_⟩
  obtain ⟨n0, g⟩ := H (fun _ : Unit => μ) (fun _ => hμ) _ ha.v
  have n := n0 ()
  obtain ⟨-, k1, k2⟩ := H1 μ hμ _ _ _ ⟨a.fst⁻¹, g, rfl⟩ ha.d1 ha.d2
  refine ⟨mk2 a.fst⁻¹ ((0 - a.fst⁻¹ * a.fst⁻¹) * a.snd.1) ((0 - a.fst⁻¹ * a.fst⁻¹) * a.snd.2), D2.ext ?_ ?_ ?_, ⟨g, k1, k2⟩⟩
  · rw [fst_mul, mk2_fst, fst_one, inv_mul_cancel₀ n]
  · rw [D2.mul1, mk2_fst, mk2_1, D2.one1]; field_simp; ring
  · rw [D2.mul2, mk2_fst, mk2_2, D2.one2]; field_simp; ring

/-- inverse square root -/
def isqT (x : TR) (K : TR → Option A) : Option A :=
  isqF x.v fun v => derO x.d1 x.d2 (fun k => mulF v v fun w => mulF w v fun w3 => negF (shF w3 1) k) fun d1 d2 => K ⟨v, d1, d2⟩

theorem isqT_ok (h : isqT x K = some r) : ∃ t, K t = some r ∧ ∀ μ : ℕ → ℂ, Mo y μ → ∀ a : D2, HoT μ x a → ∃ z : D2, z ^ 2 * a = 1 ∧ HoT μ t z := by
  unfold isqT at h
  obtain ⟨v, γ, h, H⟩ := isqF_ok h
  obtain ⟨d1, d2, h, H1⟩ := derO_ok (Q := fun μ w => ∃ u, Ho μ v u ∧ w = 0 - u * u * u / 2 ^ 1) (N := fun _ _ => True) (fun k hk => by
    obtain ⟨w, hk, G1⟩ := mulF_ok hk
    obtain ⟨w3, hk, G2⟩ := mulF_ok hk
    obtain ⟨c, hk, G3⟩ := negF_ok hk
    exact ⟨c, hk, fun μ hμ w' hw => by
      obtain ⟨u, hu, rfl⟩ := hw
      have k1 := G1 (fun _ : Unit => μ) (fun _ => hμ) (fun _ => u) (fun _ => u) hu hu
      have k2 := G2 (fun _ : Unit => μ) (fun _ => hμ) _ (fun _ => u) k1 hu
      exact ⟨trivial, G3 (fun _ : Unit => μ) (fun _ => hμ) _ (shF_ok k2 1)⟩⟩) h
  refine ⟨_, h, fun μ hμ a ha => ?_⟩
  obtain ⟨e, g⟩ := H (fun _ : Unit => μ) (fun _ => hμ) _ ha.v
  have e0 := e ()
  obtain ⟨w, hw⟩ : ∃ w, w = γ a.fst := ⟨_, rfl⟩
  have g' : Ho μ v w := by rw [hw]; exact g
  have e1 : w ^ 2 * a.fst = 1 := by rw [hw]; exact e0
  obtain ⟨-, k1, k2⟩ := H1 μ hμ _ _ _ ⟨w, g', rfl⟩ ha.d1 ha.d2
  have ez (z : D2) : z ^ 2 * a = z * (z * a) := by ring
  refine ⟨mk2 w ((0 - w * w * w / 2 ^ 1) * a.snd.1) ((0 - w * w * w / 2 ^ 1) * a.snd.2), ?_, ⟨g', k1, k2⟩⟩
  rw [ez]
  refine D2.ext ?_ ?_ ?_
  · rw [fst_mul, fst_mul, mk2_fst, fst_one]; linear_combination e1
  · rw [D2.mul1, D2.mul1, fst_mul, mk2_fst, mk2_1, D2.one1]; linear_combination (-(w ^ 2 * a.snd.1)) * e1
  · rw [D2.mul2, D2.mul2, fst_mul, mk2_fst, mk2_2, D2.one2]; linear_combination (-(w ^ 2 * a.snd.2)) * e1

/-- cube root -/
def cbT (x : TR) (K : TR → Option A) : Option A :=
  cbF x.v fun c => derO x.d1 x.d2 (fun k => mulF (natF 3 29) x.v fun v3 => invF v3 fun i => mulF c i k) fun d1 d2 => K ⟨c, d1, d2⟩

theorem cbT_ok (h : cbT x K = some r) : ∃ t, K t = some r ∧ ∀ μ : ℕ → ℂ, Mo y μ → ∀ a : D2, HoT μ x a → ∃ z : D2, z ^ 3 = a ∧ HoT μ t z := by
  unfold cbT at h
  obtain ⟨c, h, H⟩ := cbF_ok h
  obtain ⟨d1, d2, h, H1⟩ := derO_ok (Q := fun μ w => ∃ u v, Ho μ c u ∧ Ho μ x.v v ∧ w = u * (3 * v)⁻¹) (N := fun μ _ => ∀ v, Ho μ x.v v → v ≠ 0) (fun k hk => by
    obtain ⟨v3, hk, G1⟩ := mulF_ok hk
    obtain ⟨i, hk, G2⟩ := invF_ok hk
    obtain ⟨c', hk, G3⟩ := mulF_ok hk
    exact ⟨c', hk, fun μ hμ w' hw => by
      have n3 := natF_ok (P := Unit) (μ := fun _ => μ) (fun _ => hμ) (n := 3) (e := 29) (by decide +kernel) (by decide +kernel)
      have k1 (v : ℂ) (hv : Ho μ x.v v) : Ho μ v3 (3 * v) := (G1 (fun _ : Unit => μ) (fun _ => hμ) _ (fun _ => v) n3 hv).congr fun _ => by push_cast; ring
      obtain ⟨u, v, hu, hv, rfl⟩ := hw
      obtain ⟨-, k2⟩ := G2 (fun _ : Unit => μ) (fun _ => hμ) _ (k1 v hv)
      exact ⟨fun v' hv' h0 => (G2 (fun _ : Unit => μ) (fun _ => hμ) _ (k1 v' hv')).1 () (by rw [h0, mul_zero]), G3 (fun _ : Unit => μ) (fun _ => hμ) (fun _ => u) _ hu k2⟩⟩) h
  refine ⟨_, h, fun μ hμ a ha => ?_⟩
  obtain ⟨w, e, g⟩ := H μ hμ _ ha.v
  obtain ⟨hn, k1, k2⟩ := H1 μ hμ _ _ _ ⟨w, a.fst, g, ha.v, rfl⟩ ha.d1 ha.d2
  have key : ∀ t : ℂ, (a.fst ≠ 0 ∨ t = 0) → 3 * w ^ 2 * (w * (3 * a.fst)⁻¹ * t) = t := by
    intro t ht
    rcases ht with ht | ht
    · rw [mul_inv]; field_simp; linear_combination t * e
    · rw [ht]; ring
  have q1 : 3 * w ^ 2 * (w * (3 * a.fst)⁻¹ * a.snd.1) = a.snd.1 := key _ (hn.imp (fun hh => hh _ ha.v) fun hh => hh.1)
  have q2 : 3 * w ^ 2 * (w * (3 * a.fst)⁻¹ * a.snd.2) = a.snd.2 := key _ (hn.imp (fun hh => hh _ ha.v) fun hh => hh.2)
  have ez (z : D2) : z ^ 3 = z * (z * z) := by ring
  refine ⟨mk2 w (w * (3 * a.fst)⁻¹ * a.snd.1) (w * (3 * a.fst)⁻¹ * a.snd.2), ?_, ⟨g, k1, k2⟩⟩
  rw [ez]
  refine D2.ext ?_ ?_ ?_
  · rw [fst_mul, fst_mul, mk2_fst]; linear_combination e
  · rw [D2.mul1, D2.mul1, fst_mul, mk2_fst, mk2_1]; linear_combination q1
  · rw [D2.mul2, D2.mul2, fst_mul, mk2_fst, mk2_2]; linear_combination q2

end Opt

end K40G
