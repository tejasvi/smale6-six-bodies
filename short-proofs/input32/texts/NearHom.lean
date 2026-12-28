import NearMore

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-! # NearHom (INPUT 32): the functions of NearDefs under a ring hom, under scaling, and on a line of second order letters

Written by a program, one lemma per def. `Nd.map f`, `N2.map f`: the letters under `f : K →+* K'`. `Nd.sc k d`: the first order letters and the forcing times `k`,
`N2.sc c s`: the second order letters times `c`. `lineN s s' e = s + e (s' - s)`. `nearF d s i`: left side minus right side of the equation `i` of `Near`. -/

namespace P32N
open P32L

/-! ## the five equations as numbers -/
section
variable {K : Type*} [Field K]

/-- left side minus right side of the five equations of `Near`, in the order `S2 S3 N2 N3 Z0` -/
def nearF (d : Nd K) (s : N2 K) : ℕ → K
  | 0 => d.a12 * (d.S^2 * s.Ut) + (1 + d.t) * (d.R * (3 * d.x02^5 * (1 + d.s2) * t20 d s - d.a02 * (d.S^2 * oLt d s)) - 3 * d.x12^5 * d.s2 * t21 d s - 3 * (d.ue3 * s.Qt)) - (1 + d.t) * P2s d
  | 1 => d.a13 * s.Ut - (1 + d.t) * (d.R * (3 * d.x03^5 * (1 + d.s3) * t30 d s + d.a03 * oLt d s) + 3 * d.x13^5 * d.s3 * t31 d s - 3 * (e2w d * s.Qt)) - (1 + d.t) * P3s d
  | 2 => d.a12 * (d.S^2 * s.Gt) - (1 + d.t) * (d.u * (d.R * (3 * d.x02^5) * t20 d s - 3 * d.x12^5 * t21 d s) + 3 * (d.ue3 * s.Qt)) - (1 + d.t) * P2n d
  | 3 => d.a13 * s.Gt - (1 + d.t) * (d.wo * d.S^2 * (d.R * (3 * d.x03^5) * t30 d s + 3 * d.x13^5 * t31 d s) - 3 * (e2w d * s.Qt)) - (1 + d.t) * P3n d
  | 4 => (2 + d.L) * s.Lt + e2w d * (d.a02 * (z2 d s + d.S^2 * oLt d s) - 3 * d.x02^5 * (1 + d.s2) * t20 d s) + d.ue3 * (d.a03 * (z3 d s + oLt d s) + 3 * d.x03^5 * (1 + d.s3) * t30 d s) - P0s d
  | _ => 0

theorem near_iff (d : Nd K) (s : N2 K) : Near d s ↔ ∀ i < 5, nearF d s i = 0 := by
  constructor
  · intro h i hi
    interval_cases i
    · exact sub_eq_zero.mpr h.S2
    · exact sub_eq_zero.mpr h.S3
    · exact sub_eq_zero.mpr h.N2
    · exact sub_eq_zero.mpr h.N3
    · exact sub_eq_zero.mpr h.Z0
  · intro h
    exact ⟨sub_eq_zero.mp (h 0 (by norm_num)), sub_eq_zero.mp (h 1 (by norm_num)), sub_eq_zero.mp (h 2 (by norm_num)), sub_eq_zero.mp (h 3 (by norm_num)),
      sub_eq_zero.mp (h 4 (by norm_num))⟩
end

/-! ## ring homs -/
section
variable {K K' : Type*} [Field K] [Field K']

def ptMap (f : K →+* K') (p : Pt K) : Pt K' := ⟨f p.S, f p.c, f p.v, f p.L, f p.R, f p.t, f p.u, f p.x12, f p.x13, f p.x02, f p.x03, f p.J⟩
def Nd.map (f : K →+* K') (d : Nd K) : Nd K' :=
  { toPt := ptMap f d.toPt, y0 := f d.y0, y1 := f d.y1, y2 := f d.y2, y3 := f d.y3, M := f d.M, wo := f d.wo, g0 := f d.g0, g1 := f d.g1, g2 := f d.g2, g3 := f d.g3, Uh := f d.Uh, Lh := f d.Lh, W := f d.W, G := f d.G, Q := f d.Q }
def N2.map (f : K →+* K') (s : N2 K) : N2 K' := ⟨f s.Ut, f s.Lt, f s.Wt, f s.Gt, f s.Qt⟩

variable (f : K →+* K') (d : Nd K) (s : N2 K)
theorem m_S : (d.map f).S = f d.S := rfl
theorem m_c : (d.map f).c = f d.c := rfl
theorem m_v : (d.map f).v = f d.v := rfl
theorem m_L : (d.map f).L = f d.L := rfl
theorem m_R : (d.map f).R = f d.R := rfl
theorem m_t : (d.map f).t = f d.t := rfl
theorem m_u : (d.map f).u = f d.u := rfl
theorem m_x12 : (d.map f).x12 = f d.x12 := rfl
theorem m_x13 : (d.map f).x13 = f d.x13 := rfl
theorem m_x02 : (d.map f).x02 = f d.x02 := rfl
theorem m_x03 : (d.map f).x03 = f d.x03 := rfl
theorem m_J : (d.map f).J = f d.J := rfl
theorem m_y0 : (d.map f).y0 = f d.y0 := rfl
theorem m_y1 : (d.map f).y1 = f d.y1 := rfl
theorem m_y2 : (d.map f).y2 = f d.y2 := rfl
theorem m_y3 : (d.map f).y3 = f d.y3 := rfl
theorem m_M : (d.map f).M = f d.M := rfl
theorem m_wo : (d.map f).wo = f d.wo := rfl
theorem m_g0 : (d.map f).g0 = f d.g0 := rfl
theorem m_g1 : (d.map f).g1 = f d.g1 := rfl
theorem m_g2 : (d.map f).g2 = f d.g2 := rfl
theorem m_g3 : (d.map f).g3 = f d.g3 := rfl
theorem m_Uh : (d.map f).Uh = f d.Uh := rfl
theorem m_Lh : (d.map f).Lh = f d.Lh := rfl
theorem m_W : (d.map f).W = f d.W := rfl
theorem m_G : (d.map f).G = f d.G := rfl
theorem m_Q : (d.map f).Q = f d.Q := rfl
theorem m_Ut : (s.map f).Ut = f s.Ut := rfl
theorem m_Lt : (s.map f).Lt = f s.Lt := rfl
theorem m_Wt : (s.map f).Wt = f s.Wt := rfl
theorem m_Gt : (s.map f).Gt = f s.Gt := rfl
theorem m_Qt : (s.map f).Qt = f s.Qt := rfl
local macro "homs" : tactic => `(tactic| ((try simp only [m_S, m_c, m_v, m_L, m_R, m_t, m_u, m_x12, m_x13, m_x02, m_x03, m_J, m_y0, m_y1, m_y2, m_y3, m_M, m_wo, m_g0, m_g1, m_g2, m_g3, m_Uh, m_Lh, m_W, m_G, m_Q, m_Ut, m_Lt, m_Wt, m_Gt, m_Qt, map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat]) <;> rfl))
theorem ps2_map : (d.map f).s2 = f d.s2 := by simp only [Pt.s2]; homs
theorem ps3_map : (d.map f).s3 = f d.s3 := by simp only [Pt.s3]; homs
theorem prho_map : (d.map f).rho = f d.rho := by simp only [Pt.rho]; homs
theorem pom_map : (d.map f).om = f d.om := by simp only [Pt.om, prho_map]; homs
theorem pa12_map : (d.map f).a12 = f d.a12 := by simp only [Pt.a12]; homs
theorem pa13_map : (d.map f).a13 = f d.a13 := by simp only [Pt.a13]; homs
theorem pa02_map : (d.map f).a02 = f d.a02 := by simp only [Pt.a02]; homs
theorem pa03_map : (d.map f).a03 = f d.a03 := by simp only [Pt.a03]; homs
theorem pve2_map : (d.map f).ve2 = f d.ve2 := by simp only [Pt.ve2, pa13_map]; homs
theorem pue3_map : (d.map f).ue3 = f d.ue3 := by simp only [Pt.ue3, pa12_map]; homs
theorem pl2_map : (d.map f).l2 = f d.l2 := by simp only [Pt.l2, pom_map, pve2_map]; homs
theorem pl3_map : (d.map f).l3 = f d.l3 := by simp only [Pt.l3, pom_map, pue3_map]; homs
local macro "ptf" : tactic => `(tactic| (try simp only [ps2_map, ps3_map, prho_map, pom_map, pa12_map, pa13_map, pa02_map, pa03_map, pve2_map, pue3_map, pl2_map, pl3_map]))
theorem e2w_map : e2w (d.map f) = f (e2w d) := by simp only [e2w]; ptf; homs
theorem Vn_map : Vn (d.map f) = f (Vn d) := by simp only [Vn]; ptf; homs
theorem Sg2_map : Sg2 (d.map f) = f (Sg2 d) := by simp only [Sg2]; ptf; homs
theorem Nn2_map : Nn2 (d.map f) = f (Nn2 d) := by simp only [Nn2, Vn_map]; ptf; homs
theorem sg3_map : sg3 (d.map f) = f (sg3 d) := by simp only [sg3]; ptf; homs
theorem nn3_map : nn3 (d.map f) = f (nn3 d) := by simp only [nn3, Vn_map]; ptf; homs
theorem tau_map : tau (d.map f) = f (tau d) := by simp only [tau, e2w_map, Sg2_map, Nn2_map, sg3_map, nn3_map]; ptf; homs
theorem th_map : th (d.map f) = f (th d) := by simp only [th, tau_map]; ptf; homs
theorem la_map : la (d.map f) = f (la d) := by simp only [la]; ptf; homs
theorem sl2_map : sl2 (d.map f) = f (sl2 d) := by simp only [sl2, Sg2_map, la_map]; ptf; homs
theorem sl3_map : sl3 (d.map f) = f (sl3 d) := by simp only [sl3, sg3_map, la_map]; ptf; homs
theorem A2_map : A2 (d.map f) = f (A2 d) := by simp only [A2, Sg2_map, Nn2_map, la_map, th_map]; ptf; homs
theorem A3_map : A3 (d.map f) = f (A3 d) := by simp only [A3, sg3_map, nn3_map, la_map, th_map]; ptf; homs
theorem B2_map : B2 (d.map f) = f (B2 d) := by simp only [B2, Sg2_map, Nn2_map, la_map, th_map]; ptf; homs
theorem B3_map : B3 (d.map f) = f (B3 d) := by simp only [B3, sg3_map, nn3_map, la_map, th_map]; ptf; homs
theorem k21_map : k21 (d.map f) = f (k21 d) := by simp only [k21, Sg2_map, Nn2_map]; ptf; homs
theorem k20_map : k20 (d.map f) = f (k20 d) := by simp only [k20, sl2_map, Nn2_map]; ptf; homs
theorem n21_map : n21 (d.map f) = f (n21 d) := by simp only [n21, Sg2_map, Nn2_map, th_map]; ptf; homs
theorem n20_map : n20 (d.map f) = f (n20 d) := by simp only [n20, sl2_map, Nn2_map, th_map]; ptf; homs
theorem n23_map : n23 (d.map f) = f (n23 d) := by simp only [n23, th_map]; ptf; homs
theorem k31_map : k31 (d.map f) = f (k31 d) := by simp only [k31, sg3_map, nn3_map]; ptf; homs
theorem k30_map : k30 (d.map f) = f (k30 d) := by simp only [k30, sl3_map, nn3_map]; ptf; homs
theorem n31_map : n31 (d.map f) = f (n31 d) := by simp only [n31, sg3_map, nn3_map, th_map]; ptf; homs
theorem n30_map : n30 (d.map f) = f (n30 d) := by simp only [n30, sl3_map, nn3_map, th_map]; ptf; homs
theorem rb1_map : rb1 (d.map f) = f (rb1 d) := by simp only [rb1, tau_map, e2w_map, A2_map, A3_map]; ptf; homs
theorem gt2_map : gt2 (d.map f) = f (gt2 d) := by simp only [gt2, A2_map, rb1_map]; ptf; homs
theorem gt3_map : gt3 (d.map f) = f (gt3 d) := by simp only [gt3, A3_map, rb1_map]; ptf; homs
theorem u21_map : u21 (d.map f) = f (u21 d) := by simp only [u21, Sg2_map, th_map]; ptf; homs
theorem u20_map : u20 (d.map f) = f (u20 d) := by simp only [u20, sl2_map, th_map]; ptf; homs
theorem u23_map : u23 (d.map f) = f (u23 d) := by simp only [u23, th_map]; ptf; homs
theorem w21_map : w21 (d.map f) = f (w21 d) := by simp only [w21, Nn2_map, th_map]; ptf; homs
theorem w20_map : w20 (d.map f) = f (w20 d) := by simp only [w20, Nn2_map, th_map]; ptf; homs
theorem w23_map : w23 (d.map f) = f (w23 d) := by simp only [w23, Vn_map, th_map]; ptf; homs
theorem j21_map : j21 (d.map f) = f (j21 d) := by simp only [j21, n21_map, k21_map, u21_map, b2]; ptf; homs
theorem j20_map : j20 (d.map f) = f (j20 d) := by simp only [j20, n20_map, k20_map, u20_map, b2]; ptf; homs
theorem j23_map : j23 (d.map f) = f (j23 d) := by simp only [j23, n23_map, u23_map, b2]; ptf; homs
theorem h21_map : h21 (d.map f) = f (h21 d) := by simp only [h21, n21_map, k21_map, w21_map, b2]; ptf; homs
theorem h20_map : h20 (d.map f) = f (h20 d) := by simp only [h20, n20_map, k20_map, w20_map, b2]; ptf; homs
theorem h23_map : h23 (d.map f) = f (h23 d) := by simp only [h23, n23_map, w23_map, b2]; ptf; homs
theorem qs2_map : qs2 (d.map f) = f (qs2 d) := by simp only [qs2, j21_map, j20_map, j23_map]; ptf; homs
theorem qn2_map : qn2 (d.map f) = f (qn2 d) := by simp only [qn2, h20_map, h21_map, h23_map]; ptf; homs
theorem P2s_map : P2s (d.map f) = f (P2s d) := by simp only [P2s, qs2_map, gt2_map]; ptf; homs
theorem P2n_map : P2n (d.map f) = f (P2n d) := by simp only [P2n, gt2_map, qn2_map]; ptf; homs
theorem j31_map : j31 (d.map f) = f (j31 d) := by simp only [j31, n31_map, k31_map, sg3_map, th_map, b1]; ptf; homs
theorem j30_map : j30 (d.map f) = f (j30 d) := by simp only [j30, n30_map, k30_map, sl3_map, th_map, b1]; ptf; homs
theorem h31_map : h31 (d.map f) = f (h31 d) := by simp only [h31, n31_map, k31_map, nn3_map, th_map, b1]; ptf; homs
theorem h30_map : h30 (d.map f) = f (h30 d) := by simp only [h30, n30_map, k30_map, nn3_map, th_map, b1]; ptf; homs
theorem qs3_map : qs3 (d.map f) = f (qs3 d) := by simp only [qs3, j31_map, j30_map, e2w_map, j23_map]; ptf; homs
theorem qn3_map : qn3 (d.map f) = f (qn3 d) := by simp only [qn3, h31_map, h30_map, e2w_map, h23_map]; ptf; homs
theorem P3s_map : P3s (d.map f) = f (P3s d) := by simp only [P3s, qs3_map, gt3_map]; ptf; homs
theorem P3n_map : P3n (d.map f) = f (P3n d) := by simp only [P3n, gt3_map, qn3_map]; ptf; homs
theorem qs0_map : qs0 (d.map f) = f (qs0 d) := by simp only [qs0, e2w_map, j20_map, j30_map, tau_map]; ptf; homs
theorem P0s_map : P0s (d.map f) = f (P0s d) := by simp only [P0s, rb1_map, qs0_map]; ptf; homs
theorem q48_map : q48 (d.map f) = f (q48 d) := by simp only [q48, e2w_map, n21_map, k21_map, n20_map, k20_map, n23_map, n31_map, k31_map, n30_map, k30_map, tau_map, A2_map, A3_map, f2, f1]; ptf; homs
theorem a2v_map : a2v (d.map f) = f (a2v d) := by simp only [a2v]; ptf; homs
theorem a3v_map : a3v (d.map f) = f (a3v d) := by simp only [a3v]; ptf; homs
theorem b2v_map : b2v (d.map f) = f (b2v d) := by simp only [b2v]; ptf; homs
theorem b3v_map : b3v (d.map f) = f (b3v d) := by simp only [b3v]; ptf; homs
theorem N1a_map : N1a (d.map f) = f (N1a d) := by simp only [N1a, a2v_map, a3v_map]; ptf; homs
theorem N1b_map : N1b (d.map f) = f (N1b d) := by simp only [N1b, b2v_map, b3v_map]; ptf; homs
theorem e1a_map : e1a (d.map f) = f (e1a d) := by simp only [e1a, tau_map, N1b_map, N1a_map, e2w_map, A2_map, b2v_map, B2_map, a2v_map, A3_map, b3v_map, B3_map, a3v_map]; ptf; homs
theorem e1b_map : e1b (d.map f) = f (e1b d) := by simp only [e1b, tau_map, e2w_map, B2_map, B3_map]; ptf; homs
theorem e1_map : e1 (d.map f) = f (e1 d) := by rw [e1_eq, e1_eq, e1a_map, e1b_map, map_add]
theorem Gam_map : Gam (d.map f) = f (Gam d) := by simp only [Gam]; ptf; homs
theorem Vt_map : Vt (d.map f) (s.map f) = f (Vt d s) := by simp only [Vt]; ptf; homs
theorem z2_map : z2 (d.map f) (s.map f) = f (z2 d s) := by simp only [z2]; ptf; homs
theorem m2_map : m2 (d.map f) (s.map f) = f (m2 d s) := by simp only [m2, Vt_map]; ptf; homs
theorem z3_map : z3 (d.map f) (s.map f) = f (z3 d s) := by simp only [z3]; ptf; homs
theorem m3_map : m3 (d.map f) (s.map f) = f (m3 d s) := by simp only [m3, Vt_map]; ptf; homs
theorem oLt_map : oLt (d.map f) (s.map f) = f (oLt d s) := by simp only [oLt]; ptf; homs
theorem t20_map : t20 (d.map f) (s.map f) = f (t20 d s) := by simp only [t20, z2_map, oLt_map, m2_map]; ptf; homs
theorem t21_map : t21 (d.map f) (s.map f) = f (t21 d s) := by simp only [t21, z2_map, m2_map]; ptf; homs
theorem t30_map : t30 (d.map f) (s.map f) = f (t30 d s) := by simp only [t30, z3_map, oLt_map, m3_map]; ptf; homs
theorem t31_map : t31 (d.map f) (s.map f) = f (t31 d s) := by simp only [t31, z3_map, m3_map]; ptf; homs
theorem q8_map : q8 (d.map f) (s.map f) = f (q8 d s) := by simp only [q8, q48_map, e2w_map, P2s_map, z2_map, P2n_map, m2_map, P3s_map, z3_map, P3n_map, m3_map, P0s_map]; ptf; homs
theorem nearF_map (i : ℕ) : nearF (d.map f) (s.map f) i = f (nearF d s i) := by
  match i with
  | 0 => simp only [nearF, t20_map, t21_map, t30_map, t31_map, oLt_map, z2_map, z3_map, e2w_map, P2s_map, P3s_map, P2n_map, P3n_map, P0s_map]; ptf; homs
  | 1 => simp only [nearF, t20_map, t21_map, t30_map, t31_map, oLt_map, z2_map, z3_map, e2w_map, P2s_map, P3s_map, P2n_map, P3n_map, P0s_map]; ptf; homs
  | 2 => simp only [nearF, t20_map, t21_map, t30_map, t31_map, oLt_map, z2_map, z3_map, e2w_map, P2s_map, P3s_map, P2n_map, P3n_map, P0s_map]; ptf; homs
  | 3 => simp only [nearF, t20_map, t21_map, t30_map, t31_map, oLt_map, z2_map, z3_map, e2w_map, P2s_map, P3s_map, P2n_map, P3n_map, P0s_map]; ptf; homs
  | 4 => simp only [nearF, t20_map, t21_map, t30_map, t31_map, oLt_map, z2_map, z3_map, e2w_map, P2s_map, P3s_map, P2n_map, P3n_map, P0s_map]; ptf; homs
  | (n+5) => exact (map_zero f).symm
theorem near_map (h : Near d s) : Near (d.map f) (s.map f) :=
  (near_iff _ _).mpr fun i hi => by rw [nearF_map, (near_iff d s).mp h i hi, map_zero]
end

/-! ## scaling -/
section
variable {K : Type*} [Field K]

/-- the forcing and the first order letters times `k` -/
def Nd.sc (k : K) (d : Nd K) : Nd K :=
  { d with g0 := k * d.g0, g1 := k * d.g1, g2 := k * d.g2, g3 := k * d.g3, Uh := k * d.Uh, Lh := k * d.Lh, W := k * d.W, G := k * d.G, Q := k * d.Q }
/-- the second order letters times `c` -/
def N2.sc (c : K) (s : N2 K) : N2 K := ⟨c * s.Ut, c * s.Lt, c * s.Wt, c * s.Gt, c * s.Qt⟩

variable (k c : K) (d : Nd K) (s : N2 K)
theorem c_toPt : (d.sc k).toPt = d.toPt := rfl
theorem c_y0 : (d.sc k).y0 = d.y0 := rfl
theorem c_y1 : (d.sc k).y1 = d.y1 := rfl
theorem c_y2 : (d.sc k).y2 = d.y2 := rfl
theorem c_y3 : (d.sc k).y3 = d.y3 := rfl
theorem c_M : (d.sc k).M = d.M := rfl
theorem c_wo : (d.sc k).wo = d.wo := rfl
theorem c_g0 : (d.sc k).g0 = k * d.g0 := rfl
theorem c_g1 : (d.sc k).g1 = k * d.g1 := rfl
theorem c_g2 : (d.sc k).g2 = k * d.g2 := rfl
theorem c_g3 : (d.sc k).g3 = k * d.g3 := rfl
theorem c_Uh : (d.sc k).Uh = k * d.Uh := rfl
theorem c_Lh : (d.sc k).Lh = k * d.Lh := rfl
theorem c_W : (d.sc k).W = k * d.W := rfl
theorem c_G : (d.sc k).G = k * d.G := rfl
theorem c_Q : (d.sc k).Q = k * d.Q := rfl
theorem c_Ut : (s.sc c).Ut = c * s.Ut := rfl
theorem c_Lt : (s.sc c).Lt = c * s.Lt := rfl
theorem c_Wt : (s.sc c).Wt = c * s.Wt := rfl
theorem c_Gt : (s.sc c).Gt = c * s.Gt := rfl
theorem c_Qt : (s.sc c).Qt = c * s.Qt := rfl
local macro "scs" : tactic => `(tactic| ((try simp only [c_toPt, c_y0, c_y1, c_y2, c_y3, c_M, c_wo, c_g0, c_g1, c_g2, c_g3, c_Uh, c_Lh, c_W, c_G, c_Q, c_Ut, c_Lt, c_Wt, c_Gt, c_Qt]) <;> ring))
theorem e2w_sc : e2w (d.sc k) = e2w d := rfl
theorem Vn_sc : Vn (d.sc k) = k * Vn d := by simp only [Vn]; scs
theorem Sg2_sc : Sg2 (d.sc k) = k * Sg2 d := by simp only [Sg2]; scs
theorem Nn2_sc : Nn2 (d.sc k) = k * Nn2 d := by simp only [Nn2, Vn_sc]; scs
theorem sg3_sc : sg3 (d.sc k) = k * sg3 d := by simp only [sg3]; scs
theorem nn3_sc : nn3 (d.sc k) = k * nn3 d := by simp only [nn3, Vn_sc]; scs
theorem tau_sc : tau (d.sc k) = k * tau d := by simp only [tau, e2w_sc, Sg2_sc, Nn2_sc, sg3_sc, nn3_sc]; scs
theorem th_sc : th (d.sc k) = k * th d := by simp only [th, tau_sc]; scs
theorem la_sc : la (d.sc k) = k * la d := by simp only [la]; scs
theorem sl2_sc : sl2 (d.sc k) = k * sl2 d := by simp only [sl2, Sg2_sc, la_sc]; scs
theorem sl3_sc : sl3 (d.sc k) = k * sl3 d := by simp only [sl3, sg3_sc, la_sc]; scs
theorem A2_sc : A2 (d.sc k) = k * A2 d := by simp only [A2, Sg2_sc, Nn2_sc, la_sc, th_sc]; scs
theorem A3_sc : A3 (d.sc k) = k * A3 d := by simp only [A3, sg3_sc, nn3_sc, la_sc, th_sc]; scs
theorem B2_sc : B2 (d.sc k) = k * B2 d := by simp only [B2, Sg2_sc, Nn2_sc, la_sc, th_sc]; scs
theorem B3_sc : B3 (d.sc k) = k * B3 d := by simp only [B3, sg3_sc, nn3_sc, la_sc, th_sc]; scs
theorem k21_sc : k21 (d.sc k) = k * k21 d := by simp only [k21, Sg2_sc, Nn2_sc]; scs
theorem k20_sc : k20 (d.sc k) = k * k20 d := by simp only [k20, sl2_sc, Nn2_sc]; scs
theorem n21_sc : n21 (d.sc k) = k^2 * n21 d := by simp only [n21, Sg2_sc, Nn2_sc, th_sc]; scs
theorem n20_sc : n20 (d.sc k) = k^2 * n20 d := by simp only [n20, sl2_sc, Nn2_sc, th_sc]; scs
theorem n23_sc : n23 (d.sc k) = k^2 * n23 d := by simp only [n23, th_sc]; scs
theorem k31_sc : k31 (d.sc k) = k * k31 d := by simp only [k31, sg3_sc, nn3_sc]; scs
theorem k30_sc : k30 (d.sc k) = k * k30 d := by simp only [k30, sl3_sc, nn3_sc]; scs
theorem n31_sc : n31 (d.sc k) = k^2 * n31 d := by simp only [n31, sg3_sc, nn3_sc, th_sc]; scs
theorem n30_sc : n30 (d.sc k) = k^2 * n30 d := by simp only [n30, sl3_sc, nn3_sc, th_sc]; scs
theorem rb1_sc : rb1 (d.sc k) = k^2 * rb1 d := by simp only [rb1, tau_sc, e2w_sc, A2_sc, A3_sc]; scs
theorem gt2_sc : gt2 (d.sc k) = k^2 * gt2 d := by simp only [gt2, A2_sc, rb1_sc]; scs
theorem gt3_sc : gt3 (d.sc k) = k^2 * gt3 d := by simp only [gt3, A3_sc, rb1_sc]; scs
theorem u21_sc : u21 (d.sc k) = k * u21 d := by simp only [u21, Sg2_sc, th_sc]; scs
theorem u20_sc : u20 (d.sc k) = k * u20 d := by simp only [u20, sl2_sc, th_sc]; scs
theorem u23_sc : u23 (d.sc k) = k * u23 d := by simp only [u23, th_sc]; scs
theorem w21_sc : w21 (d.sc k) = k * w21 d := by simp only [w21, Nn2_sc, th_sc]; scs
theorem w20_sc : w20 (d.sc k) = k * w20 d := by simp only [w20, Nn2_sc, th_sc]; scs
theorem w23_sc : w23 (d.sc k) = k * w23 d := by simp only [w23, Vn_sc, th_sc]; scs
theorem j21_sc : j21 (d.sc k) = k^2 * j21 d := by simp only [j21, n21_sc, k21_sc, u21_sc, b2]; scs
theorem j20_sc : j20 (d.sc k) = k^2 * j20 d := by simp only [j20, n20_sc, k20_sc, u20_sc, b2]; scs
theorem j23_sc : j23 (d.sc k) = k^2 * j23 d := by simp only [j23, n23_sc, u23_sc, b2]; scs
theorem h21_sc : h21 (d.sc k) = k^2 * h21 d := by simp only [h21, n21_sc, k21_sc, w21_sc, b2]; scs
theorem h20_sc : h20 (d.sc k) = k^2 * h20 d := by simp only [h20, n20_sc, k20_sc, w20_sc, b2]; scs
theorem h23_sc : h23 (d.sc k) = k^2 * h23 d := by simp only [h23, n23_sc, w23_sc, b2]; scs
theorem qs2_sc : qs2 (d.sc k) = k^2 * qs2 d := by simp only [qs2, j21_sc, j20_sc, j23_sc]; scs
theorem qn2_sc : qn2 (d.sc k) = k^2 * qn2 d := by simp only [qn2, h20_sc, h21_sc, h23_sc]; scs
theorem P2s_sc : P2s (d.sc k) = k^2 * P2s d := by simp only [P2s, qs2_sc, gt2_sc]; scs
theorem P2n_sc : P2n (d.sc k) = k^2 * P2n d := by simp only [P2n, gt2_sc, qn2_sc]; scs
theorem j31_sc : j31 (d.sc k) = k^2 * j31 d := by simp only [j31, n31_sc, k31_sc, sg3_sc, th_sc, b1]; scs
theorem j30_sc : j30 (d.sc k) = k^2 * j30 d := by simp only [j30, n30_sc, k30_sc, sl3_sc, th_sc, b1]; scs
theorem h31_sc : h31 (d.sc k) = k^2 * h31 d := by simp only [h31, n31_sc, k31_sc, nn3_sc, th_sc, b1]; scs
theorem h30_sc : h30 (d.sc k) = k^2 * h30 d := by simp only [h30, n30_sc, k30_sc, nn3_sc, th_sc, b1]; scs
theorem qs3_sc : qs3 (d.sc k) = k^2 * qs3 d := by simp only [qs3, j31_sc, j30_sc, e2w_sc, j23_sc]; scs
theorem qn3_sc : qn3 (d.sc k) = k^2 * qn3 d := by simp only [qn3, h31_sc, h30_sc, e2w_sc, h23_sc]; scs
theorem P3s_sc : P3s (d.sc k) = k^2 * P3s d := by simp only [P3s, qs3_sc, gt3_sc]; scs
theorem P3n_sc : P3n (d.sc k) = k^2 * P3n d := by simp only [P3n, gt3_sc, qn3_sc]; scs
theorem qs0_sc : qs0 (d.sc k) = k^2 * qs0 d := by simp only [qs0, e2w_sc, j20_sc, j30_sc, tau_sc]; scs
theorem P0s_sc : P0s (d.sc k) = k^2 * P0s d := by simp only [P0s, rb1_sc, qs0_sc]; scs
theorem q48_sc : q48 (d.sc k) = k^4 * q48 d := by simp only [q48, e2w_sc, n21_sc, k21_sc, n20_sc, k20_sc, n23_sc, n31_sc, k31_sc, n30_sc, k30_sc, tau_sc, A2_sc, A3_sc, f2, f1]; scs
theorem a2v_sc : a2v (d.sc k) = a2v d := rfl
theorem a3v_sc : a3v (d.sc k) = a3v d := rfl
theorem b2v_sc : b2v (d.sc k) = b2v d := rfl
theorem b3v_sc : b3v (d.sc k) = b3v d := rfl
theorem N1a_sc : N1a (d.sc k) = N1a d := rfl
theorem N1b_sc : N1b (d.sc k) = N1b d := rfl
theorem e1a_sc : e1a (d.sc k) = k^2 * e1a d := by simp only [e1a, tau_sc, N1b_sc, N1a_sc, e2w_sc, A2_sc, b2v_sc, B2_sc, a2v_sc, A3_sc, b3v_sc, B3_sc, a3v_sc]; scs
theorem e1b_sc : e1b (d.sc k) = k * e1b d := by simp only [e1b, tau_sc, e2w_sc, B2_sc, B3_sc]; scs
theorem Gam_sc : Gam (d.sc k) = k * Gam d := by simp only [Gam]; scs
theorem Vt_sc : Vt (d.sc k) (s.sc c) = c * Vt d s := by simp only [Vt]; scs
theorem z2_sc : z2 (d.sc k) (s.sc c) = c * z2 d s := by simp only [z2]; scs
theorem m2_sc : m2 (d.sc k) (s.sc c) = c * m2 d s := by simp only [m2, Vt_sc]; scs
theorem z3_sc : z3 (d.sc k) (s.sc c) = c * z3 d s := by simp only [z3]; scs
theorem m3_sc : m3 (d.sc k) (s.sc c) = c * m3 d s := by simp only [m3, Vt_sc]; scs
theorem oLt_sc : oLt (d.sc k) (s.sc c) = c * oLt d s := by simp only [oLt]; scs
theorem t20_sc : t20 (d.sc k) (s.sc c) = c * t20 d s := by simp only [t20, z2_sc, oLt_sc, m2_sc]; scs
theorem t21_sc : t21 (d.sc k) (s.sc c) = c * t21 d s := by simp only [t21, z2_sc, m2_sc]; scs
theorem t30_sc : t30 (d.sc k) (s.sc c) = c * t30 d s := by simp only [t30, z3_sc, oLt_sc, m3_sc]; scs
theorem t31_sc : t31 (d.sc k) (s.sc c) = c * t31 d s := by simp only [t31, z3_sc, m3_sc]; scs
theorem q8_sc : q8 (d.sc k) (s.sc (k^2)) = k^4 * q8 d s := by simp only [q8, q48_sc, e2w_sc, P2s_sc, z2_sc, P2n_sc, m2_sc, P3s_sc, z3_sc, P3n_sc, m3_sc, P0s_sc]; scs
theorem nearF_sc (i : ℕ) : nearF (d.sc k) (s.sc (k^2)) i = k^2 * nearF d s i := by
  match i with
  | 0 => simp only [nearF, t20_sc, t21_sc, t30_sc, t31_sc, oLt_sc, z2_sc, z3_sc, e2w_sc, P2s_sc, P3s_sc, P2n_sc, P3n_sc, P0s_sc]; scs
  | 1 => simp only [nearF, t20_sc, t21_sc, t30_sc, t31_sc, oLt_sc, z2_sc, z3_sc, e2w_sc, P2s_sc, P3s_sc, P2n_sc, P3n_sc, P0s_sc]; scs
  | 2 => simp only [nearF, t20_sc, t21_sc, t30_sc, t31_sc, oLt_sc, z2_sc, z3_sc, e2w_sc, P2s_sc, P3s_sc, P2n_sc, P3n_sc, P0s_sc]; scs
  | 3 => simp only [nearF, t20_sc, t21_sc, t30_sc, t31_sc, oLt_sc, z2_sc, z3_sc, e2w_sc, P2s_sc, P3s_sc, P2n_sc, P3n_sc, P0s_sc]; scs
  | 4 => simp only [nearF, t20_sc, t21_sc, t30_sc, t31_sc, oLt_sc, z2_sc, z3_sc, e2w_sc, P2s_sc, P3s_sc, P2n_sc, P3n_sc, P0s_sc]; scs
  | (n+5) => exact (mul_zero _).symm
theorem near_sc (h : Near d s) : Near (d.sc k) (s.sc (k^2)) :=
  (near_iff _ _).mpr fun i hi => by rw [nearF_sc, (near_iff d s).mp h i hi, mul_zero]
end

/-! ## the line of second order letters -/
section
variable {K : Type*} [Field K]

/-- `s + e (s' - s)`, letter by letter -/
def lineN (s s' : N2 K) (e : K) : N2 K := ⟨s.Ut + e * (s'.Ut - s.Ut), s.Lt + e * (s'.Lt - s.Lt), s.Wt + e * (s'.Wt - s.Wt), s.Gt + e * (s'.Gt - s.Gt), s.Qt + e * (s'.Qt - s.Qt)⟩

variable (d : Nd K) (s s' : N2 K) (e : K)
theorem l_Ut : (lineN s s' e).Ut = s.Ut + e * (s'.Ut - s.Ut) := rfl
theorem l_Lt : (lineN s s' e).Lt = s.Lt + e * (s'.Lt - s.Lt) := rfl
theorem l_Wt : (lineN s s' e).Wt = s.Wt + e * (s'.Wt - s.Wt) := rfl
theorem l_Gt : (lineN s s' e).Gt = s.Gt + e * (s'.Gt - s.Gt) := rfl
theorem l_Qt : (lineN s s' e).Qt = s.Qt + e * (s'.Qt - s.Qt) := rfl
local macro "lns" : tactic => `(tactic| ((try simp only [l_Ut, l_Lt, l_Wt, l_Gt, l_Qt]) <;> ring))
theorem Vt_line : Vt d (lineN s s' e) = (1 - e) * Vt d s + e * Vt d s' := by simp only [Vt]; lns
theorem z2_line : z2 d (lineN s s' e) = (1 - e) * z2 d s + e * z2 d s' := by simp only [z2]; lns
theorem m2_line : m2 d (lineN s s' e) = (1 - e) * m2 d s + e * m2 d s' := by simp only [m2, Vt_line]; lns
theorem z3_line : z3 d (lineN s s' e) = (1 - e) * z3 d s + e * z3 d s' := by simp only [z3]; lns
theorem m3_line : m3 d (lineN s s' e) = (1 - e) * m3 d s + e * m3 d s' := by simp only [m3, Vt_line]; lns
theorem oLt_line : oLt d (lineN s s' e) = (1 - e) * oLt d s + e * oLt d s' := by simp only [oLt]; lns
theorem t20_line : t20 d (lineN s s' e) = (1 - e) * t20 d s + e * t20 d s' := by simp only [t20, z2_line, oLt_line, m2_line]; lns
theorem t21_line : t21 d (lineN s s' e) = (1 - e) * t21 d s + e * t21 d s' := by simp only [t21, z2_line, m2_line]; lns
theorem t30_line : t30 d (lineN s s' e) = (1 - e) * t30 d s + e * t30 d s' := by simp only [t30, z3_line, oLt_line, m3_line]; lns
theorem t31_line : t31 d (lineN s s' e) = (1 - e) * t31 d s + e * t31 d s' := by simp only [t31, z3_line, m3_line]; lns
theorem q8_line : q8 d (lineN s s' e) = (1 - e) * q8 d s + e * q8 d s' := by simp only [q8, z2_line, m2_line, z3_line, m3_line]; lns
theorem nearF_line (i : ℕ) : nearF d (lineN s s' e) i = (1 - e) * nearF d s i + e * nearF d s' i := by
  match i with
  | 0 => simp only [nearF, t20_line, t21_line, t30_line, t31_line, oLt_line, z2_line, z3_line]; lns
  | 1 => simp only [nearF, t20_line, t21_line, t30_line, t31_line, oLt_line, z2_line, z3_line]; lns
  | 2 => simp only [nearF, t20_line, t21_line, t30_line, t31_line, oLt_line, z2_line, z3_line]; lns
  | 3 => simp only [nearF, t20_line, t21_line, t30_line, t31_line, oLt_line, z2_line, z3_line]; lns
  | 4 => simp only [nearF, t20_line, t21_line, t30_line, t31_line, oLt_line, z2_line, z3_line]; lns
  | (n+5) => show (0:K) = (1 - e) * 0 + e * 0; ring
end

end P32N

#print axioms P32N.near_iff
#print axioms P32N.nearF_map
#print axioms P32N.q8_map
#print axioms P32N.nearF_sc
#print axioms P32N.q8_sc
#print axioms P32N.e1a_sc
#print axioms P32N.e1b_sc
#print axioms P32N.nearF_line
#print axioms P32N.q8_line
