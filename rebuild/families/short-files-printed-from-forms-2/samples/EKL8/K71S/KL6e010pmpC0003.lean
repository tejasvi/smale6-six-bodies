import EKL8.K71S.KL6e010pmpC0003P00
import EKL8.K71S.KL6e010pmpC0003P01

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! # EKL8.K71S.KL6e010pmpC0003 (escKleaf8, py/ext_lay/ekl8_k71_emit_v2.py; input 33b, line 323): NUMBER 71 (or HOLD) in every rotation on the slab tube `PK2.KL6e010pmpC0003` of chart E inside the
layer `2/3 om^3 be^4 ≤ p ≤ 5/4 om^3 be^4`, masses in the common rows of F1u, F2u, Gu; 108 parts killed, 48 dropped (no mass). Standard axioms only. -/

noncomputable section

namespace EKL8.K71S.KL6e010pmpC0003

open PK2 PK2.RG MixTM5 MixTMS MixTMKitsW192 PK2.KL6e010pmpC0003 EKP1 EKX1 EKX1.PK NKTube NKTube.DC10 GBC127A1.TP EKL8.K71

def t6 : Tr := .ct 0 t7 t8
def c6 : Cell := ⟨⟨0, 18446744073709551616⟩, ⟨0, 18446744073709551616⟩, ⟨16140901064495857664, 2305843009213693952⟩⟩
theorem r6 : run T s t6 c6 = true := run_ct0 (d := c6) r7 r8
def t4 : Tr := .ct 2 t5 t6
def c4 : Cell := ⟨⟨0, 18446744073709551616⟩, ⟨0, 18446744073709551616⟩, ⟨13835058055282163712, 4611686018427387904⟩⟩
theorem r4 : run T s t4 c4 = true := run_ct2 (d := c4) r5 r6
def t2 : Tr := .ct 2 t3 t4
def c2 : Cell := ⟨⟨0, 18446744073709551616⟩, ⟨0, 18446744073709551616⟩, ⟨9223372036854775808, 9223372036854775808⟩⟩
theorem r2 : run T s t2 c2 = true := run_ct2 (d := c2) r3 r4
def t0 : Tr := .ct 2 t1 t2
def c0 : Cell := ⟨⟨0, 18446744073709551616⟩, ⟨0, 18446744073709551616⟩, ⟨0, 18446744073709551616⟩⟩
theorem r0 : run T s t0 c0 = true := run_ct2 (d := c0) r1 r2

theorem dOK : DiagOK T (tri s.c0 s.c1 s.c2) (tri s.h0 s.h1 s.h2) := ⟨rfl, by decide⟩

/-- **number 71 or HOLD on the whole slab inside the layer** -/
theorem tri71 : ∀ y ∈ VE.RegE psi1 V2.pbo1 T, Z10 y.1 y.2 →
    ((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) * (V2.pbo1 y.1 2 ^ 3 * V2.pbo1 y.1 1 ^ 4) ≤ V2.pbo1 y.1 0 → V2.pbo1 y.1 0 ≤ ((5 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) * (V2.pbo1 y.1 2 ^ 3 * V2.pbo1 y.1 1 ^ 4) →
    y.1 2 ≤ 140 * y.1 1 → 1024 * y.1 1 ≤ 81 * y.1 2 → y.1 0 ≤ y.1 1 → TriHK y :=
  slab_triHK boxOK rfl s dOK (by decide) (by decide) t0 r0

end EKL8.K71S.KL6e010pmpC0003

#print axioms EKL8.K71S.KL6e010pmpC0003.tri71
