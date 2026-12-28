import MmDisc1.GrpBlkV3
import PTMF3Leaf_Pack6_v2

set_option autoImplicit false
set_option maxRecDepth 200000

/-! Block of the 12 classes near T*, constants of the cell: box -35-17 root 2, m1c 75161936 m2c 85899350 hq 5368709 Tc 2210119 dT 2210119 (mmDisc1 py/mmd_grptile_v3.py). -/

namespace GrpD_Wm35m17_2_k_1

open PTM PTMGb1 PTMF3Leaf MmGroup1 MmGroup1.S3 MmInt1.E MmDisc1.G MmDisc1.KS

noncomputable section

noncomputable def B : D3PTM.NP2.NPBox := ⟨LAY6, LAY6, (nat_lit 75161936), (nat_lit 85899350), (nat_lit 5368709), 0, 0, 0, [], [], [], [], [], [], []⟩
noncomputable def t : TileB := ⟨B, (Int.ofNat (nat_lit 2210119)), (Int.ofNat (nat_lit 2210119)), ⟨(Int.ofNat (nat_lit 893248)), (Int.ofNat (nat_lit 27094253)), (Int.ofNat (nat_lit 15669315)), (Int.ofNat (nat_lit 434441295)), (Int.ofNat (nat_lit 23162872)), (Int.ofNat (nat_lit 216136419)), (Int.ofNat (nat_lit 54158295)), (Int.negSucc (nat_lit 1782637)), (nat_lit 144750)⟩, (nat_lit 172087159), (nat_lit 269433), (nat_lit 0), (nat_lit 0), []⟩
def r15 : ℕ := (nat_lit 487727579788296)
def Mq : ℕ := (nat_lit 6050876)
/-- the pins of the cell -/
noncomputable def pins : List CM := pinsE LAY6 (B.m1c : ℤ) (B.m2c : ℤ) (B.hq : ℤ) t.Tc t.dT

end

end GrpD_Wm35m17_2_k_1

