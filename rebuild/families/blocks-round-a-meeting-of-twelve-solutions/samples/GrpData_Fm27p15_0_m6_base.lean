import MmDisc1.GrpBlkV3
import PTMF3Leaf_Pack6_v2

set_option autoImplicit false
set_option maxRecDepth 200000

/-! Block of the 12 classes near T*, constants of the cell: box -27+15 root 0, m1c 163745633 m2c 426812373 hq 2684356 Tc 865972780 dT 26843546 (mmDisc1 py/mmd_grptile_v3.py). -/

namespace GrpD_Fm27p15_0_m6

open PTM PTMGb1 PTMF3Leaf MmGroup1 MmGroup1.S3 MmInt1.E MmDisc1.G MmDisc1.KS

noncomputable section

noncomputable def B : D3PTM.NP2.NPBox := ⟨LAY6, LAY6, (nat_lit 163745633), (nat_lit 426812373), (nat_lit 2684356), 0, 0, 0, [], [], [], [], [], [], []⟩
noncomputable def t : TileB := ⟨B, (Int.ofNat (nat_lit 865972780)), (Int.ofNat (nat_lit 26843546)), ⟨(Int.negSucc (nat_lit 160052321)), (Int.negSucc (nat_lit 206535050)), (Int.negSucc (nat_lit 981574100)), (Int.negSucc (nat_lit 2000160212)), (Int.ofNat (nat_lit 439924409)), (Int.negSucc (nat_lit 886970599)), (Int.negSucc (nat_lit 248829215)), (Int.ofNat (nat_lit 188681670)), (nat_lit 652379)⟩, (nat_lit 1009688216), (nat_lit 9262), (nat_lit 989030148), (nat_lit 9300), []⟩
def r15 : ℕ := (nat_lit 2045385560215437)
def Mq : ℕ := (nat_lit 15735607)
/-- the pins of the cell -/
noncomputable def pins : List CM := pinsE LAY6 (B.m1c : ℤ) (B.m2c : ℤ) (B.hq : ℤ) t.Tc t.dT

end

end GrpD_Fm27p15_0_m6

