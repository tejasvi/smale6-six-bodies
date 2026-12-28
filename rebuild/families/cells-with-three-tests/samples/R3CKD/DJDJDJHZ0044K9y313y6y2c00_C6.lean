import EDReg.SplitV1
import C147E.DJDJDJHZ0044K9y313y6y2c00
import R3CKS.RJDJDJDJHZ0044K9y313y6y2y6T
import R3CKD.RJDJDJDJHZ0044K9y313y6y2y6c00_C0
import R3CKD.RJDJDJDJHZ0044K9y313y6y2y6c00_C1
import R3CKD.RJDJDJDJHZ0044K9y313y6y2y6c00_C2
import R3CKD.RJDJDJDJHZ0044K9y313y6y2y6c00_C3
import R3CKD.RJDJDJDJHZ0044K9y313y6y2y6c00_C4
import R3CKD.RJDJDJDJHZ0044K9y313y6y2y6c00_C5
import R3CKD.RJDJDJDJHZ0044K9y313y6y2y6c00_C6
import R3CKD.RJDJDJDJHZ0044K9y313y6y2y6c00_C7

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-! # R3CKD.DJDJDJHZ0044K9y313y6y2c00_C6 (r3a3end1b ck/lib/top_emit_v1.py): cell C147E.DJDJDJHZ0044K9y313y6y2c00.C6 (piece DJDJDJHZ0044K9y313y6y2, chart GZ0044K9), killed by way of its 8 small cells (halved once in all directions, own certificates, R3CKS.RJDJDJDJHZ0044K9y313y6y2y6T): escDesk1's EDReg.killed_of_tree, degKill1's kill on every small cell.  Standard axioms only. -/

namespace R3CKD.DJDJDJHZ0044K9y313y6y2c00_C6

open MixTMKitsW192 PK2 JR4K.BIG JR4K.BIG.TG JR4K.BIG.PC NKTube NKTube.DC10 GBC127A1.TP C147T3
open DegK2.T3Mix (T3M)

/-- the kills of the small cells -/
theorem all : AllZ (killedS ckGZ0044K9 T3M) R3CKS.RJDJDJDJHZ0044K9y313y6y2y6T.S0.tree := ⟨⟨⟨R3CKD.RJDJDJDJHZ0044K9y313y6y2y6c00_C0.k, R3CKD.RJDJDJDJHZ0044K9y313y6y2y6c00_C1.k⟩, ⟨R3CKD.RJDJDJDJHZ0044K9y313y6y2y6c00_C2.k, R3CKD.RJDJDJDJHZ0044K9y313y6y2y6c00_C3.k⟩⟩, ⟨⟨R3CKD.RJDJDJDJHZ0044K9y313y6y2y6c00_C4.k, R3CKD.RJDJDJDJHZ0044K9y313y6y2y6c00_C5.k⟩, ⟨R3CKD.RJDJDJDJHZ0044K9y313y6y2y6c00_C6.k, R3CKD.RJDJDJDJHZ0044K9y313y6y2y6c00_C7.k⟩⟩⟩

/-- **the cell, killed** over the masses with `m3 ≥ 60` -/
theorem kr0 : ∀ y ∈ tubeS ckGZ0044K9 C147E.DJDJDJHZ0044K9y313y6y2c00.C6.L, y.1 ∈ (m3Ge 2 12 3 (by decide) (by decide) (by decide) 60).R → Z10 y.1 y.2 → T3M y :=
  EDReg.killed_of_tree ckGZ0044K9 bdGZ0044K9 (m3Ge 2 12 3 (by decide) (by decide) (by decide) 60) T3M C147E.DJDJDJHZ0044K9y313y6y2c00.C6.L C147E.DJDJDJHZ0044K9y313y6y2c00.C6.o R3CKS.RJDJDJDJHZ0044K9y313y6y2y6T.S0.tree R3CKS.RJDJDJDJHZ0044K9y313y6y2y6T.S0.chk_ok R3CKS.RJDJDJDJHZ0044K9y313y6y2y6T.S0.ok_all
    (allZ_R ckGZ0044K9 bdGZ0044K9 (m3Ge 2 12 3 (by decide) (by decide) (by decide) 60) T3M _ _ all) (3062447746611937280, 18362301580696354816, 4755801206503243776) (by decide +kernel) (by decide +kernel) R3CKS.RJDJDJDJHZ0044K9y313y6y2y6c00.C0.L rfl (by decide +kernel)

/-- the same in the form of `EDReg.allZ_reg` -/
theorem kr : killedS ckGZ0044K9 (fun y => y.1 ∈ (m3Ge 2 12 3 (by decide) (by decide) (by decide) 60).R → T3M y) C147E.DJDJDJHZ0044K9y313y6y2c00.C6.L := fun y hy hz hR => kr0 y hy hR hz

/-- **the cell, killed** (its whole box lies in `m3 ≥ 60`) -/
theorem k : killedS ckGZ0044K9 T3M C147E.DJDJDJHZ0044K9y313y6y2c00.C6.L :=
  fun y hy hz => kr0 y hy (EDReg.m3_of_hi 2 12 3 60 C147E.DJDJDJHZ0044K9y313y6y2c00.C6.L.b (by decide +kernel) y.1 hy.1) hz

end R3CKD.DJDJDJHZ0044K9y313y6y2c00_C6

#print axioms R3CKD.DJDJDJHZ0044K9y313y6y2c00_C6.k
