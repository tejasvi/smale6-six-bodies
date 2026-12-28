import PKL.RecX
import PKL.RecG1
import NPAP1L.KeyF4H
import NPAMMF3F.LFpq2t16w1916_12H
import NPAMMF3F.RPFpq2t16w1916_12_0
import NPAMMF3F.RowsPFeH

set_option autoImplicit false
set_option linter.all false
set_option maxRecDepth 1000000

namespace NPAMMF3F.HFpq2t16w1916_12_0
open MixTM5 MixTMS MixTMKitsW192

noncomputable def D : O3P1.TM4.KDataTC := KT4B.toD NPAP1L.KeyF4.k4 NPAMMF3F.RPFpq2t16w1916_12_0.r

theorem ex : PKL.EncS NPAP1L.KeyF4.k4 NPAMMF3F.RPFpq2t16w1916_12_0.r := PKL.exS_of_cert NPAP1L.KeyF4.k4 NPAMMF3F.RPFpq2t16w1916_12_0.r K8_lok NPAMMF3F.RowsPFeH.rows NPAMMF3F.LFpq2t16w1916_12H.htube0 NPAMMF3F.RPFpq2t16w1916_12_0.cv
theorem E : KT4B.KeyEq (NPAMMF1.PFM4V2.kfF4X ⟨4, by decide⟩) NPAP1L.KeyF4.k4 :=
  ⟨NPAP1L.KeyF4H.key4.k3, NPAP1L.KeyF4H.key4.n7, NPAP1L.KeyF4H.key4.hF, NPAP1L.KeyF4H.key4.hx, NPAP1L.KeyF4H.key4.hy, NPAP1L.KeyF4H.key4.hL⟩
theorem recG : NPTL1.RSG.RecG (NPAMMF1.PFM4V2.kfF4X ⟨4, by decide⟩) D.pc D.h 6 D :=
  PKL.recG_X E (List.Mem.head _) NPAP1L.KeyF4H.kill4_6 ex (PKL.tstA_facts NPAMMF3F.RPFpq2t16w1916_12_0.ts)
theorem rect : HKD.PTC.rectOKC D 7 (KT4Y.rcZ NPAMMF3F.RPFpq2t16w1916_12_0.b) = true := PKL.rect_X E (PKL.tstA_facts NPAMMF3F.RPFpq2t16w1916_12_0.ts)
theorem phPos : KT4Y.PosP D (KT4B.toCE NPAP1T.MMF3B.Fpq2t16w1916.LU.ph4) := (PKL.tstA_facts NPAMMF3F.RPFpq2t16w1916_12_0.ts).pos _ (List.Mem.tail _ (List.Mem.head _))

end NPAMMF3F.HFpq2t16w1916_12_0
