import NPAL1.PR4N1H150.P044.Piece
import NPAL1.PieceUWideV1

set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false

/-! # NPAL1.PR4N1H150.P044.PieceW (npaLean1 npa_widen_u_v1): the piece with its U radius widened from 0.0125 to 0.0205 (same records, NPAL1.FNRW.pieceNR5kTW) for the route router check (largest left side 0.0178) -/

namespace NPAL1.PR4N1H150.P044

open HA1.GK L8B.F1.Iv HA1.GK.TM2 HRA1.RA NPAL1.RAG NPAL1.FNR

noncomputable def U2 : KDataA where
  k := 3
  n := 1
  F := fun _ => NPAL1.FNR.FUQ
  pc := fun t => ([(64273540249691185228901), (3204953467166575739805357), (1201701240230985923089998)]).getD t 0
  h := fun t => ([(5386053784706461218214), (216758391981521160481829), (7224579383643251616178)]).getD t 0
  cR := fun j => ([(-1247637134882005070118912)]).getD j 0
  cI := fun j => ([(-7456721066734804533248)]).getD j 0
  V := fun a t => (([[(0), (0), (-7458062674174551261184)], [(0), (0), (1251488586710556489023488)]]).getD a []).getD t 0
  rR := fun j => ([(24782979302099898081476)]).getD j 0
  rI := fun j => ([(24782979302099898081476)]).getD j 0
  Y := fun a c => (([[(44847596267628), (314693807459443192889344)], [(-314693807459443192889344), (44847596267628)]]).getD a []).getD c 0

theorem U2_ok : U2.kcheckA = true := by decide +kernel

noncomputable def pieceW : RGK1.D3G.PieceC (D3ASM1.Core.LeadCoreSU 1) :=
  NPAL1.FNRW.pieceNR5kTW (23 / 32 : ℚ) (185 / 256 : ℚ) (1051 / 1250 : ℚ) (43 / 50 : ℚ) (249 / 250 : ℚ) (1 : ℚ) (by decide +kernel) cenK widK (by decide +kernel) (by decide +kernel)
    U U2 (by decide +kernel) U2_ok (by decide +kernel) rfl rfl aU (by decide) rfl (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl rfl 1 7 (by decide)
    (by decide +kernel) 119192379988073343254328300 (by decide +kernel) 120 tag kc T okAll (pairs_of_pairsB 120 check pairsOK) (by norm_num)

end NPAL1.PR4N1H150.P044

#print axioms NPAL1.PR4N1H150.P044.pieceW
