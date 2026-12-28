import E1CFND.T.RMDR0EQI001g00y00L121n2.C0
import E1CFND.T.RMDR0EQI001g00y00L121n2.C1
import E1CFND.T.RMDR0EQI001g00y00L121n2.C2
import E1CFND.T.RMDR0EQI001g00y00L121n2.C3
import EFKS.CheckSoundV1
import E3CF.TubeV2
import E3CF.ChartE1NV1
import E3CF.ChunkV1

/-! E1CFND.T.RMDR0EQI001g00y00L121n2.Asm (e1FoldP1, e1cfND1 py/e1ncf_asm_v1.py): PieceFacts of the E1N (rotated E1) tube RMDR0EQI001g00y00L121n2 on its node box (chunk glue +
e3foldKit1 `E3CF.CheckSoundV1.hyp_of_check` + e3ChartFold1 `E3CF.TubeV1.FoldRect.pieceFactsE1N`). HELD (N19 lineage). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace E1CFND.T.RMDR0EQI001g00y00L121n2

open E3CF.CheckV1 E3CF.ChunkV1

theorem allI : interChunk T 0 32 = true := by
  have a0 : interChunk T 0 4 = true := chkI_0
  have a1 : interChunk T 0 8 = true := chunk_append (interAt T) 0 4 4 a0 chkI_4
  have a2 : interChunk T 0 12 = true := chunk_append (interAt T) 0 8 4 a1 chkI_8
  have a3 : interChunk T 0 16 = true := chunk_append (interAt T) 0 12 4 a2 chkI_12
  have a4 : interChunk T 0 20 = true := chunk_append (interAt T) 0 16 4 a3 chkI_16
  have a5 : interChunk T 0 24 = true := chunk_append (interAt T) 0 20 4 a4 chkI_20
  have a6 : interChunk T 0 28 = true := chunk_append (interAt T) 0 24 4 a5 chkI_24
  have a7 : interChunk T 0 32 = true := chunk_append (interAt T) 0 28 4 a6 chkI_28
  exact a7

theorem allE : edgeChunk T 0 32 = true := by
  have a0 : edgeChunk T 0 4 = true := chkE_0
  have a1 : edgeChunk T 0 8 = true := chunk_append (edgeAt T) 0 4 4 a0 chkE_4
  have a2 : edgeChunk T 0 12 = true := chunk_append (edgeAt T) 0 8 4 a1 chkE_8
  have a3 : edgeChunk T 0 16 = true := chunk_append (edgeAt T) 0 12 4 a2 chkE_12
  have a4 : edgeChunk T 0 20 = true := chunk_append (edgeAt T) 0 16 4 a3 chkE_16
  have a5 : edgeChunk T 0 24 = true := chunk_append (edgeAt T) 0 20 4 a4 chkE_20
  have a6 : edgeChunk T 0 28 = true := chunk_append (edgeAt T) 0 24 4 a5 chkE_24
  have a7 : edgeChunk T 0 32 = true := chunk_append (edgeAt T) 0 28 4 a6 chkE_28
  exact a7

theorem hyp : F.Hyp CTK.E1V1.R1N :=
  E3CF.CheckSoundV1.hyp_of_check T CTK.E1V1.instNC_R1N.out chkG (interAll_of_chunk T 32 allI)
    (edgeAll_of_chunk T 32 allE)

/-- **the E1N (rotated E1, Re w0 > 0) tube RMDR0EQI001g00y00L121n2 is a strip-cell kit piece on its node box** (box ints at scale 2^80) -/
theorem pf80 : HpZ1.StripCellKitV1.PieceFacts (((3645666924775366104973312 : Int) : ℝ) / HpureTM3SoundV3.scR) (((3646847516396083516276736 : Int) : ℝ) / HpureTM3SoundV3.scR)
    (((11182563831435319866032128 : Int) : ℝ) / HpureTM3SoundV3.scR) (((11187286197918189511245824 : Int) : ℝ) / HpureTM3SoundV3.scR) (F.tubeC CTK.E1V1.E1NC) :=
  E3CF.TubeV1.FoldRect.pieceFactsE1N F hyp

end E1CFND.T.RMDR0EQI001g00y00L121n2

#print axioms E1CFND.T.RMDR0EQI001g00y00L121n2.hyp
#print axioms E1CFND.T.RMDR0EQI001g00y00L121n2.pf80

