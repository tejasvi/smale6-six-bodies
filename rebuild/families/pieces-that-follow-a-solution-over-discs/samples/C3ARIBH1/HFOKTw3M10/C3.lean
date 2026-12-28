import C3ARIBH1.HFKitOV1
import C3ARIBH1.OKTw3M10.C3

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

/-! # C3ARIBH1.HFOKTw3M10.C3 (c3aRibH1, hf_emit_v2.py): hfinP payload `HFOKO` of pieces 24..31 of OKTw3M10 (kind O, e0 648518346341351424, h0 4503599627370496): own degree-6 gapOK2 8, twins 0, failing 0 (chain route, `nsFail`). -/

namespace C3ARIBH1.HFOKTw3M10.C3

open C143ESC.TM C143ESC.Piece C143ESC.Pack C3ARIBF.TwoPt C3ARIBF.GapS16V2 C3ARIBH1.HFKitO

def g0 : QC × QC × List Cell1 := ((((15 : ℚ) / 16), ((0 : ℚ) / 1)), (((-15 : ℚ) / 16), ((0 : ℚ) / 1)), [⟨((-1 : ℚ) / 1), ((1 : ℚ) / 1), ((0 : ℚ) / 1), ((1 : ℚ) / 1)⟩])
theorem gap0 : gapOK2 (decode C3ARIBH1.OKTw3M10.C3.n0).d g0.1 g0.2.1 g0.2.2 = true := by decide +kernel
theorem hf0 : HFOKO 648518346341351424 4503599627370496 C3ARIBH1.OKTw3M10.C3.n0 :=
  HFOKO_of_own _ 648518346341351424 4503599627370496 C3ARIBH1.OKTw3M10.C3.ok0 g0.1 g0.2.1 g0.2.2 gap0
def g1 : QC × QC × List Cell1 := ((((15 : ℚ) / 16), ((0 : ℚ) / 1)), (((-15 : ℚ) / 16), ((0 : ℚ) / 1)), [⟨((-1 : ℚ) / 1), ((1 : ℚ) / 1), ((0 : ℚ) / 1), ((1 : ℚ) / 1)⟩])
theorem gap1 : gapOK2 (decode C3ARIBH1.OKTw3M10.C3.n1).d g1.1 g1.2.1 g1.2.2 = true := by decide +kernel
theorem hf1 : HFOKO 648518346341351424 4503599627370496 C3ARIBH1.OKTw3M10.C3.n1 :=
  HFOKO_of_own _ 648518346341351424 4503599627370496 C3ARIBH1.OKTw3M10.C3.ok1 g1.1 g1.2.1 g1.2.2 gap1
def g2 : QC × QC × List Cell1 := ((((15 : ℚ) / 16), ((0 : ℚ) / 1)), (((-15 : ℚ) / 16), ((0 : ℚ) / 1)), [⟨((-1 : ℚ) / 1), ((1 : ℚ) / 1), ((0 : ℚ) / 1), ((1 : ℚ) / 1)⟩])
theorem gap2 : gapOK2 (decode C3ARIBH1.OKTw3M10.C3.n2).d g2.1 g2.2.1 g2.2.2 = true := by decide +kernel
theorem hf2 : HFOKO 648518346341351424 4503599627370496 C3ARIBH1.OKTw3M10.C3.n2 :=
  HFOKO_of_own _ 648518346341351424 4503599627370496 C3ARIBH1.OKTw3M10.C3.ok2 g2.1 g2.2.1 g2.2.2 gap2
def g3 : QC × QC × List Cell1 := ((((15 : ℚ) / 16), ((0 : ℚ) / 1)), (((-15 : ℚ) / 16), ((0 : ℚ) / 1)), [⟨((-1 : ℚ) / 1), ((1 : ℚ) / 1), ((0 : ℚ) / 1), ((1 : ℚ) / 1)⟩])
theorem gap3 : gapOK2 (decode C3ARIBH1.OKTw3M10.C3.n3).d g3.1 g3.2.1 g3.2.2 = true := by decide +kernel
theorem hf3 : HFOKO 648518346341351424 4503599627370496 C3ARIBH1.OKTw3M10.C3.n3 :=
  HFOKO_of_own _ 648518346341351424 4503599627370496 C3ARIBH1.OKTw3M10.C3.ok3 g3.1 g3.2.1 g3.2.2 gap3
def g4 : QC × QC × List Cell1 := ((((15 : ℚ) / 16), ((0 : ℚ) / 1)), (((-15 : ℚ) / 16), ((0 : ℚ) / 1)), [⟨((-1 : ℚ) / 1), ((1 : ℚ) / 1), ((0 : ℚ) / 1), ((1 : ℚ) / 1)⟩])
theorem gap4 : gapOK2 (decode C3ARIBH1.OKTw3M10.C3.n4).d g4.1 g4.2.1 g4.2.2 = true := by decide +kernel
theorem hf4 : HFOKO 648518346341351424 4503599627370496 C3ARIBH1.OKTw3M10.C3.n4 :=
  HFOKO_of_own _ 648518346341351424 4503599627370496 C3ARIBH1.OKTw3M10.C3.ok4 g4.1 g4.2.1 g4.2.2 gap4
def g5 : QC × QC × List Cell1 := ((((15 : ℚ) / 16), ((0 : ℚ) / 1)), (((-15 : ℚ) / 16), ((0 : ℚ) / 1)), [⟨((-1 : ℚ) / 1), ((1 : ℚ) / 1), ((0 : ℚ) / 1), ((1 : ℚ) / 1)⟩])
theorem gap5 : gapOK2 (decode C3ARIBH1.OKTw3M10.C3.n5).d g5.1 g5.2.1 g5.2.2 = true := by decide +kernel
theorem hf5 : HFOKO 648518346341351424 4503599627370496 C3ARIBH1.OKTw3M10.C3.n5 :=
  HFOKO_of_own _ 648518346341351424 4503599627370496 C3ARIBH1.OKTw3M10.C3.ok5 g5.1 g5.2.1 g5.2.2 gap5
def g6 : QC × QC × List Cell1 := ((((15 : ℚ) / 16), ((0 : ℚ) / 1)), (((-15 : ℚ) / 16), ((0 : ℚ) / 1)), [⟨((-1 : ℚ) / 1), ((1 : ℚ) / 1), ((0 : ℚ) / 1), ((1 : ℚ) / 1)⟩])
theorem gap6 : gapOK2 (decode C3ARIBH1.OKTw3M10.C3.n6).d g6.1 g6.2.1 g6.2.2 = true := by decide +kernel
theorem hf6 : HFOKO 648518346341351424 4503599627370496 C3ARIBH1.OKTw3M10.C3.n6 :=
  HFOKO_of_own _ 648518346341351424 4503599627370496 C3ARIBH1.OKTw3M10.C3.ok6 g6.1 g6.2.1 g6.2.2 gap6
def g7 : QC × QC × List Cell1 := ((((15 : ℚ) / 16), ((0 : ℚ) / 1)), (((-15 : ℚ) / 16), ((0 : ℚ) / 1)), [⟨((-1 : ℚ) / 1), ((1 : ℚ) / 1), ((0 : ℚ) / 1), ((1 : ℚ) / 1)⟩])
theorem gap7 : gapOK2 (decode C3ARIBH1.OKTw3M10.C3.n7).d g7.1 g7.2.1 g7.2.2 = true := by decide +kernel
theorem hf7 : HFOKO 648518346341351424 4503599627370496 C3ARIBH1.OKTw3M10.C3.n7 :=
  HFOKO_of_own _ 648518346341351424 4503599627370496 C3ARIBH1.OKTw3M10.C3.ok7 g7.1 g7.2.1 g7.2.2 gap7

def nsHF : List ℕ := [C3ARIBH1.OKTw3M10.C3.n0, C3ARIBH1.OKTw3M10.C3.n1, C3ARIBH1.OKTw3M10.C3.n2, C3ARIBH1.OKTw3M10.C3.n3, C3ARIBH1.OKTw3M10.C3.n4, C3ARIBH1.OKTw3M10.C3.n5, C3ARIBH1.OKTw3M10.C3.n6, C3ARIBH1.OKTw3M10.C3.n7]

def nsFail : List ℕ := []

theorem nsHF_ok : ∀ n ∈ nsHF, HFOKO 648518346341351424 4503599627370496 n := by
  intro n hn
  simp only [nsHF, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7]

theorem ns_hf (hfail : ∀ n ∈ nsFail, HFOKO 648518346341351424 4503599627370496 n) : ∀ n ∈ C3ARIBH1.OKTw3M10.C3.ns, HFOKO 648518346341351424 4503599627370496 n := by
  intro n hn
  simp only [C3ARIBH1.OKTw3M10.C3.ns, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7]

end C3ARIBH1.HFOKTw3M10.C3

#print axioms C3ARIBH1.HFOKTw3M10.C3.nsHF_ok
#print axioms C3ARIBH1.HFOKTw3M10.C3.ns_hf
