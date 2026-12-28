import FWSE.ZBase

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 400000

/-! # FWSE.CFS (k2bFold1, 2026-12-24): the data of the flat charts, `Sijk.C` for the surface `S(i;j,k)` with the fourth body `l` at place 3 -/

/-- the surface S(0;1,2) -/
def FWSE.S012.C : FWSE.Z.CD := ⟨⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩⟩
/-- the surface S(0;1,3) -/
def FWSE.S013.C : FWSE.Z.CD := ⟨⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩⟩
/-- the surface S(0;2,3) -/
def FWSE.S023.C : FWSE.Z.CD := ⟨⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩⟩
/-- the surface S(1;0,2) -/
def FWSE.S102.C : FWSE.Z.CD := ⟨⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩⟩
/-- the surface S(1;0,3) -/
def FWSE.S103.C : FWSE.Z.CD := ⟨⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩⟩
/-- the surface S(1;2,3) -/
def FWSE.S123.C : FWSE.Z.CD := ⟨⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩⟩
/-- the surface S(2;0,1) -/
def FWSE.S201.C : FWSE.Z.CD := ⟨⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩⟩
/-- the surface S(2;0,3) -/
def FWSE.S203.C : FWSE.Z.CD := ⟨⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩⟩
/-- the surface S(2;1,3) -/
def FWSE.S213.C : FWSE.Z.CD := ⟨⟨![2, 1, 3, 0], ![3, 1, 0, 2], by decide, by decide⟩⟩
/-- the surface S(3;0,1) -/
def FWSE.S301.C : FWSE.Z.CD := ⟨⟨![3, 0, 1, 2], ![1, 2, 3, 0], by decide, by decide⟩⟩
/-- the surface S(3;0,2) -/
def FWSE.S302.C : FWSE.Z.CD := ⟨⟨![3, 0, 2, 1], ![1, 3, 2, 0], by decide, by decide⟩⟩
/-- the surface S(3;1,2) -/
def FWSE.S312.C : FWSE.Z.CD := ⟨⟨![3, 1, 2, 0], ![3, 1, 2, 0], by decide, by decide⟩⟩
