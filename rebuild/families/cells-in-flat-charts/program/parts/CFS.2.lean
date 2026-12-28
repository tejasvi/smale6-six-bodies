import FWSU.ZBase

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 400000

/-! # FWSU.CFS (k2bFold1, 2026-12-24): the data of the flat charts, `Sijk.C` for the surface `S(i;j,k)` with the fourth body `l` at place 3 -/

/-- the surface S(0;1,2) -/
def FWSU.S012.C : FWSU.Z.CD := ⟨⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩⟩
/-- the surface S(0;1,3) -/
def FWSU.S013.C : FWSU.Z.CD := ⟨⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩⟩
/-- the surface S(0;2,3) -/
def FWSU.S023.C : FWSU.Z.CD := ⟨⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩⟩
/-- the surface S(1;0,2) -/
def FWSU.S102.C : FWSU.Z.CD := ⟨⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩⟩
/-- the surface S(1;0,3) -/
def FWSU.S103.C : FWSU.Z.CD := ⟨⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩⟩
/-- the surface S(1;2,3) -/
def FWSU.S123.C : FWSU.Z.CD := ⟨⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩⟩
/-- the surface S(2;0,1) -/
def FWSU.S201.C : FWSU.Z.CD := ⟨⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩⟩
/-- the surface S(2;0,3) -/
def FWSU.S203.C : FWSU.Z.CD := ⟨⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩⟩
/-- the surface S(2;1,3) -/
def FWSU.S213.C : FWSU.Z.CD := ⟨⟨![2, 1, 3, 0], ![3, 1, 0, 2], by decide, by decide⟩⟩
/-- the surface S(3;0,1) -/
def FWSU.S301.C : FWSU.Z.CD := ⟨⟨![3, 0, 1, 2], ![1, 2, 3, 0], by decide, by decide⟩⟩
/-- the surface S(3;0,2) -/
def FWSU.S302.C : FWSU.Z.CD := ⟨⟨![3, 0, 2, 1], ![1, 3, 2, 0], by decide, by decide⟩⟩
/-- the surface S(3;1,2) -/
def FWSU.S312.C : FWSU.Z.CD := ⟨⟨![3, 1, 2, 0], ![3, 1, 2, 0], by decide, by decide⟩⟩
