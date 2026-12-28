import FWSW.ZBase

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 400000

/-! # FWSW.CFS (k2bFold1, 2026-12-24): the data of the flat charts, `Tijk.C` for the surface `T(i;j,k)` with the fourth body `l` at place 3 -/

/-- the surface T(0;1,2) -/
def FWSW.T012.C : FWSW.Z.CD := ⟨⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩⟩
/-- the surface T(0;1,3) -/
def FWSW.T013.C : FWSW.Z.CD := ⟨⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩⟩
/-- the surface T(0;2,3) -/
def FWSW.T023.C : FWSW.Z.CD := ⟨⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩⟩
/-- the surface T(1;0,2) -/
def FWSW.T102.C : FWSW.Z.CD := ⟨⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩⟩
/-- the surface T(1;0,3) -/
def FWSW.T103.C : FWSW.Z.CD := ⟨⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩⟩
/-- the surface T(1;2,3) -/
def FWSW.T123.C : FWSW.Z.CD := ⟨⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩⟩
/-- the surface T(2;0,1) -/
def FWSW.T201.C : FWSW.Z.CD := ⟨⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩⟩
/-- the surface T(2;0,3) -/
def FWSW.T203.C : FWSW.Z.CD := ⟨⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩⟩
/-- the surface T(2;1,3) -/
def FWSW.T213.C : FWSW.Z.CD := ⟨⟨![2, 1, 3, 0], ![3, 1, 0, 2], by decide, by decide⟩⟩
/-- the surface T(3;0,1) -/
def FWSW.T301.C : FWSW.Z.CD := ⟨⟨![3, 0, 1, 2], ![1, 2, 3, 0], by decide, by decide⟩⟩
/-- the surface T(3;0,2) -/
def FWSW.T302.C : FWSW.Z.CD := ⟨⟨![3, 0, 2, 1], ![1, 3, 2, 0], by decide, by decide⟩⟩
/-- the surface T(3;1,2) -/
def FWSW.T312.C : FWSW.Z.CD := ⟨⟨![3, 1, 2, 0], ![3, 1, 2, 0], by decide, by decide⟩⟩
