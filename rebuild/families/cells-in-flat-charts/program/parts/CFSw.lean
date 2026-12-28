import FWSW.CFS

set_option autoImplicit false

/-! # FWSW.CFSw (c31zbk1, 2026-12-25): the other twelve orders of the flat charts of FWSW.CFS: `Tijk.C` with j and k exchanged. The surface T(i;j,k) is the same as T(i;k,j); the third coordinate is the edge to the other body (cs34fD1, s3Legs1: in T(0;2,1) it is m3/m2, half the boxes along T(0;1,2)). Data only: the order of the four bodies and its inverse. -/

/-- the surface T(0;2,1), bodies in the order 0, 2, 1, 3 -/
def FWSW.T021.C : FWSW.Z.CD := ⟨⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩⟩
/-- the surface T(0;3,1), bodies in the order 0, 3, 1, 2 -/
def FWSW.T031.C : FWSW.Z.CD := ⟨⟨![0, 3, 1, 2], ![0, 2, 3, 1], by decide, by decide⟩⟩
/-- the surface T(0;3,2), bodies in the order 0, 3, 2, 1 -/
def FWSW.T032.C : FWSW.Z.CD := ⟨⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩⟩
/-- the surface T(1;2,0), bodies in the order 1, 2, 0, 3 -/
def FWSW.T120.C : FWSW.Z.CD := ⟨⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩⟩
/-- the surface T(1;3,0), bodies in the order 1, 3, 0, 2 -/
def FWSW.T130.C : FWSW.Z.CD := ⟨⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩⟩
/-- the surface T(1;3,2), bodies in the order 1, 3, 2, 0 -/
def FWSW.T132.C : FWSW.Z.CD := ⟨⟨![1, 3, 2, 0], ![3, 0, 2, 1], by decide, by decide⟩⟩
/-- the surface T(2;1,0), bodies in the order 2, 1, 0, 3 -/
def FWSW.T210.C : FWSW.Z.CD := ⟨⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩⟩
/-- the surface T(2;3,0), bodies in the order 2, 3, 0, 1 -/
def FWSW.T230.C : FWSW.Z.CD := ⟨⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩⟩
/-- the surface T(2;3,1), bodies in the order 2, 3, 1, 0 -/
def FWSW.T231.C : FWSW.Z.CD := ⟨⟨![2, 3, 1, 0], ![3, 2, 0, 1], by decide, by decide⟩⟩
/-- the surface T(3;1,0), bodies in the order 3, 1, 0, 2 -/
def FWSW.T310.C : FWSW.Z.CD := ⟨⟨![3, 1, 0, 2], ![2, 1, 3, 0], by decide, by decide⟩⟩
/-- the surface T(3;2,0), bodies in the order 3, 2, 0, 1 -/
def FWSW.T320.C : FWSW.Z.CD := ⟨⟨![3, 2, 0, 1], ![2, 3, 1, 0], by decide, by decide⟩⟩
/-- the surface T(3;2,1), bodies in the order 3, 2, 1, 0 -/
def FWSW.T321.C : FWSW.Z.CD := ⟨⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩⟩

#print axioms FWSW.T021.C
