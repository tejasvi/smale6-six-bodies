import PTMDiff_v1
noncomputable section

set_option autoImplicit false

/-!
# PTM leaf format v2: Bool side conditions (`PTMLeafDefs_v2.lean`)

Leaves of format v2 take the Jacobian program from `diffP`, so that the tube theorem `TubeSoundOKSpec` applies to
them as stated. Its two side conditions are checked per system in the kernel through these Bool forms.
Core Lean only.
-/

namespace PTM

/-- base-variable references below `n` (Bool form of `ProgWF n prog`) -/
def progWFb (n : Nat) (prog : List Node) : Bool :=
  prog.all (fun nd => match nd with
    | .bv i => Nat.blt i n
    | _ => true)

/-- every output index lies inside the program -/
def outsInb (Fo : List Nat) (prog : List Node) : Bool := Fo.all (fun k => Nat.blt k prog.length)

end PTM
