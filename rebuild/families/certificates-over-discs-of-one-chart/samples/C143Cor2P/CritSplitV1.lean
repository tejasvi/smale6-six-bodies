import C143Cor2.CritNRDefV1

/-!
# C143Cor2P.CritSplitV1 (gbipbnd7h4, 2026-12-12): glue lemmas for kind-N trees checked in pieces.

`critChk` on a split node follows from `critChk` of its children on the halved boxes (the midpoints of `critChk`),
and `critNROK a b c G` follows from `critChk` of `G` on the root box `[-2^60, 2^60]^3` (`SCALE = 2^60`).
Used by the split kind-N modules written by zc_crsplit_v1 (sub-modules `D<n>CrS<k>` each prove `critChk` of one
subtree on its literal box by `decide +kernel`; the module `D<n>Cr` keeps the statement `critNROK a b cert critG = true`).
-/

namespace Smale6AllMasses.C143NonReal.Cor2.P.CritSplit

open Smale6AllMasses.C143NonReal.Cor2
open Smale6AllMasses.C143NonReal.FastCheckV2
open Smale6AllMasses.C143NonReal.FastCheckV3
open Smale6AllMasses.C143NonReal.TM2CheckV1

theorem splitT_of {a b E : Nat} {R : List (List CInt)} {g1 g2 : CritTree} {x0 x1 y0 y1 t0 t1 : Int} (tm : Int)
    (htm : (t0 + t1) / 2 = tm)
    (h1 : critChk a b E R g1 x0 x1 y0 y1 t0 tm = true)
    (h2 : critChk a b E R g2 x0 x1 y0 y1 tm t1 = true) :
    critChk a b E R (CritTree.splitT g1 g2) x0 x1 y0 y1 t0 t1 = true := by
  subst htm
  simp only [critChk, fI_eq, h1, h2, Bool.and_self]

theorem splitW_of {a b E : Nat} {R : List (List CInt)} {g1 g2 g3 g4 : CritTree} {x0 x1 y0 y1 t0 t1 : Int}
    (xm ym : Int) (hxm : (x0 + x1) / 2 = xm) (hym : (y0 + y1) / 2 = ym)
    (h1 : critChk a b E R g1 x0 xm y0 ym t0 t1 = true)
    (h2 : critChk a b E R g2 xm x1 y0 ym t0 t1 = true)
    (h3 : critChk a b E R g3 x0 xm ym y1 t0 t1 = true)
    (h4 : critChk a b E R g4 xm x1 ym y1 t0 t1 = true) :
    critChk a b E R (CritTree.splitW g1 g2 g3 g4) x0 x1 y0 y1 t0 t1 = true := by
  subst hxm; subst hym
  simp only [critChk, fI_eq, h1, h2, h3, h4, Bool.and_self]

theorem critNROK_of {a b : Nat} {c : DiscCert2} {G : CritTree} (hab : a < b)
    (h : critChk a b (getI c.R 5).toNat (p6rows c) G (-1152921504606846976) 1152921504606846976
      (-1152921504606846976) 1152921504606846976 (-1152921504606846976) 1152921504606846976 = true) :
    critNROK a b c G = true := by
  have hS : SCALE = 1152921504606846976 := rfl
  simp only [critNROK, hS, h, decide_eq_true hab, Bool.and_self]

end Smale6AllMasses.C143NonReal.Cor2.P.CritSplit
