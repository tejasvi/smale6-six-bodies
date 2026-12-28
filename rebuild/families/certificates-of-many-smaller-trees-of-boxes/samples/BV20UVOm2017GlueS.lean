/- tree BV20UVOm2017, joining file GlueS: 161 theorems for the pieces c0 to c276: what is left open on each box is settled by its certificate and by the boxes that come out of it -/
import NSHTRTreeUVOmr2w3m3_v20
import BV20UVOm2017GlueS0
import BV20UVOm2017GlueS1
import BV20UVOm2017GlueS2
import BV20UVOm2017GlueS3
import BV20UVOm2017GlueS4
import BV20UVOm2017GlueS5
import BV20UVOm2017GlueS6
import BV20UVOm2017GlueS7
import BV20UVOm2017GlueS8
import BV20UVOm2017GlueS9
import BV20UVOm2017GlueS10
import BV20UVOm2017GlueS11
import BV20UVOm2017GlueS12
import BV20UVOm2017GlueS13
import BV20UVOm2017GlueS14
import BV20UVOm2017GlueS15
import BV20UVOm2017GlueS16
import BV20UVOm2017GlueS17
import BV20UVOm2017GlueS18
import BV20UVOm2017GlueS19
import BV20UVOm2017GlueS20
import BV20UVOm2017GlueS21
import BV20UVOm2017GlueS22
import BV20UVOm2017GlueS23
import BV20UVOm2017GlueS24
import BV20UVOm2017GlueS25
import BV20UVOm2017GlueS26
import BV20UVOm2017GlueS27
import BV20UVOm2017GlueS28
import BV20UVOm2017GlueS29
import BV20UVOm2017GlueS30
import BV20UVOm2017GlueS31
import BV20UVOm2017_0
import BV20UVOm2017_1
import BV20UVOm2017_2
import BV20UVOm2017_4

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.BV20UVOm2017

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.HT
open Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3

theorem ok_c276  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c276 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c276 255 tree_c276 _ cert_c276 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c536 
    · exact ok_c537 
    )

theorem ok_c275  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c275 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c275 255 tree_c275 _ cert_c275 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c534 
    · exact ok_c535 
    )

theorem ok_c158  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c158 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c158 255 tree_c158 _ cert_c158 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c300 
    · exact ok_c301 
    )

theorem ok_c157  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c157 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c157 255 tree_c157 _ cert_c157 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c298 
    · exact ok_c299 
    )

theorem ok_c156  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c156 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c156 255 tree_c156 _ cert_c156 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c296 
    · exact ok_c297 
    )

theorem ok_c155  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c155 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c155 255 tree_c155 _ cert_c155 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c294 
    · exact ok_c295 
    )

theorem ok_c154  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c154 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c154 255 tree_c154 _ cert_c154 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c292 
    · exact ok_c293 
    )

theorem ok_c153  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c153 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c153 255 tree_c153 _ cert_c153 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c290 
    · exact ok_c291 
    )

theorem ok_c152  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c152 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c152 255 tree_c152 _ cert_c152 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c288 
    · exact ok_c289 
    )

theorem ok_c151  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c151 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c151 255 tree_c151 _ cert_c151 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c286 
    · exact ok_c287 
    )

theorem ok_c150  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c150 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c150 255 tree_c150 _ cert_c150 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl
    · exact ok_c285 
    )

theorem ok_c149  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c149 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c149 255 tree_c149 _ cert_c149 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c283 
    · exact ok_c284 
    )

theorem ok_c148  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c148 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c148 255 tree_c148 _ cert_c148 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c281 
    · exact ok_c282 
    )

theorem ok_c147  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c147 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c147 255 tree_c147 _ cert_c147 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c279 
    · exact ok_c280 
    )

theorem ok_c146  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c146 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c146 255 tree_c146 _ cert_c146 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl
    · exact ok_c278 
    )

theorem ok_c145  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c145 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c145 255 tree_c145 _ cert_c145 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c276 
    · exact ok_c277 
    )

theorem ok_c144  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c144 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c144 255 tree_c144 _ cert_c144 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c274 
    · exact ok_c275 
    )

theorem ok_c143  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c143 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c143 255 tree_c143 _ cert_c143 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c272 
    · exact ok_c273 
    )

theorem ok_c142  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c142 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c142 255 tree_c142 _ cert_c142 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c270 
    · exact ok_c271 
    )

theorem ok_c141  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c141 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c141 255 tree_c141 _ cert_c141 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c268 
    · exact ok_c269 
    )

theorem ok_c140  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c140 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c140 255 tree_c140 _ cert_c140 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c266 
    · exact ok_c267 
    )

theorem ok_c139  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c139 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c139 255 tree_c139 _ cert_c139 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c264 
    · exact ok_c265 
    )

theorem ok_c138  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c138 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c138 255 tree_c138 _ cert_c138 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c262 
    · exact ok_c263 
    )

theorem ok_c137  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c137 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c137 255 tree_c137 _ cert_c137 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c260 
    · exact ok_c261 
    )

theorem ok_c136  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c136 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c136 255 tree_c136 _ cert_c136 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c258 
    · exact ok_c259 
    )

theorem ok_c135  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c135 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c135 255 tree_c135 _ cert_c135 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl
    · exact ok_c257 
    )

theorem ok_c134  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c134 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c134 255 tree_c134 _ cert_c134 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c255 
    · exact ok_c256 
    )

theorem ok_c133  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c133 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c133 255 tree_c133 _ cert_c133 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c253 
    · exact ok_c254 
    )

theorem ok_c132  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c132 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c132 255 tree_c132 _ cert_c132 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c251 
    · exact ok_c252 
    )

theorem ok_c131  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c131 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c131 255 tree_c131 _ cert_c131 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl
    · exact ok_c250 
    )

theorem ok_c130  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c130 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c130 255 tree_c130 _ cert_c130 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c248 
    · exact ok_c249 
    )

theorem ok_c129  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c129 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c129 255 tree_c129 _ cert_c129 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c246 
    · exact ok_c247 
    )

theorem ok_c128  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c128 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c128 255 tree_c128 _ cert_c128 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c244 
    · exact ok_c245 
    )

theorem ok_c127  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c127 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c127 255 tree_c127 _ cert_c127 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c242 
    · exact ok_c243 
    )

theorem ok_c126  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c126 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c126 255 tree_c126 _ cert_c126 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c240 
    · exact ok_c241 
    )

theorem ok_c125  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c125 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c125 255 tree_c125 _ cert_c125 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c238 
    · exact ok_c239 
    )

theorem ok_c124  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c124 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c124 255 tree_c124 _ cert_c124 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c236 
    · exact ok_c237 
    )

theorem ok_c123  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c123 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c123 255 tree_c123 _ cert_c123 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c234 
    · exact ok_c235 
    )

theorem ok_c122  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c122 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c122 255 tree_c122 _ cert_c122 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c232 
    · exact ok_c233 
    )

theorem ok_c121  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c121 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c121 255 tree_c121 _ cert_c121 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c230 
    · exact ok_c231 
    )

theorem ok_c120  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c120 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c120 255 tree_c120 _ cert_c120 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c228 
    · exact ok_c229 
    )

theorem ok_c119  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c119 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c119 255 tree_c119 _ cert_c119 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c226 
    · exact ok_c227 
    )

theorem ok_c118  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c118 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c118 255 tree_c118 _ cert_c118 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c224 
    · exact ok_c225 
    )

theorem ok_c117  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c117 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c117 255 tree_c117 _ cert_c117 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c222 
    · exact ok_c223 
    )

theorem ok_c116  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c116 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c116 255 tree_c116 _ cert_c116 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c220 
    · exact ok_c221 
    )

theorem ok_c115  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c115 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c115 255 tree_c115 _ cert_c115 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c218 
    · exact ok_c219 
    )

theorem ok_c114  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c114 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c114 255 tree_c114 _ cert_c114 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c216 
    · exact ok_c217 
    )

theorem ok_c113  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c113 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c113 255 tree_c113 _ cert_c113 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c214 
    · exact ok_c215 
    )

theorem ok_c112  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c112 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c112 255 tree_c112 _ cert_c112 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c212 
    · exact ok_c213 
    )

theorem ok_c111  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c111 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c111 255 tree_c111 _ cert_c111 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c210 
    · exact ok_c211 
    )

theorem ok_c110  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c110 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c110 255 tree_c110 _ cert_c110 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c208 
    · exact ok_c209 
    )

theorem ok_c109  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c109 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c109 255 tree_c109 _ cert_c109 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c206 
    · exact ok_c207 
    )

theorem ok_c108  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c108 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c108 255 tree_c108 _ cert_c108 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c204 
    · exact ok_c205 
    )

theorem ok_c107  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c107 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c107 255 tree_c107 _ cert_c107 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c202 
    · exact ok_c203 
    )

theorem ok_c106  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c106 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c106 255 tree_c106 _ cert_c106 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c200 
    · exact ok_c201 
    )

theorem ok_c105  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c105 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c105 255 tree_c105 _ cert_c105 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c198 
    · exact ok_c199 
    )

theorem ok_c104  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c104 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c104 255 tree_c104 _ cert_c104 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c196 
    · exact ok_c197 
    )

theorem ok_c103  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c103 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c103 255 tree_c103 _ cert_c103 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c194 
    · exact ok_c195 
    )

theorem ok_c102  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c102 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c102 255 tree_c102 _ cert_c102 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c192 
    · exact ok_c193 
    )

theorem ok_c101  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c101 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c101 255 tree_c101 _ cert_c101 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c190 
    · exact ok_c191 
    )

theorem ok_c100  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c100 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c100 255 tree_c100 _ cert_c100 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c188 
    · exact ok_c189 
    )

theorem ok_c99  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c99 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c99 255 tree_c99 _ cert_c99 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c186 
    · exact ok_c187 
    )

theorem ok_c98  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c98 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c98 255 tree_c98 _ cert_c98 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c184 
    · exact ok_c185 
    )

theorem ok_c97  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c97 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c97 255 tree_c97 _ cert_c97 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c182 
    · exact ok_c183 
    )

theorem ok_c96  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c96 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c96 255 tree_c96 _ cert_c96 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c180 
    · exact ok_c181 
    )

theorem ok_c95  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c95 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c95 255 tree_c95 _ cert_c95 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c178 
    · exact ok_c179 
    )

theorem ok_c94  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c94 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c94 255 tree_c94 _ cert_c94 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c176 
    · exact ok_c177 
    )

theorem ok_c93  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c93 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c93 255 tree_c93 _ cert_c93 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c174 
    · exact ok_c175 
    )

theorem ok_c92  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c92 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c92 255 tree_c92 _ cert_c92 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c172 
    · exact ok_c173 
    )

theorem ok_c91  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c91 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c91 255 tree_c91 _ cert_c91 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c170 
    · exact ok_c171 
    )

theorem ok_c90  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c90 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c90 255 tree_c90 _ cert_c90 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c168 
    · exact ok_c169 
    )

theorem ok_c89  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c89 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c89 255 tree_c89 _ cert_c89 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl
    · exact ok_c167 
    )

theorem ok_c88  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c88 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c88 255 tree_c88 _ cert_c88 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c165 
    · exact ok_c166 
    )

theorem ok_c87  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c87 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c87 255 tree_c87 _ cert_c87 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c163 
    · exact ok_c164 
    )

theorem ok_c86  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c86 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c86 255 tree_c86 _ cert_c86 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c161 
    · exact ok_c162 
    )

theorem ok_c85  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c85 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c85 255 tree_c85 _ cert_c85 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c159 
    · exact ok_c160 
    )

theorem ok_c84  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c84 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c84 255 tree_c84 _ cert_c84 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c157 
    · exact ok_c158 
    )

theorem ok_c83  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c83 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c83 255 tree_c83 _ cert_c83 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c155 
    · exact ok_c156 
    )

theorem ok_c82  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c82 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c82 255 tree_c82 _ cert_c82 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c153 
    · exact ok_c154 
    )

theorem ok_c81  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c81 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c81 255 tree_c81 _ cert_c81 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c151 
    · exact ok_c152 
    )

theorem ok_c80  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c80 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c80 255 tree_c80 _ cert_c80 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c149 
    · exact ok_c150 
    )

theorem ok_c79  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c79 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c79 255 tree_c79 _ cert_c79 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c147 
    · exact ok_c148 
    )

theorem ok_c78  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c78 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c78 255 tree_c78 _ cert_c78 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl
    · exact ok_c146 
    )

theorem ok_c77  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c77 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c77 255 tree_c77 _ cert_c77 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c144 
    · exact ok_c145 
    )

theorem ok_c76  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c76 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c76 255 tree_c76 _ cert_c76 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c142 
    · exact ok_c143 
    )

theorem ok_c75  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c75 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c75 255 tree_c75 _ cert_c75 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c140 
    · exact ok_c141 
    )

theorem ok_c74  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c74 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c74 255 tree_c74 _ cert_c74 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c138 
    · exact ok_c139 
    )

theorem ok_c73  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c73 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c73 255 tree_c73 _ cert_c73 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c136 
    · exact ok_c137 
    )

theorem ok_c72  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c72 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c72 255 tree_c72 _ cert_c72 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c134 
    · exact ok_c135 
    )

theorem ok_c71  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c71 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c71 255 tree_c71 _ cert_c71 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c132 
    · exact ok_c133 
    )

theorem ok_c70  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c70 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c70 255 tree_c70 _ cert_c70 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl
    · exact ok_c131 
    )

theorem ok_c69  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c69 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c69 255 tree_c69 _ cert_c69 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c129 
    · exact ok_c130 
    )

theorem ok_c68  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c68 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c68 255 tree_c68 _ cert_c68 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c127 
    · exact ok_c128 
    )

theorem ok_c67  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c67 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c67 255 tree_c67 _ cert_c67 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c125 
    · exact ok_c126 
    )

theorem ok_c66  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c66 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c66 255 tree_c66 _ cert_c66 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c123 
    · exact ok_c124 
    )

theorem ok_c65  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c65 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c65 255 tree_c65 _ cert_c65 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c121 
    · exact ok_c122 
    )

theorem ok_c64  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c64 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c64 255 tree_c64 _ cert_c64 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl
    · exact ok_c120 
    )

theorem ok_c63  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c63 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c63 255 tree_c63 _ cert_c63 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c118 
    · exact ok_c119 
    )

theorem ok_c62  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c62 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c62 255 tree_c62 _ cert_c62 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c116 
    · exact ok_c117 
    )

theorem ok_c61  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c61 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c61 255 tree_c61 _ cert_c61 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c114 
    · exact ok_c115 
    )

theorem ok_c60  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c60 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c60 255 tree_c60 _ cert_c60 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c112 
    · exact ok_c113 
    )

theorem ok_c59  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c59 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c59 255 tree_c59 _ cert_c59 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c110 
    · exact ok_c111 
    )

theorem ok_c58  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c58 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c58 255 tree_c58 _ cert_c58 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c108 
    · exact ok_c109 
    )

theorem ok_c57  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c57 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c57 255 tree_c57 _ cert_c57 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl
    · exact ok_c107 
    )

theorem ok_c56  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c56 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c56 255 tree_c56 _ cert_c56 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c105 
    · exact ok_c106 
    )

theorem ok_c55  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c55 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c55 255 tree_c55 _ cert_c55 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c103 
    · exact ok_c104 
    )

theorem ok_c54  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c54 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c54 255 tree_c54 _ cert_c54 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c101 
    · exact ok_c102 
    )

theorem ok_c53  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c53 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c53 255 tree_c53 _ cert_c53 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c99 
    · exact ok_c100 
    )

theorem ok_c52  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c52 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c52 255 tree_c52 _ cert_c52 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c97 
    · exact ok_c98 
    )

theorem ok_c51  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c51 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c51 255 tree_c51 _ cert_c51 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c95 
    · exact ok_c96 
    )

theorem ok_c50  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c50 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c50 255 tree_c50 _ cert_c50 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl
    · exact ok_c94 
    )

theorem ok_c49  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c49 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c49 255 tree_c49 _ cert_c49 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c92 
    · exact ok_c93 
    )

theorem ok_c48  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c48 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c48 255 tree_c48 _ cert_c48 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c90 
    · exact ok_c91 
    )

theorem ok_c47  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c47 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c47 255 tree_c47 _ cert_c47 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl
    · exact ok_c89 
    )

theorem ok_c46  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c46 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c46 255 tree_c46 _ cert_c46 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c87 
    · exact ok_c88 
    )

theorem ok_c45  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c45 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c45 255 tree_c45 _ cert_c45 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c85 
    · exact ok_c86 
    )

theorem ok_c44  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c44 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c44 255 tree_c44 _ cert_c44 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c83 
    · exact ok_c84 
    )

theorem ok_c43  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c43 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c43 255 tree_c43 _ cert_c43 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c81 
    · exact ok_c82 
    )

theorem ok_c42  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c42 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c42 255 tree_c42 _ cert_c42 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c79 
    · exact ok_c80 
    )

theorem ok_c41  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c41 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c41 255 tree_c41 _ cert_c41 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c77 
    · exact ok_c78 
    )

theorem ok_c40  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c40 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c40 255 tree_c40 _ cert_c40 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c75 
    · exact ok_c76 
    )

theorem ok_c39  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c39 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c39 255 tree_c39 _ cert_c39 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c73 
    · exact ok_c74 
    )

theorem ok_c38  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c38 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c38 255 tree_c38 _ cert_c38 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c71 
    · exact ok_c72 
    )

theorem ok_c37  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c37 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c37 255 tree_c37 _ cert_c37 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c69 
    · exact ok_c70 
    )

theorem ok_c36  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c36 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c36 255 tree_c36 _ cert_c36 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c67 
    · exact ok_c68 
    )

theorem ok_c35  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c35 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c35 255 tree_c35 _ cert_c35 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c65 
    · exact ok_c66 
    )

theorem ok_c34  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c34 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c34 255 tree_c34 _ cert_c34 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c63 
    · exact ok_c64 
    )

theorem ok_c33  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c33 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c33 255 tree_c33 _ cert_c33 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl
    · exact ok_c62 
    )

theorem ok_c32  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c32 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c32 255 tree_c32 _ cert_c32 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c60 
    · exact ok_c61 
    )

theorem ok_c31  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c31 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c31 255 tree_c31 _ cert_c31 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c58 
    · exact ok_c59 
    )

theorem ok_c30  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c30 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c30 255 tree_c30 _ cert_c30 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c56 
    · exact ok_c57 
    )

theorem ok_c29  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c29 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c29 255 tree_c29 _ cert_c29 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl
    · exact ok_c55 
    )

theorem ok_c28  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c28 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c28 255 tree_c28 _ cert_c28 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c53 
    · exact ok_c54 
    )

theorem ok_c27  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c27 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c27 255 tree_c27 _ cert_c27 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c51 
    · exact ok_c52 
    )

theorem ok_c26  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c26 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c26 255 tree_c26 _ cert_c26 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c49 
    · exact ok_c50 
    )

theorem ok_c25  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c25 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c25 255 tree_c25 _ cert_c25 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl
    · exact ok_c48 
    )

theorem ok_c24  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c24 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c24 255 tree_c24 _ cert_c24 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c46 
    · exact ok_c47 
    )

theorem ok_c23  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c23 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c23 255 tree_c23 _ cert_c23 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl
    · exact ok_c45 
    )

theorem ok_c22  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c22 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c22 255 tree_c22 _ cert_c22 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c43 
    · exact ok_c44 
    )

theorem ok_c21  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c21 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c21 255 tree_c21 _ cert_c21 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c41 
    · exact ok_c42 
    )

theorem ok_c20  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c20 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c20 255 tree_c20 _ cert_c20 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c39 
    · exact ok_c40 
    )

theorem ok_c19  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c19 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c19 255 tree_c19 _ cert_c19 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c37 
    · exact ok_c38 
    )

theorem ok_c18  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c18 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c18 255 tree_c18 _ cert_c18 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c35 
    · exact ok_c36 
    )

theorem ok_c17  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c17 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c17 255 tree_c17 _ cert_c17 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c33 
    · exact ok_c34 
    )

theorem ok_c16  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c16 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c16 255 tree_c16 _ cert_c16 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c31 
    · exact ok_c32 
    )

theorem ok_c15  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c15 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c15 255 tree_c15 _ cert_c15 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c29 
    · exact ok_c30 
    )

theorem ok_c14  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c14 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c14 255 tree_c14 _ cert_c14 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c27 
    · exact ok_c28 
    )

theorem ok_c13  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c13 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c13 255 tree_c13 _ cert_c13 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c25 
    · exact ok_c26 
    )

theorem ok_c12  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c12 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c12 255 tree_c12 _ cert_c12 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c23 
    · exact ok_c24 
    )

theorem ok_c11  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c11 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c11 255 tree_c11 _ cert_c11 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c21 
    · exact ok_c22 
    )

theorem ok_c10  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c10 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c10 255 tree_c10 _ cert_c10 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c19 
    · exact ok_c20 
    )

theorem ok_c9  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c9 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c9 255 tree_c9 _ cert_c9 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c17 
    · exact ok_c18 
    )

theorem ok_c8  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c8 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c8 255 tree_c8 _ cert_c8 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c15 
    · exact ok_c16 
    )

theorem ok_c7  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c7 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c7 255 tree_c7 _ cert_c7 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c13 
    · exact ok_c14 
    )

theorem ok_c6  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c6 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c6 255 tree_c6 _ cert_c6 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl
    · exact ok_c12 
    )

theorem ok_c5  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c5 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c5 255 tree_c5 _ cert_c5 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c10 
    · exact ok_c11 
    )

theorem ok_c4  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c4 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c4 255 tree_c4 _ cert_c4 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c8 
    · exact ok_c9 
    )

theorem ok_c3  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c3 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c3 255 tree_c3 _ cert_c3 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c6 
    · exact ok_c7 
    )

theorem ok_c2  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c2 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c2 255 tree_c2 _ cert_c2 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c4 
    · exact ok_c5 
    )

theorem ok_c1  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c1 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c1 255 tree_c1 _ cert_c1 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl
    · exact ok_c3 
    )

theorem ok_c0  : forall e, Nat.testBit 255 e = true -> KillOKPl Fib Reg box_c0 :=
  Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.treeCheckAll_sound  0 box_c0 255 tree_c0 _ cert_c0 (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_c1 
    · exact ok_c2 
    )

theorem root_BV20UVOm2017  : forall e, e < 8 -> KillOKPl Fib Reg box_c0 :=
  fun e he => ok_c0  e (Smale6AllMasses.CaseIpB2.NSO2.HT.Q.TUVOm.R2W3M3.testBit_255 e he)

end Smale6AllMasses.CaseIpB2.NSO2.Cert.BV20UVOm2017

#print axioms Smale6AllMasses.CaseIpB2.NSO2.Cert.BV20UVOm2017.root_BV20UVOm2017
