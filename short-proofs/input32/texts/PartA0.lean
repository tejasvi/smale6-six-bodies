import Mathlib

set_option autoImplicit false

/-! # PartA0 (INPUT 32, part A): one-variable polynomial inequalities on an interval

Written by a program: each inequality is the Bernstein form of the difference on the interval, all coefficients `≥ 0`. -/

namespace P32A

/-- lower line for `(1-k)/r`: `(27/10 - 21/10 r) (1+r)^3 (1+(1-r)^3) ≤ 2 (3+r^2)` on `[0, 11/25]` -/
theorem poly_u {x : ℝ} (h1 : 0 ≤ x) (h2 : x ≤ 11/25) :
    (27/10 - 21/10*x)*((1+x)^3*(1+(1-x)^3)) ≤ 2*(3+x^2) := by
  have key : ∀ u w : ℝ, 0 ≤ u → 0 ≤ w → 0 ≤ (3662109375/19487171)*w^7 + (30322265625/38974342)*u^1*w^6 + (47740234375/38974342)*u^2*w^5 + (37407265625/38974342)*u^3*w^4 + (9789593750/19487171)*u^4*w^3 + (5969599250/19487171)*u^5*w^2 + (3485974180/19487171)*u^6*w^1 + (4662532792/97435855)*u^7 := by
    intro u w hu hw; positivity
  have h := key (x - 0) (11/25 - x) (by linarith) (by linarith)
  ring_nf at h ⊢
  linarith

/-- `M(r) ≤ 2.11 r^2` on `[0, 11/25]` -/
theorem poly_M {x : ℝ} (h1 : 0 ≤ x) (h2 : x ≤ 11/25) :
    1+(1+x)^3 ≤ 211/100*((1-x^3)*(1+x)^2) := by
  have key : ∀ u w : ℝ, 0 ≤ u → 0 ≤ w → 0 ≤ (390625/58564)*w^5 + (3859375/58564)*u^1*w^4 + (10919375/58564)*u^2*w^3 + (6283675/29282)*u^3*w^2 + (1324817/14641)*u^4*w^1 + (368581/366025)*u^5 := by
    intro u w hu hw; positivity
  have h := key (x - 0) (11/25 - x) (by linarith) (by linarith)
  ring_nf at h ⊢
  linarith

/-- the first cut, divided by `w^6`, `w = sqrt r` -/
theorem poly_cut1 {x : ℝ} (h1 : 0 ≤ x) (h2 : x ≤ 83/125) :
    (211/100)^2*x^2*(311/100*x^4 + 2*(1 - x^2*(27/10 - 21/10*x^2))) + 1/10 ≤ (27/10 - 21/10*x^2 - x)^2*(27/10 - 21/10*x^2) := by
  have key : ∀ u w : ℝ, 0 ≤ u → 0 ≤ w → 0 ≤ (597625732421875/2615522986952)*w^6 + (1645155029296875/1307761493476)*u^1*w^5 + (6785734937890625/2615522986952)*u^2*w^4 + (1598745208046875/653880746738)*u^3*w^3 + (5502634397989035/5231045973904)*u^4*w^2 + (560093416080275/2615522986952)*u^5*w^1 + (170284159364655481/326940373369000000)*u^6 := by
    intro u w hu hw; positivity
  have h := key (x - 0) (83/125 - x) (by linarith) (by linarith)
  ring_nf at h ⊢
  linarith

/-- first lower bound of `e^3` -/
theorem poly_t0 {x : ℝ} (h1 : 11/25 ≤ x) (h2 : x ≤ 1) :
    (1-x)^3*(1+(1+x)^3) ≤ 47/200*(1+x)^3 := by
  have key : ∀ u w : ℝ, 0 ≤ u → 0 ≤ w → 0 ≤ (6499/117649)*w^6 + (141424725/1882384)*u^1*w^5 + (1388641875/3764768)*u^2*w^4 + (5360080625/7529536)*u^3*w^3 + (5064984375/7529536)*u^4*w^2 + (2368359375/7529536)*u^5*w^1 + (458984375/7529536)*u^6 := by
    intro u w hu hw; positivity
  have h := key (x - 11/25) (1 - x) (by linarith) (by linarith)
  ring_nf at h ⊢
  linarith

/-- `M(r) ≤ .9801` for `r ≤ .614` -/
theorem poly_M614 {x : ℝ} (h1 : 0 ≤ x) (h2 : x ≤ 307/500) :
    x^2*(1+(1+x)^3) ≤ 9801/10000*((1-x^3)*(1+x)^2) := by
  have key : ∀ u w : ℝ, 0 ≤ u → 0 ≤ w → 0 ≤ (30628125000000/2727042318307)*w^5 + (190751962500000/2727042318307)*u^1*w^4 + (444711030612500/2727042318307)*u^2*w^3 + (467112072691425/2727042318307)*u^3*w^2 + (1879278627354699/27270423183070)*u^4*w^1 + (31666620652093/27270423183070000)*u^5 := by
    intro u w hu hw; positivity
  have h := key (x - 0) (307/500 - x) (by linarith) (by linarith)
  ring_nf at h ⊢
  linarith

/-- `M(r) ≤ .9974` for `r ≤ .6175` -/
theorem poly_M6175 {x : ℝ} (h1 : 0 ≤ x) (h2 : x ≤ 247/400) :
    x^2*(1+(1+x)^3) ≤ 4987/5000*((1-x^3)*(1+x)^2) := by
  have key : ∀ u w : ℝ, 0 ≤ u → 0 ≤ w → 0 ≤ (10213376000000/919358226007)*w^5 + (63680399360000/919358226007)*u^1*w^4 + (148673109542400/919358226007)*u^2*w^3 + (156432658543968/919358226007)*u^3*w^2 + (1576606292568612/22983955650175)*u^4*w^1 + (6766102750491/4596791130035000)*u^5 := by
    intro u w hu hw; positivity
  have h := key (x - 0) (247/400 - x) (by linarith) (by linarith)
  ring_nf at h ⊢
  linarith

/-- the second inequality of T1 against `s ≥ .7` -/
theorem poly_s7 {x : ℝ} (h1 : 7/10 ≤ x) (h2 : x ≤ 1) :
    1003/1000*(1+x)^2*(1-624/625*x^3) + 1/1000 ≤ x^2*((1+x)^3*(624/625) - 1) := by
  have key : ∀ u w : ℝ, 0 ≤ u → 0 ≤ w → 0 ≤ (5643427/2109375)*w^5 + (616088839/421875)*u^1*w^4 + (193685441/28125)*u^2*w^3 + (41286913/3375)*u^3*w^2 + (32651732/3375)*u^4*w^1 + (646276/225)*u^5 := by
    intro u w hu hw; positivity
  have h := key (x - 7/10) (1 - x) (by linarith) (by linarith)
  ring_nf at h ⊢
  linarith

end P32A
