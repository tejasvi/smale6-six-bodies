import HA1.GK.KrawAA

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! RefA1C.Z10CChRowsV1 (refA1cen1, py/z10_chart_rows_emit_v1.py from py/z10_charts_v1.py): CChartV1 rows in the parameter s (census family C, W^3 group): v = (p0, k1, d2, d3, q01, q02, q03, q12, q13, R23), p0 = d0 s^3, k1 = (75 d0 + 300 d1) s, q01 = R01 / s^4, q0x, q1x = R / s^2; multipliers of the rowsA rows (s, 90000, 1, 1, 90000, 90000, 1, 1 / s, s, s) -/

namespace RefA1C.Z10CChRowsV1

open HA1.GK L8B.F1.Iv

def CF0 : CE := (.add (.add (.var 2) (.mul (.cst (30639015972313161803753324544) (0)) (.var 3))) (.mul (.cst (30948500982134506872478105600) (0)) (.var 4)))

def CF1 : CE := (.sub (.mul (.mul (.mul (.mul (.var 5) (.add (.add (.mul (.cst (362677745884388752411852800) (0)) (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.mul (.var 0) (.var 0)) (.var 0)))) (.mul (.mul (.var 1) (.var 2)) (.mul (.var 0) (.var 0)))) (.mul (.cst (-90669436471097188102963200) (0)) (.mul (.var 1) (.var 1))))) (.var 5)) (.add (.add (.mul (.cst (362677745884388752411852800) (0)) (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.mul (.var 0) (.var 0)) (.var 0)))) (.mul (.mul (.var 1) (.var 2)) (.mul (.var 0) (.var 0)))) (.mul (.cst (-90669436471097188102963200) (0)) (.mul (.var 1) (.var 1))))) (.var 5)) (.cst (108803323765316625723555840000) (0)))

def CF2 : CE := (.sub (.mul (.mul (.mul (.mul (.var 6) (.add (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 1) (.var 3)))) (.var 6)) (.add (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 1) (.var 3)))) (.var 6)) (.cst (1208925819614629174706176) (0)))

def CF3 : CE := (.sub (.mul (.mul (.mul (.mul (.var 7) (.add (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 1) (.var 4)))) (.var 7)) (.add (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 1) (.var 4)))) (.var 7)) (.cst (1208925819614629174706176) (0)))

def CF4 : CE := (.sub (.mul (.mul (.mul (.mul (.var 8) (.add (.add (.mul (.cst (362677745884388752411852800) (0)) (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.mul (.mul (.var 2) (.mul (.var 0) (.var 0))) (.var 3))) (.mul (.cst (-90669436471097188102963200) (0)) (.mul (.var 1) (.var 3))))) (.var 8)) (.add (.add (.mul (.cst (362677745884388752411852800) (0)) (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.mul (.mul (.var 2) (.mul (.var 0) (.var 0))) (.var 3))) (.mul (.cst (-90669436471097188102963200) (0)) (.mul (.var 1) (.var 3))))) (.var 8)) (.cst (108803323765316625723555840000) (0)))

def CF5 : CE := (.sub (.mul (.mul (.mul (.mul (.var 9) (.add (.add (.mul (.cst (362677745884388752411852800) (0)) (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.mul (.mul (.var 2) (.mul (.var 0) (.var 0))) (.var 4))) (.mul (.cst (-90669436471097188102963200) (0)) (.mul (.var 1) (.var 4))))) (.var 9)) (.add (.add (.mul (.cst (362677745884388752411852800) (0)) (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.mul (.mul (.var 2) (.mul (.var 0) (.var 0))) (.var 4))) (.mul (.cst (-90669436471097188102963200) (0)) (.mul (.var 1) (.var 4))))) (.var 9)) (.cst (108803323765316625723555840000) (0)))

def CF6 : CE := (.sub (.mul (.mul (.mul (.mul (.var 10) (.var 10)) (.var 10)) (.add (.cst (1208925819614629174706176) (0)) (.mul (.var 3) (.var 4)))) (.add (.cst (1208925819614629174706176) (0)) (.mul (.var 3) (.var 4)))) (.cst (1208925819614629174706176) (0)))

def CF7 : CE := (.add (.add (.add (.mul (.mul (.cst (181338872942194376205926400) (0)) (.var 1)) (.var 5)) (.mul (.cst (-1208925819614629174706176) (0)) (.mul (.mul (.var 2) (.mul (.var 0) (.var 0))) (.var 5)))) (.mul (.mul (.cst (30639015972313161803753324544) (0)) (.var 3)) (.sub (.var 8) (.var 6)))) (.mul (.mul (.cst (30948500982134506872478105600) (0)) (.var 4)) (.sub (.var 9) (.var 7))))

def CF8 : CE := (.sub (.add (.add (.mul (.mul (.cst (90669436471097188102963200) (0)) (.var 1)) (.var 6)) (.mul (.sub (.mul (.var 2) (.mul (.var 0) (.var 0))) (.mul (.cst (90669436471097188102963200) (0)) (.var 1))) (.var 8))) (.mul (.mul (.cst (30948500982134506872478105600) (0)) (.var 4)) (.var 10))) (.mul (.mul (.var 0) (.var 0)) (.add (.add (.mul (.sub (.mul (.var 2) (.mul (.var 0) (.var 0))) (.mul (.cst (90669436471097188102963200) (0)) (.var 1))) (.var 5)) (.mul (.mul (.cst (30639015972313161803753324544) (0)) (.var 3)) (.var 6))) (.mul (.mul (.cst (30948500982134506872478105600) (0)) (.var 4)) (.var 7)))))

def CF9 : CE := (.sub (.add (.add (.mul (.mul (.cst (90669436471097188102963200) (0)) (.var 1)) (.var 7)) (.mul (.sub (.mul (.var 2) (.mul (.var 0) (.var 0))) (.mul (.cst (90669436471097188102963200) (0)) (.var 1))) (.var 9))) (.mul (.mul (.cst (30639015972313161803753324544) (0)) (.var 3)) (.var 10))) (.mul (.mul (.var 0) (.var 0)) (.add (.add (.mul (.sub (.mul (.var 2) (.mul (.var 0) (.var 0))) (.mul (.cst (90669436471097188102963200) (0)) (.var 1))) (.var 5)) (.mul (.mul (.cst (30639015972313161803753324544) (0)) (.var 3)) (.var 6))) (.mul (.mul (.cst (30948500982134506872478105600) (0)) (.var 4)) (.var 7)))))

def rowsC : List CE := [CF0, CF1, CF2, CF3, CF4, CF5, CF6, CF7, CF8, CF9]

def rowsCF : Fin 10 -> CE := fun i => rowsC.getD i.val (.cst 0 0)

def mkC (pc h : Int) (cR cI : List Int) (V : List (List Int)) (rR rI : List Int) (Y : List (List Int)) : KDataA where
  k := 1
  n := 10
  F := fun i => rowsC.getD i (.cst 0 0)
  pc := fun t => [pc].getD t 0
  h := fun t => [h].getD t 0
  cR := fun j => cR.getD j 0
  cI := fun j => cI.getD j 0
  V := fun a t => (V.getD a []).getD t 0
  rR := fun j => rR.getD j 0
  rI := fun j => rI.getD j 0
  Y := fun a c => (Y.getD a []).getD c 0

end RefA1C.Z10CChRowsV1
