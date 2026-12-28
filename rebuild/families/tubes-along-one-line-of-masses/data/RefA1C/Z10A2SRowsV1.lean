import HA1.GK.KrawAA

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! RefA1C.Z10A2SRowsV1 (refA1cen1, py/z10_chart_rows_emit_v1.py from py/z10_charts_v1.py): A2SChartV1 rows in the parameter s (the slow A2 group): v = (d0, d1, v2, v3, R01..R23), d2 = s v2, d3 = s v3; all multipliers 1 (masses 25344 W d2 = 25344 v2, 25600 W d3 = 25600 v3) -/

namespace RefA1C.Z10A2SRowsV1

open HA1.GK L8B.F1.Iv

def AF0 : CE := (.add (.add (.add (.mul (.cst (90669436471097188102963200) (0)) (.var 1)) (.mul (.cst (362677745884388752411852800) (0)) (.var 2))) (.mul (.cst (30639015972313161803753324544) (0)) (.var 3))) (.mul (.cst (30948500982134506872478105600) (0)) (.var 4)))

def AF1 : CE := (.sub (.mul (.mul (.mul (.mul (.var 5) (.add (.cst (1208925819614629174706176) (0)) (.mul (.var 1) (.var 2)))) (.var 5)) (.add (.cst (1208925819614629174706176) (0)) (.mul (.var 1) (.var 2)))) (.var 5)) (.cst (1208925819614629174706176) (0)))

def AF2 : CE := (.sub (.mul (.mul (.mul (.mul (.var 6) (.add (.cst (1208925819614629174706176) (0)) (.mul (.mul (.var 0) (.var 1)) (.var 3)))) (.var 6)) (.add (.cst (1208925819614629174706176) (0)) (.mul (.mul (.var 0) (.var 1)) (.var 3)))) (.var 6)) (.cst (1208925819614629174706176) (0)))

def AF3 : CE := (.sub (.mul (.mul (.mul (.mul (.var 7) (.add (.cst (1208925819614629174706176) (0)) (.mul (.mul (.var 0) (.var 1)) (.var 4)))) (.var 7)) (.add (.cst (1208925819614629174706176) (0)) (.mul (.mul (.var 0) (.var 1)) (.var 4)))) (.var 7)) (.cst (1208925819614629174706176) (0)))

def AF4 : CE := (.sub (.mul (.mul (.mul (.mul (.var 8) (.add (.cst (1208925819614629174706176) (0)) (.mul (.mul (.var 0) (.var 2)) (.var 3)))) (.var 8)) (.add (.cst (1208925819614629174706176) (0)) (.mul (.mul (.var 0) (.var 2)) (.var 3)))) (.var 8)) (.cst (1208925819614629174706176) (0)))

def AF5 : CE := (.sub (.mul (.mul (.mul (.mul (.var 9) (.add (.cst (1208925819614629174706176) (0)) (.mul (.mul (.var 0) (.var 2)) (.var 4)))) (.var 9)) (.add (.cst (1208925819614629174706176) (0)) (.mul (.mul (.var 0) (.var 2)) (.var 4)))) (.var 9)) (.cst (1208925819614629174706176) (0)))

def AF6 : CE := (.sub (.mul (.mul (.mul (.mul (.var 10) (.add (.cst (1208925819614629174706176) (0)) (.mul (.mul (.mul (.var 0) (.var 0)) (.var 3)) (.var 4)))) (.var 10)) (.add (.cst (1208925819614629174706176) (0)) (.mul (.mul (.mul (.var 0) (.var 0)) (.var 3)) (.var 4)))) (.var 10)) (.cst (1208925819614629174706176) (0)))

def AF7 : CE := (.sub (.add (.add (.mul (.mul (.cst (90669436471097188102963200) (0)) (.var 1)) (.var 5)) (.mul (.mul (.cst (30639015972313161803753324544) (0)) (.var 3)) (.var 8))) (.mul (.mul (.cst (30948500982134506872478105600) (0)) (.var 4)) (.var 9))) (.add (.add (.mul (.mul (.cst (362677745884388752411852800) (0)) (.var 2)) (.var 5)) (.mul (.mul (.cst (30639015972313161803753324544) (0)) (.var 3)) (.var 6))) (.mul (.mul (.cst (30948500982134506872478105600) (0)) (.var 4)) (.var 7))))

def AF8 : CE := (.sub (.add (.add (.mul (.mul (.cst (90669436471097188102963200) (0)) (.var 1)) (.var 6)) (.mul (.mul (.cst (362677745884388752411852800) (0)) (.var 2)) (.var 8))) (.mul (.mul (.cst (30948500982134506872478105600) (0)) (.var 4)) (.var 10))) (.add (.add (.mul (.mul (.cst (362677745884388752411852800) (0)) (.var 2)) (.var 5)) (.mul (.mul (.cst (30639015972313161803753324544) (0)) (.var 3)) (.var 6))) (.mul (.mul (.cst (30948500982134506872478105600) (0)) (.var 4)) (.var 7))))

def AF9 : CE := (.sub (.add (.add (.mul (.mul (.cst (90669436471097188102963200) (0)) (.var 1)) (.var 7)) (.mul (.mul (.cst (362677745884388752411852800) (0)) (.var 2)) (.var 9))) (.mul (.mul (.cst (30639015972313161803753324544) (0)) (.var 3)) (.var 10))) (.add (.add (.mul (.mul (.cst (362677745884388752411852800) (0)) (.var 2)) (.var 5)) (.mul (.mul (.cst (30639015972313161803753324544) (0)) (.var 3)) (.var 6))) (.mul (.mul (.cst (30948500982134506872478105600) (0)) (.var 4)) (.var 7))))

def rowsA : List CE := [AF0, AF1, AF2, AF3, AF4, AF5, AF6, AF7, AF8, AF9]

def rowsAF : Fin 10 -> CE := fun i => rowsA.getD i.val (.cst 0 0)

def mkA (pc h : Int) (cR cI : List Int) (V : List (List Int)) (rR rI : List Int) (Y : List (List Int)) : KDataA where
  k := 1
  n := 10
  F := fun i => rowsA.getD i (.cst 0 0)
  pc := fun t => [pc].getD t 0
  h := fun t => [h].getD t 0
  cR := fun j => cR.getD j 0
  cI := fun j => cI.getD j 0
  V := fun a t => (V.getD a []).getD t 0
  rR := fun j => rR.getD j 0
  rI := fun j => rI.getD j 0
  Y := fun a c => (Y.getD a []).getD c 0

end RefA1C.Z10A2SRowsV1
