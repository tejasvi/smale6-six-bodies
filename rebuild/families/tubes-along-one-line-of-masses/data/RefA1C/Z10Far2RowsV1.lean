import HA1.GK.KrawAA

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! RefA1C.Z10Far2RowsV1 (refA1cen1, py/z10_chart_rows_emit_v1.py from py/z10_charts_v1.py): FarChartV2 rows in the parameter s (far family B), four variants (h, dinf): F3m = (3, -i), F3p = (3, +i), F2m = (2, -i), F2p = (2, +i); slots y0 = (d0 - dinf) / s, tau = (1 + d0 d1) / s^3, d_o, sg = (1 + d0 d_h) / s (slot h), rho = R01 s^2, R0h s, R1h s -/

namespace RefA1C.Z10Far2RowsV1

open HA1.GK L8B.F1.Iv

def F3mF0 : CE := (.add (.add (.add (.mul (.mul (.mul (.cst (90669436471097188102963200) (0)) (.var 0)) (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.mul (.mul (.cst (362677745884388752411852800) (0)) (.var 0)) (.sub (.mul (.var 2) (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.cst (1208925819614629174706176) (0))))) (.mul (.mul (.cst (30639015972313161803753324544) (0)) (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.var 3))) (.mul (.cst (30948500982134506872478105600) (0)) (.sub (.mul (.var 4) (.var 0)) (.cst (1208925819614629174706176) (0)))))

def F3mF1 : CE := (.sub (.mul (.mul (.mul (.mul (.var 5) (.var 2)) (.var 5)) (.var 2)) (.var 5)) (.cst (1208925819614629174706176) (0)))

def F3mF2 : CE := (.sub (.mul (.mul (.mul (.mul (.var 6) (.add (.cst (1208925819614629174706176) (0)) (.mul (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0))) (.var 3)))) (.var 6)) (.add (.cst (1208925819614629174706176) (0)) (.mul (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0))) (.var 3)))) (.var 6)) (.cst (1208925819614629174706176) (0)))

def F3mF3 : CE := (.sub (.mul (.mul (.mul (.mul (.var 7) (.var 4)) (.var 7)) (.var 4)) (.var 7)) (.var 0))

def F3mF4 : CE := (.sub (.mul (.mul (.mul (.mul (.var 8) (.add (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0))) (.mul (.sub (.mul (.var 2) (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.cst (1208925819614629174706176) (0))) (.var 3)))) (.var 8)) (.add (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0))) (.mul (.sub (.mul (.var 2) (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.cst (1208925819614629174706176) (0))) (.var 3)))) (.var 8)) (.mul (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0))) (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0)))))

def F3mF5 : CE := (.sub (.mul (.mul (.mul (.mul (.var 9) (.add (.add (.add (.add (.mul (.cst (0) (-2417851639229258349412352)) (.var 1)) (.mul (.mul (.var 1) (.var 1)) (.var 0))) (.mul (.cst (-1208925819614629174706176) (0)) (.var 4))) (.mul (.cst (-1208925819614629174706176) (0)) (.mul (.var 2) (.mul (.var 0) (.var 0))))) (.mul (.mul (.var 2) (.var 4)) (.mul (.mul (.var 0) (.var 0)) (.var 0))))) (.var 9)) (.add (.add (.add (.add (.mul (.cst (0) (-2417851639229258349412352)) (.var 1)) (.mul (.mul (.var 1) (.var 1)) (.var 0))) (.mul (.cst (-1208925819614629174706176) (0)) (.var 4))) (.mul (.cst (-1208925819614629174706176) (0)) (.mul (.var 2) (.mul (.var 0) (.var 0))))) (.mul (.mul (.var 2) (.var 4)) (.mul (.mul (.var 0) (.var 0)) (.var 0))))) (.var 9)) (.mul (.mul (.mul (.mul (.var 0) (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0)))))

def F3mF6 : CE := (.sub (.mul (.mul (.mul (.mul (.var 10) (.add (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0))) (.mul (.var 3) (.sub (.mul (.var 4) (.var 0)) (.cst (1208925819614629174706176) (0)))))) (.var 10)) (.add (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0))) (.mul (.var 3) (.sub (.mul (.var 4) (.var 0)) (.cst (1208925819614629174706176) (0)))))) (.var 10)) (.mul (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0))) (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0)))))

def F3mF7 : CE := (.sub (.add (.add (.mul (.mul (.mul (.mul (.cst (90669436471097188102963200) (0)) (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.var 5)) (.var 0)) (.mul (.mul (.mul (.mul (.mul (.cst (30639015972313161803753324544) (0)) (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.var 3)) (.var 8)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.cst (30948500982134506872478105600) (0)) (.sub (.mul (.var 4) (.var 0)) (.cst (1208925819614629174706176) (0)))) (.var 9)) (.var 0))) (.add (.add (.mul (.mul (.mul (.cst (362677745884388752411852800) (0)) (.sub (.mul (.var 2) (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.cst (1208925819614629174706176) (0)))) (.var 5)) (.var 0)) (.mul (.mul (.mul (.mul (.mul (.cst (30639015972313161803753324544) (0)) (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.var 3)) (.var 6)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.cst (30948500982134506872478105600) (0)) (.sub (.mul (.var 4) (.var 0)) (.cst (1208925819614629174706176) (0)))) (.var 7)) (.var 0))))

def F3mF8 : CE := (.sub (.add (.add (.mul (.mul (.mul (.mul (.mul (.mul (.cst (90669436471097188102963200) (0)) (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.var 6)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.mul (.mul (.mul (.cst (362677745884388752411852800) (0)) (.sub (.mul (.var 2) (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.cst (1208925819614629174706176) (0)))) (.var 8)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.cst (30948500982134506872478105600) (0)) (.sub (.mul (.var 4) (.var 0)) (.cst (1208925819614629174706176) (0)))) (.var 10)) (.var 0)) (.var 0))) (.add (.add (.mul (.mul (.mul (.cst (362677745884388752411852800) (0)) (.sub (.mul (.var 2) (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.cst (1208925819614629174706176) (0)))) (.var 5)) (.var 0)) (.mul (.mul (.mul (.mul (.mul (.cst (30639015972313161803753324544) (0)) (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.var 3)) (.var 6)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.cst (30948500982134506872478105600) (0)) (.sub (.mul (.var 4) (.var 0)) (.cst (1208925819614629174706176) (0)))) (.var 7)) (.var 0))))

def F3mF9 : CE := (.sub (.add (.add (.mul (.mul (.mul (.mul (.mul (.cst (90669436471097188102963200) (0)) (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.var 7)) (.var 0)) (.var 0)) (.mul (.mul (.mul (.mul (.cst (362677745884388752411852800) (0)) (.sub (.mul (.var 2) (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.cst (1208925819614629174706176) (0)))) (.var 9)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.mul (.cst (30639015972313161803753324544) (0)) (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.var 3)) (.var 10)) (.var 0)) (.var 0))) (.add (.add (.mul (.mul (.mul (.cst (362677745884388752411852800) (0)) (.sub (.mul (.var 2) (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.cst (1208925819614629174706176) (0)))) (.var 5)) (.var 0)) (.mul (.mul (.mul (.mul (.mul (.cst (30639015972313161803753324544) (0)) (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.var 3)) (.var 6)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.cst (30948500982134506872478105600) (0)) (.sub (.mul (.var 4) (.var 0)) (.cst (1208925819614629174706176) (0)))) (.var 7)) (.var 0))))

def rowsF3m : List CE := [F3mF0, F3mF1, F3mF2, F3mF3, F3mF4, F3mF5, F3mF6, F3mF7, F3mF8, F3mF9]

def rowsF3mF : Fin 10 -> CE := fun i => rowsF3m.getD i.val (.cst 0 0)

def mkF3m (pc h : Int) (cR cI : List Int) (V : List (List Int)) (rR rI : List Int) (Y : List (List Int)) : KDataA where
  k := 1
  n := 10
  F := fun i => rowsF3m.getD i (.cst 0 0)
  pc := fun t => [pc].getD t 0
  h := fun t => [h].getD t 0
  cR := fun j => cR.getD j 0
  cI := fun j => cI.getD j 0
  V := fun a t => (V.getD a []).getD t 0
  rR := fun j => rR.getD j 0
  rI := fun j => rI.getD j 0
  Y := fun a c => (Y.getD a []).getD c 0

def F3pF0 : CE := (.add (.add (.add (.mul (.mul (.mul (.cst (90669436471097188102963200) (0)) (.var 0)) (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.mul (.mul (.cst (362677745884388752411852800) (0)) (.var 0)) (.sub (.mul (.var 2) (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.cst (1208925819614629174706176) (0))))) (.mul (.mul (.cst (30639015972313161803753324544) (0)) (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.var 3))) (.mul (.cst (30948500982134506872478105600) (0)) (.sub (.mul (.var 4) (.var 0)) (.cst (1208925819614629174706176) (0)))))

def F3pF1 : CE := (.sub (.mul (.mul (.mul (.mul (.var 5) (.var 2)) (.var 5)) (.var 2)) (.var 5)) (.cst (1208925819614629174706176) (0)))

def F3pF2 : CE := (.sub (.mul (.mul (.mul (.mul (.var 6) (.add (.cst (1208925819614629174706176) (0)) (.mul (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0))) (.var 3)))) (.var 6)) (.add (.cst (1208925819614629174706176) (0)) (.mul (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0))) (.var 3)))) (.var 6)) (.cst (1208925819614629174706176) (0)))

def F3pF3 : CE := (.sub (.mul (.mul (.mul (.mul (.var 7) (.var 4)) (.var 7)) (.var 4)) (.var 7)) (.var 0))

def F3pF4 : CE := (.sub (.mul (.mul (.mul (.mul (.var 8) (.add (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0))) (.mul (.sub (.mul (.var 2) (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.cst (1208925819614629174706176) (0))) (.var 3)))) (.var 8)) (.add (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0))) (.mul (.sub (.mul (.var 2) (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.cst (1208925819614629174706176) (0))) (.var 3)))) (.var 8)) (.mul (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0))) (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0)))))

def F3pF5 : CE := (.sub (.mul (.mul (.mul (.mul (.var 9) (.add (.add (.add (.add (.mul (.cst (0) (2417851639229258349412352)) (.var 1)) (.mul (.mul (.var 1) (.var 1)) (.var 0))) (.mul (.cst (-1208925819614629174706176) (0)) (.var 4))) (.mul (.cst (-1208925819614629174706176) (0)) (.mul (.var 2) (.mul (.var 0) (.var 0))))) (.mul (.mul (.var 2) (.var 4)) (.mul (.mul (.var 0) (.var 0)) (.var 0))))) (.var 9)) (.add (.add (.add (.add (.mul (.cst (0) (2417851639229258349412352)) (.var 1)) (.mul (.mul (.var 1) (.var 1)) (.var 0))) (.mul (.cst (-1208925819614629174706176) (0)) (.var 4))) (.mul (.cst (-1208925819614629174706176) (0)) (.mul (.var 2) (.mul (.var 0) (.var 0))))) (.mul (.mul (.var 2) (.var 4)) (.mul (.mul (.var 0) (.var 0)) (.var 0))))) (.var 9)) (.mul (.mul (.mul (.mul (.var 0) (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0)))))

def F3pF6 : CE := (.sub (.mul (.mul (.mul (.mul (.var 10) (.add (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0))) (.mul (.var 3) (.sub (.mul (.var 4) (.var 0)) (.cst (1208925819614629174706176) (0)))))) (.var 10)) (.add (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0))) (.mul (.var 3) (.sub (.mul (.var 4) (.var 0)) (.cst (1208925819614629174706176) (0)))))) (.var 10)) (.mul (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0))) (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0)))))

def F3pF7 : CE := (.sub (.add (.add (.mul (.mul (.mul (.mul (.cst (90669436471097188102963200) (0)) (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.var 5)) (.var 0)) (.mul (.mul (.mul (.mul (.mul (.cst (30639015972313161803753324544) (0)) (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.var 3)) (.var 8)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.cst (30948500982134506872478105600) (0)) (.sub (.mul (.var 4) (.var 0)) (.cst (1208925819614629174706176) (0)))) (.var 9)) (.var 0))) (.add (.add (.mul (.mul (.mul (.cst (362677745884388752411852800) (0)) (.sub (.mul (.var 2) (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.cst (1208925819614629174706176) (0)))) (.var 5)) (.var 0)) (.mul (.mul (.mul (.mul (.mul (.cst (30639015972313161803753324544) (0)) (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.var 3)) (.var 6)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.cst (30948500982134506872478105600) (0)) (.sub (.mul (.var 4) (.var 0)) (.cst (1208925819614629174706176) (0)))) (.var 7)) (.var 0))))

def F3pF8 : CE := (.sub (.add (.add (.mul (.mul (.mul (.mul (.mul (.mul (.cst (90669436471097188102963200) (0)) (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.var 6)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.mul (.mul (.mul (.cst (362677745884388752411852800) (0)) (.sub (.mul (.var 2) (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.cst (1208925819614629174706176) (0)))) (.var 8)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.cst (30948500982134506872478105600) (0)) (.sub (.mul (.var 4) (.var 0)) (.cst (1208925819614629174706176) (0)))) (.var 10)) (.var 0)) (.var 0))) (.add (.add (.mul (.mul (.mul (.cst (362677745884388752411852800) (0)) (.sub (.mul (.var 2) (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.cst (1208925819614629174706176) (0)))) (.var 5)) (.var 0)) (.mul (.mul (.mul (.mul (.mul (.cst (30639015972313161803753324544) (0)) (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.var 3)) (.var 6)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.cst (30948500982134506872478105600) (0)) (.sub (.mul (.var 4) (.var 0)) (.cst (1208925819614629174706176) (0)))) (.var 7)) (.var 0))))

def F3pF9 : CE := (.sub (.add (.add (.mul (.mul (.mul (.mul (.mul (.cst (90669436471097188102963200) (0)) (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.var 7)) (.var 0)) (.var 0)) (.mul (.mul (.mul (.mul (.cst (362677745884388752411852800) (0)) (.sub (.mul (.var 2) (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.cst (1208925819614629174706176) (0)))) (.var 9)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.mul (.cst (30639015972313161803753324544) (0)) (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.var 3)) (.var 10)) (.var 0)) (.var 0))) (.add (.add (.mul (.mul (.mul (.cst (362677745884388752411852800) (0)) (.sub (.mul (.var 2) (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.cst (1208925819614629174706176) (0)))) (.var 5)) (.var 0)) (.mul (.mul (.mul (.mul (.mul (.cst (30639015972313161803753324544) (0)) (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.var 3)) (.var 6)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.cst (30948500982134506872478105600) (0)) (.sub (.mul (.var 4) (.var 0)) (.cst (1208925819614629174706176) (0)))) (.var 7)) (.var 0))))

def rowsF3p : List CE := [F3pF0, F3pF1, F3pF2, F3pF3, F3pF4, F3pF5, F3pF6, F3pF7, F3pF8, F3pF9]

def rowsF3pF : Fin 10 -> CE := fun i => rowsF3p.getD i.val (.cst 0 0)

def mkF3p (pc h : Int) (cR cI : List Int) (V : List (List Int)) (rR rI : List Int) (Y : List (List Int)) : KDataA where
  k := 1
  n := 10
  F := fun i => rowsF3p.getD i (.cst 0 0)
  pc := fun t => [pc].getD t 0
  h := fun t => [h].getD t 0
  cR := fun j => cR.getD j 0
  cI := fun j => cI.getD j 0
  V := fun a t => (V.getD a []).getD t 0
  rR := fun j => rR.getD j 0
  rI := fun j => rI.getD j 0
  Y := fun a c => (Y.getD a []).getD c 0

def F2mF0 : CE := (.add (.add (.add (.mul (.mul (.mul (.cst (90669436471097188102963200) (0)) (.var 0)) (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.mul (.mul (.cst (362677745884388752411852800) (0)) (.var 0)) (.sub (.mul (.var 2) (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.cst (1208925819614629174706176) (0))))) (.mul (.mul (.cst (30948500982134506872478105600) (0)) (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.var 4))) (.mul (.cst (30639015972313161803753324544) (0)) (.sub (.mul (.var 3) (.var 0)) (.cst (1208925819614629174706176) (0)))))

def F2mF1 : CE := (.sub (.mul (.mul (.mul (.mul (.var 5) (.var 2)) (.var 5)) (.var 2)) (.var 5)) (.cst (1208925819614629174706176) (0)))

def F2mF2 : CE := (.sub (.mul (.mul (.mul (.mul (.var 6) (.var 3)) (.var 6)) (.var 3)) (.var 6)) (.var 0))

def F2mF3 : CE := (.sub (.mul (.mul (.mul (.mul (.var 7) (.add (.cst (1208925819614629174706176) (0)) (.mul (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0))) (.var 4)))) (.var 7)) (.add (.cst (1208925819614629174706176) (0)) (.mul (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0))) (.var 4)))) (.var 7)) (.cst (1208925819614629174706176) (0)))

def F2mF4 : CE := (.sub (.mul (.mul (.mul (.mul (.var 8) (.add (.add (.add (.add (.mul (.cst (0) (-2417851639229258349412352)) (.var 1)) (.mul (.mul (.var 1) (.var 1)) (.var 0))) (.mul (.cst (-1208925819614629174706176) (0)) (.var 3))) (.mul (.cst (-1208925819614629174706176) (0)) (.mul (.var 2) (.mul (.var 0) (.var 0))))) (.mul (.mul (.var 2) (.var 3)) (.mul (.mul (.var 0) (.var 0)) (.var 0))))) (.var 8)) (.add (.add (.add (.add (.mul (.cst (0) (-2417851639229258349412352)) (.var 1)) (.mul (.mul (.var 1) (.var 1)) (.var 0))) (.mul (.cst (-1208925819614629174706176) (0)) (.var 3))) (.mul (.cst (-1208925819614629174706176) (0)) (.mul (.var 2) (.mul (.var 0) (.var 0))))) (.mul (.mul (.var 2) (.var 3)) (.mul (.mul (.var 0) (.var 0)) (.var 0))))) (.var 8)) (.mul (.mul (.mul (.mul (.var 0) (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0)))))

def F2mF5 : CE := (.sub (.mul (.mul (.mul (.mul (.var 9) (.add (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0))) (.mul (.sub (.mul (.var 2) (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.cst (1208925819614629174706176) (0))) (.var 4)))) (.var 9)) (.add (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0))) (.mul (.sub (.mul (.var 2) (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.cst (1208925819614629174706176) (0))) (.var 4)))) (.var 9)) (.mul (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0))) (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0)))))

def F2mF6 : CE := (.sub (.mul (.mul (.mul (.mul (.var 10) (.add (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0))) (.mul (.var 4) (.sub (.mul (.var 3) (.var 0)) (.cst (1208925819614629174706176) (0)))))) (.var 10)) (.add (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0))) (.mul (.var 4) (.sub (.mul (.var 3) (.var 0)) (.cst (1208925819614629174706176) (0)))))) (.var 10)) (.mul (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0))) (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0)))))

def F2mF7 : CE := (.sub (.add (.add (.mul (.mul (.mul (.mul (.cst (90669436471097188102963200) (0)) (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.var 5)) (.var 0)) (.mul (.mul (.mul (.cst (30639015972313161803753324544) (0)) (.sub (.mul (.var 3) (.var 0)) (.cst (1208925819614629174706176) (0)))) (.var 8)) (.var 0))) (.mul (.mul (.mul (.mul (.mul (.cst (30948500982134506872478105600) (0)) (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.var 4)) (.var 9)) (.var 0)) (.var 0))) (.add (.add (.mul (.mul (.mul (.cst (362677745884388752411852800) (0)) (.sub (.mul (.var 2) (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.cst (1208925819614629174706176) (0)))) (.var 5)) (.var 0)) (.mul (.mul (.mul (.mul (.mul (.cst (30948500982134506872478105600) (0)) (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.var 4)) (.var 7)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.cst (30639015972313161803753324544) (0)) (.sub (.mul (.var 3) (.var 0)) (.cst (1208925819614629174706176) (0)))) (.var 6)) (.var 0))))

def F2mF8 : CE := (.sub (.add (.add (.mul (.mul (.mul (.mul (.mul (.cst (90669436471097188102963200) (0)) (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.var 6)) (.var 0)) (.var 0)) (.mul (.mul (.mul (.mul (.cst (362677745884388752411852800) (0)) (.sub (.mul (.var 2) (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.cst (1208925819614629174706176) (0)))) (.var 8)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.mul (.cst (30948500982134506872478105600) (0)) (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.var 4)) (.var 10)) (.var 0)) (.var 0))) (.add (.add (.mul (.mul (.mul (.cst (362677745884388752411852800) (0)) (.sub (.mul (.var 2) (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.cst (1208925819614629174706176) (0)))) (.var 5)) (.var 0)) (.mul (.mul (.mul (.mul (.mul (.cst (30948500982134506872478105600) (0)) (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.var 4)) (.var 7)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.cst (30639015972313161803753324544) (0)) (.sub (.mul (.var 3) (.var 0)) (.cst (1208925819614629174706176) (0)))) (.var 6)) (.var 0))))

def F2mF9 : CE := (.sub (.add (.add (.mul (.mul (.mul (.mul (.mul (.mul (.cst (90669436471097188102963200) (0)) (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.var 7)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.mul (.mul (.mul (.cst (362677745884388752411852800) (0)) (.sub (.mul (.var 2) (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.cst (1208925819614629174706176) (0)))) (.var 9)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.cst (30639015972313161803753324544) (0)) (.sub (.mul (.var 3) (.var 0)) (.cst (1208925819614629174706176) (0)))) (.var 10)) (.var 0)) (.var 0))) (.add (.add (.mul (.mul (.mul (.cst (362677745884388752411852800) (0)) (.sub (.mul (.var 2) (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.cst (1208925819614629174706176) (0)))) (.var 5)) (.var 0)) (.mul (.mul (.mul (.mul (.mul (.cst (30948500982134506872478105600) (0)) (.add (.cst (0) (-1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.var 4)) (.var 7)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.cst (30639015972313161803753324544) (0)) (.sub (.mul (.var 3) (.var 0)) (.cst (1208925819614629174706176) (0)))) (.var 6)) (.var 0))))

def rowsF2m : List CE := [F2mF0, F2mF1, F2mF2, F2mF3, F2mF4, F2mF5, F2mF6, F2mF7, F2mF8, F2mF9]

def rowsF2mF : Fin 10 -> CE := fun i => rowsF2m.getD i.val (.cst 0 0)

def mkF2m (pc h : Int) (cR cI : List Int) (V : List (List Int)) (rR rI : List Int) (Y : List (List Int)) : KDataA where
  k := 1
  n := 10
  F := fun i => rowsF2m.getD i (.cst 0 0)
  pc := fun t => [pc].getD t 0
  h := fun t => [h].getD t 0
  cR := fun j => cR.getD j 0
  cI := fun j => cI.getD j 0
  V := fun a t => (V.getD a []).getD t 0
  rR := fun j => rR.getD j 0
  rI := fun j => rI.getD j 0
  Y := fun a c => (Y.getD a []).getD c 0

def F2pF0 : CE := (.add (.add (.add (.mul (.mul (.mul (.cst (90669436471097188102963200) (0)) (.var 0)) (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.mul (.mul (.cst (362677745884388752411852800) (0)) (.var 0)) (.sub (.mul (.var 2) (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.cst (1208925819614629174706176) (0))))) (.mul (.mul (.cst (30948500982134506872478105600) (0)) (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.var 4))) (.mul (.cst (30639015972313161803753324544) (0)) (.sub (.mul (.var 3) (.var 0)) (.cst (1208925819614629174706176) (0)))))

def F2pF1 : CE := (.sub (.mul (.mul (.mul (.mul (.var 5) (.var 2)) (.var 5)) (.var 2)) (.var 5)) (.cst (1208925819614629174706176) (0)))

def F2pF2 : CE := (.sub (.mul (.mul (.mul (.mul (.var 6) (.var 3)) (.var 6)) (.var 3)) (.var 6)) (.var 0))

def F2pF3 : CE := (.sub (.mul (.mul (.mul (.mul (.var 7) (.add (.cst (1208925819614629174706176) (0)) (.mul (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0))) (.var 4)))) (.var 7)) (.add (.cst (1208925819614629174706176) (0)) (.mul (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0))) (.var 4)))) (.var 7)) (.cst (1208925819614629174706176) (0)))

def F2pF4 : CE := (.sub (.mul (.mul (.mul (.mul (.var 8) (.add (.add (.add (.add (.mul (.cst (0) (2417851639229258349412352)) (.var 1)) (.mul (.mul (.var 1) (.var 1)) (.var 0))) (.mul (.cst (-1208925819614629174706176) (0)) (.var 3))) (.mul (.cst (-1208925819614629174706176) (0)) (.mul (.var 2) (.mul (.var 0) (.var 0))))) (.mul (.mul (.var 2) (.var 3)) (.mul (.mul (.var 0) (.var 0)) (.var 0))))) (.var 8)) (.add (.add (.add (.add (.mul (.cst (0) (2417851639229258349412352)) (.var 1)) (.mul (.mul (.var 1) (.var 1)) (.var 0))) (.mul (.cst (-1208925819614629174706176) (0)) (.var 3))) (.mul (.cst (-1208925819614629174706176) (0)) (.mul (.var 2) (.mul (.var 0) (.var 0))))) (.mul (.mul (.var 2) (.var 3)) (.mul (.mul (.var 0) (.var 0)) (.var 0))))) (.var 8)) (.mul (.mul (.mul (.mul (.var 0) (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0)))))

def F2pF5 : CE := (.sub (.mul (.mul (.mul (.mul (.var 9) (.add (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0))) (.mul (.sub (.mul (.var 2) (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.cst (1208925819614629174706176) (0))) (.var 4)))) (.var 9)) (.add (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0))) (.mul (.sub (.mul (.var 2) (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.cst (1208925819614629174706176) (0))) (.var 4)))) (.var 9)) (.mul (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0))) (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0)))))

def F2pF6 : CE := (.sub (.mul (.mul (.mul (.mul (.var 10) (.add (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0))) (.mul (.var 4) (.sub (.mul (.var 3) (.var 0)) (.cst (1208925819614629174706176) (0)))))) (.var 10)) (.add (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0))) (.mul (.var 4) (.sub (.mul (.var 3) (.var 0)) (.cst (1208925819614629174706176) (0)))))) (.var 10)) (.mul (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0))) (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0)))))

def F2pF7 : CE := (.sub (.add (.add (.mul (.mul (.mul (.mul (.cst (90669436471097188102963200) (0)) (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.var 5)) (.var 0)) (.mul (.mul (.mul (.cst (30639015972313161803753324544) (0)) (.sub (.mul (.var 3) (.var 0)) (.cst (1208925819614629174706176) (0)))) (.var 8)) (.var 0))) (.mul (.mul (.mul (.mul (.mul (.cst (30948500982134506872478105600) (0)) (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.var 4)) (.var 9)) (.var 0)) (.var 0))) (.add (.add (.mul (.mul (.mul (.cst (362677745884388752411852800) (0)) (.sub (.mul (.var 2) (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.cst (1208925819614629174706176) (0)))) (.var 5)) (.var 0)) (.mul (.mul (.mul (.mul (.mul (.cst (30948500982134506872478105600) (0)) (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.var 4)) (.var 7)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.cst (30639015972313161803753324544) (0)) (.sub (.mul (.var 3) (.var 0)) (.cst (1208925819614629174706176) (0)))) (.var 6)) (.var 0))))

def F2pF8 : CE := (.sub (.add (.add (.mul (.mul (.mul (.mul (.mul (.cst (90669436471097188102963200) (0)) (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.var 6)) (.var 0)) (.var 0)) (.mul (.mul (.mul (.mul (.cst (362677745884388752411852800) (0)) (.sub (.mul (.var 2) (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.cst (1208925819614629174706176) (0)))) (.var 8)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.mul (.cst (30948500982134506872478105600) (0)) (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.var 4)) (.var 10)) (.var 0)) (.var 0))) (.add (.add (.mul (.mul (.mul (.cst (362677745884388752411852800) (0)) (.sub (.mul (.var 2) (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.cst (1208925819614629174706176) (0)))) (.var 5)) (.var 0)) (.mul (.mul (.mul (.mul (.mul (.cst (30948500982134506872478105600) (0)) (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.var 4)) (.var 7)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.cst (30639015972313161803753324544) (0)) (.sub (.mul (.var 3) (.var 0)) (.cst (1208925819614629174706176) (0)))) (.var 6)) (.var 0))))

def F2pF9 : CE := (.sub (.add (.add (.mul (.mul (.mul (.mul (.mul (.mul (.cst (90669436471097188102963200) (0)) (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.var 7)) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.mul (.mul (.mul (.cst (362677745884388752411852800) (0)) (.sub (.mul (.var 2) (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.cst (1208925819614629174706176) (0)))) (.var 9)) (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.mul (.cst (30639015972313161803753324544) (0)) (.sub (.mul (.var 3) (.var 0)) (.cst (1208925819614629174706176) (0)))) (.var 10)) (.var 0)) (.var 0))) (.add (.add (.mul (.mul (.mul (.cst (362677745884388752411852800) (0)) (.sub (.mul (.var 2) (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.cst (1208925819614629174706176) (0)))) (.var 5)) (.var 0)) (.mul (.mul (.mul (.mul (.mul (.cst (30948500982134506872478105600) (0)) (.add (.cst (0) (1208925819614629174706176)) (.mul (.var 1) (.var 0)))) (.var 4)) (.var 7)) (.var 0)) (.var 0))) (.mul (.mul (.mul (.cst (30639015972313161803753324544) (0)) (.sub (.mul (.var 3) (.var 0)) (.cst (1208925819614629174706176) (0)))) (.var 6)) (.var 0))))

def rowsF2p : List CE := [F2pF0, F2pF1, F2pF2, F2pF3, F2pF4, F2pF5, F2pF6, F2pF7, F2pF8, F2pF9]

def rowsF2pF : Fin 10 -> CE := fun i => rowsF2p.getD i.val (.cst 0 0)

def mkF2p (pc h : Int) (cR cI : List Int) (V : List (List Int)) (rR rI : List Int) (Y : List (List Int)) : KDataA where
  k := 1
  n := 10
  F := fun i => rowsF2p.getD i (.cst 0 0)
  pc := fun t => [pc].getD t 0
  h := fun t => [h].getD t 0
  cR := fun j => cR.getD j 0
  cI := fun j => cI.getD j 0
  V := fun a t => (V.getD a []).getD t 0
  rR := fun j => rR.getD j 0
  rI := fun j => rI.getD j 0
  Y := fun a c => (Y.getD a []).getD c 0

end RefA1C.Z10Far2RowsV1
