import HA1.GK.KrawAA

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! RefA1C.LegRowsV1 (refA1cen1 2026-12-14): the shared rows constant of the light-mass leg (mu(s) = (75 s, 300 s, 25344, 25600) / (375 s + 50944); rows r1..r10 multiplied by 375 s + 50944, integer in s; var 0 = s; vars 1..10 = P12, P13, W1, P02, P03, W0, eps, P01, Lambda, x; py/tube_pilot_v1.py rows_ce) and the single record constructor mkLeg (k = 1, n = 10). -/

namespace RefA1C.LegRowsV1

open HA1.GK L8B.F1.Iv

def F0 : CE := (.sub (.mul (.mul (.var 1) (.var 1)) (.mul (.var 10) (.var 3))) (.cst (1208925819614629174706176) (0)))

def F1 : CE := (.sub (.mul (.mul (.var 2) (.var 2)) (.mul (.sub (.var 10) (.cst (1208925819614629174706176) (0))) (.sub (.var 3) (.cst (1208925819614629174706176) (0))))) (.cst (1208925819614629174706176) (0)))

def F2 : CE := (.add (.add (.add (.mul (.mul (.cst (90669436471097188102963200) (0)) (.var 0)) (.mul (.var 7) (.mul (.mul (.var 8) (.var 8)) (.var 8)))) (.mul (.cst (-30639015972313161803753324544) (0)) (.mul (.var 10) (.mul (.mul (.var 1) (.var 1)) (.var 1))))) (.mul (.cst (30948500982134506872478105600) (0)) (.mul (.sub (.cst (1208925819614629174706176) (0)) (.var 10)) (.mul (.mul (.var 2) (.var 2)) (.var 2))))) (.mul (.var 9) (.sub (.mul (.add (.mul (.cst (453347182355485940514816000) (0)) (.var 0)) (.cst (61587516954447668676231430144) (0))) (.var 10)) (.add (.add (.mul (.mul (.cst (90669436471097188102963200) (0)) (.var 0)) (.add (.var 10) (.var 7))) (.mul (.mul (.cst (362677745884388752411852800) (0)) (.var 0)) (.var 10))) (.cst (30948500982134506872478105600) (0))))))

def F3 : CE := (.sub (.mul (.mul (.var 4) (.var 4)) (.mul (.add (.var 10) (.var 7)) (.var 6))) (.cst (1208925819614629174706176) (0)))

def F4 : CE := (.sub (.mul (.mul (.var 5) (.var 5)) (.mul (.sub (.add (.var 10) (.var 7)) (.cst (1208925819614629174706176) (0))) (.sub (.var 6) (.cst (1208925819614629174706176) (0))))) (.cst (1208925819614629174706176) (0)))

def F5 : CE := (.add (.add (.add (.mul (.mul (.cst (-362677745884388752411852800) (0)) (.var 0)) (.mul (.var 7) (.mul (.mul (.var 8) (.var 8)) (.var 8)))) (.mul (.cst (-30639015972313161803753324544) (0)) (.mul (.add (.var 10) (.var 7)) (.mul (.mul (.var 4) (.var 4)) (.var 4))))) (.mul (.cst (30948500982134506872478105600) (0)) (.mul (.sub (.cst (1208925819614629174706176) (0)) (.add (.var 10) (.var 7))) (.mul (.mul (.var 5) (.var 5)) (.var 5))))) (.mul (.var 9) (.sub (.mul (.add (.mul (.cst (453347182355485940514816000) (0)) (.var 0)) (.cst (61587516954447668676231430144) (0))) (.add (.var 10) (.var 7))) (.add (.add (.mul (.mul (.cst (90669436471097188102963200) (0)) (.var 0)) (.add (.var 10) (.var 7))) (.mul (.mul (.cst (362677745884388752411852800) (0)) (.var 0)) (.var 10))) (.cst (30948500982134506872478105600) (0))))))

def F6 : CE := (.sub (.mul (.mul (.var 8) (.var 8)) (.mul (.var 7) (.sub (.var 6) (.var 3)))) (.cst (1208925819614629174706176) (0)))

def F7 : CE := (.add (.add (.add (.mul (.mul (.cst (90669436471097188102963200) (0)) (.var 0)) (.mul (.sub (.var 6) (.var 3)) (.mul (.mul (.var 8) (.var 8)) (.var 8)))) (.mul (.cst (-30639015972313161803753324544) (0)) (.mul (.var 3) (.mul (.mul (.var 1) (.var 1)) (.var 1))))) (.mul (.cst (30948500982134506872478105600) (0)) (.mul (.sub (.cst (1208925819614629174706176) (0)) (.var 3)) (.mul (.mul (.var 2) (.var 2)) (.var 2))))) (.mul (.var 9) (.sub (.mul (.add (.mul (.cst (453347182355485940514816000) (0)) (.var 0)) (.cst (61587516954447668676231430144) (0))) (.var 3)) (.add (.add (.mul (.mul (.cst (90669436471097188102963200) (0)) (.var 0)) (.var 6)) (.mul (.mul (.cst (362677745884388752411852800) (0)) (.var 0)) (.var 3))) (.cst (30948500982134506872478105600) (0))))))

def F8 : CE := (.sub (.add (.add (.mul (.mul (.cst (90669436471097188102963200) (0)) (.var 0)) (.mul (.add (.var 10) (.var 7)) (.mul (.mul (.var 4) (.var 4)) (.var 4)))) (.mul (.mul (.cst (362677745884388752411852800) (0)) (.var 0)) (.mul (.var 10) (.mul (.mul (.var 1) (.var 1)) (.var 1))))) (.cst (30948500982134506872478105600) (0))) (.mul (.var 9) (.add (.add (.mul (.mul (.cst (90669436471097188102963200) (0)) (.var 0)) (.add (.var 10) (.var 7))) (.mul (.mul (.cst (362677745884388752411852800) (0)) (.var 0)) (.var 10))) (.cst (30948500982134506872478105600) (0)))))

def F9 : CE := (.add (.add (.add (.mul (.mul (.cst (-362677745884388752411852800) (0)) (.var 0)) (.mul (.sub (.var 6) (.var 3)) (.mul (.mul (.var 8) (.var 8)) (.var 8)))) (.mul (.cst (-30639015972313161803753324544) (0)) (.mul (.var 6) (.mul (.mul (.var 4) (.var 4)) (.var 4))))) (.mul (.cst (30948500982134506872478105600) (0)) (.mul (.sub (.cst (1208925819614629174706176) (0)) (.var 6)) (.mul (.mul (.var 5) (.var 5)) (.var 5))))) (.mul (.var 9) (.sub (.mul (.add (.mul (.cst (453347182355485940514816000) (0)) (.var 0)) (.cst (61587516954447668676231430144) (0))) (.var 6)) (.add (.add (.mul (.mul (.cst (90669436471097188102963200) (0)) (.var 0)) (.var 6)) (.mul (.mul (.cst (362677745884388752411852800) (0)) (.var 0)) (.var 3))) (.cst (30948500982134506872478105600) (0))))))

def rowsLeg : List CE := [F0, F1, F2, F3, F4, F5, F6, F7, F8, F9]

def mkLeg (pc h : Int) (cR cI : List Int) (V : List (List Int)) (rR rI : List Int) (Y : List (List Int)) : KDataA where
  k := 1
  n := 10
  F := fun i => rowsLeg.getD i (.cst 0 0)
  pc := fun t => [pc].getD t 0
  h := fun t => [h].getD t 0
  cR := fun j => cR.getD j 0
  cI := fun j => cI.getD j 0
  V := fun a t => (V.getD a []).getD t 0
  rR := fun j => rR.getD j 0
  rI := fun j => rI.getD j 0
  Y := fun a c => (Y.getD a []).getD c 0

end RefA1C.LegRowsV1
