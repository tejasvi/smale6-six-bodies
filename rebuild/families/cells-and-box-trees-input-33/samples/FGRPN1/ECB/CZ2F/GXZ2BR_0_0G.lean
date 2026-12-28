import FGRPN1.ECB.Z2FV1
import FGRPN1.ECB.Z2FNzV1
import FGRPN1.ECW.DiscV1
import E3WK.T1T2V1
import PK2.GXZ2BR1_GXZ2BR_0_0T
import PK2.GXZ2BR1_GXZ2BR_0_0K

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! # FGRPN1.ECB.CZ2F.GXZ2BR_0_0G (fgrPN1, py/ecb_z2fcell_emit_v2.py): fgrAlphaX1's cell PK2.GXZ2BR1_GXZ2BR_0_0 of chart Z2F, the part without the chart link: the record `T`,
`T.OK` from the cell's tube theorem, one zero per fibre (`hu`), the five discs of py/nz_z2f_v1.py (cs from pairKit2's nz_v1), `GOKZ` on the tube
(`good`) with the zero's common branch centre `s`.  Standard axioms only. -/

namespace FGRPN1.ECB.CZ2F.GXZ2BR_0_0

open MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.KG MixHoTM.Chk MixHoTM.Kill MixTM5 MixTMS MixTMKitsW192 PK2 PK2.RG Q012T1
open PK2.ChartFAZ2T12FV1

noncomputable section

/-- the cell as `PTube1` -/
def T : PTube1 where
  K := K8
  hK := K8_lok
  wd := PK2.GXZ2BR1_GXZ2BR_0_0.wd
  tsP := PK2.GXZ2BR1_GXZ2BR_0_0.ts6
  tsL := PK2.GXZ2BR1_GXZ2BR_0_0.tsY
  pcs := PK2.GXZ2BR1_GXZ2BR_0_0.pcs
  parSt := PK2.GXZ2BR1_GXZ2BR_0_0.parSt
  lamSt := PK2.GXZ2BR1_GXZ2BR_0_0.lamSt
  cenSt := PK2.GXZ2BR1_GXZ2BR_0_0.cenSt
  radN := PK2.GXZ2BR1_GXZ2BR_0_0.radN
  N := NX
  body := body
  outB := outB
  al := 0

theorem ok : T.OK where
  shape := by decide +kernel
  hpar := by decide +kernel
  hk := PK2.GXZ2BR1_GXZ2BR_0_0.hk
  hwf := hwf
  tube := fun q => by
    obtain ⟨y, h1, h2, h3, h4⟩ := PK2.GXZ2BR1_GXZ2BR_0_0.tube q
    exact ⟨y, h1, h2, h3, h4⟩

theorem hB : ∀ j < T.N, T.parSt.getD j [] = [] := by decide +kernel
theorem hcen1 : ∀ l < T.N, (T.cenSt.getD l []).length = 1 := by decide +kernel
theorem hsgd : ∀ l < T.N, sgdSt T.K T.wd T.tsP (T.cenSt.getD l []) = true := by decide +kernel

theorem hu : ∀ c ∈ T.Tc, ∀ c' ∈ T.Tc, c.1 = c'.1 → T.zero c → T.zero c' → c = c' :=
  fun a ha b hb e za zb => T.fiber_unique ok hB hcen1 hsgd a b ha hb e za zb

def cs : List (ℤ × ℤ × ℕ × ℕ) := [((-20292427022256040064), (3104671820708), 64, 272884998971839173), ((17889897212346130432), (-52320983601656), 64, 298455879970080145), ((41615067503806234624), (52230457676678504448), 64, 2333099865780830816), ((-21455921169163157504), (-21876081977795432448), 64, 558939434496297640), ((-9223372046846697472), (-15975349115984953344), 64, 283607529658)]

def ds (i : ℕ) : Dsc := Dsc.ofK 64 (cs.getD i (0, 0, 0, 0))

theorem prog_okN : ProgOK (buildProg1 NX FGRPN1.ECB.Z2FNz.nzBody) := PK2.GXZ2BR1_GXZ2BR_0_0.progOK_of_b _ (by decide +kernel)

theorem disc_test : discTestS K8 K8_lok PK2.GXZ2BR1_GXZ2BR_0_0.wd PK2.GXZ2BR1_GXZ2BR_0_0.ts6 PK2.GXZ2BR1_GXZ2BR_0_0.tsY PK2.GXZ2BR1_GXZ2BR_0_0.pcs PK2.GXZ2BR1_GXZ2BR_0_0.parSt PK2.GXZ2BR1_GXZ2BR_0_0.lamSt PK2.GXZ2BR1_GXZ2BR_0_0.cenSt PK2.GXZ2BR1_GXZ2BR_0_0.radN NX
    FGRPN1.ECB.Z2FNz.nzBody FGRPN1.ECB.Z2FNz.nzOut 10 5 cs = true := by decide +kernel

theorem good_disc : ∀ c ∈ T.Tc, ∀ i < 5, (ds i).Mem (FGRPN1.ECB.Z2FNz.nzE c.1 c.2 i) := by
  have hwfN : wfB (T.N + 3) FGRPN1.ECB.Z2FNz.nzBody = true := FGRPN1.ECB.Z2FNz.hwf
  have g := E3WK.T2.disc_on_TcW T FGRPN1.ECB.Z2FNz.nzBody FGRPN1.ECB.Z2FNz.nzOut hwfN 5 (fun i z => (ds i).Mem z)
    (fun q y hy => fun i hi => Dsc.mem_ofK (tube_disc1 K8 K8_lok PK2.GXZ2BR1_GXZ2BR_0_0.wd PK2.GXZ2BR1_GXZ2BR_0_0.ts6 PK2.GXZ2BR1_GXZ2BR_0_0.tsY PK2.GXZ2BR1_GXZ2BR_0_0.pcs PK2.GXZ2BR1_GXZ2BR_0_0.parSt PK2.GXZ2BR1_GXZ2BR_0_0.lamSt PK2.GXZ2BR1_GXZ2BR_0_0.cenSt PK2.GXZ2BR1_GXZ2BR_0_0.radN NX body outB
      FGRPN1.ECB.Z2FNz.nzBody FGRPN1.ECB.Z2FNz.nzOut PK2.GXZ2BR1_GXZ2BR_0_0.hpcs PK2.GXZ2BR1_GXZ2BR_0_0.hk 10 5 FGRPN1.ECB.Z2FNz.hwf FGRPN1.ECB.Z2FNz.hout prog_okN cs disc_test q y hy i hi))
  intro c hc i hi
  have gc := g c hc i hi
  rw [← FGRPN1.ECB.Z2FNz.rowN c.2 c.1 i hi]
  exact gc

theorem sec0 : FGRPN1.ECW.secB (ds 0) = true := by decide +kernel
theorem sec1 : FGRPN1.ECW.secB (ds 1) = true := by decide +kernel
theorem pre2 : (ds 2).re (E3WK.T2.dOf (963577 / 1048576 : ℚ) (206779 / 524288 : ℚ)) (2205725987672852241186544009969 / 1267649708463045253678883667968 : ℚ) = true := by decide +kernel
theorem lo3 : (ds 3).lo (3760356772504436395 / 4611686018427387904 : ℚ) = true := by decide +kernel
theorem lo4 : (ds 4).lo (9223371954291360675 / 18446744073709551616 : ℚ) = true := by decide +kernel

/-- the branch of `P^(1/2)` and the centres of the cube roots -/
def s : ℂ := E3WK.T2.sQ (963577 / 1048576 : ℚ) (206779 / 524288 : ℚ)
def r0 : ℂ := FGRPN1.ECW.ctr (ds 0)
def v0 : ℂ := FGRPN1.ECW.ctr (ds 1)

theorem good : ∀ c ∈ T.Tc, FGRPN1.ECB.Z2F.GOKZ s r0 v0 c := by
  intro c hc
  have r := good_disc c hc
  have hN : (0 : ℚ) < (963577 / 1048576 : ℚ) ^ 2 + (206779 / 524288 : ℚ) ^ 2 := by norm_num
  have hNr : (0 : ℝ) < (((963577 / 1048576 : ℚ) ^ 2 + (206779 / 524288 : ℚ) ^ 2 : ℚ) : ℝ) := by exact_mod_cast hN
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e
    have e' : E3WK.T2.sQ (963577 / 1048576 : ℚ) (206779 / 524288 : ℚ) = 0 := e
    have k := E3WK.T2.sQ_sq_mul (963577 / 1048576 : ℚ) (206779 / 524288 : ℚ) hN
    rw [e', zero_pow (by norm_num), zero_mul] at k
    exact (Complex.ofReal_ne_zero.mpr hNr.ne') k.symm
  · have k := FGRPN1.ECW.sec3_of_disc sec0 (r 0 (by norm_num))
    have e : FGRPN1.ECB.Z2F.xM c.1 c.2 0 = FGRPN1.ECB.Z2FNz.nzE c.1 c.2 0 := by
      rw [FGRPN1.ECB.Z2F.xM0]; simp only [FGRPN1.ECB.Z2FNz.nzE]; ring
    rw [e]; exact k
  · exact FGRPN1.ECW.sec3_of_disc sec1 (r 1 (by norm_num))
  · have k := (Dsc.re_of pre2 (r 2 (by norm_num))).2
    show 0 < (c.2 3 / E3WK.T2.sQ (963577 / 1048576 : ℚ) (206779 / 524288 : ℚ) ^ 2).re
    rw [E3WK.T2.re_div_sQ (963577 / 1048576 : ℚ) (206779 / 524288 : ℚ) hN]
    have hd : (0 : ℝ) < ((2205725987672852241186544009969 / 1267649708463045253678883667968 : ℚ) : ℝ) := by norm_num
    exact div_pos (lt_of_lt_of_le hd k) hNr
  · have k := Dsc.lo_of lo3 (r 3 (by norm_num))
    have hl : (0 : ℝ) < ((3760356772504436395 / 4611686018427387904 : ℚ) : ℝ) := by norm_num
    exact fun e => by rw [show FGRPN1.ECB.Z2FNz.nzE c.1 c.2 3 = c.2 4 from rfl, e, norm_zero] at k; linarith
  · have k := Dsc.lo_of lo4 (r 4 (by norm_num))
    have hl : (0 : ℝ) < ((9223371954291360675 / 18446744073709551616 : ℚ) : ℝ) := by norm_num
    exact fun e => by rw [show FGRPN1.ECB.Z2FNz.nzE c.1 c.2 4 = c.2 11 from rfl, e, norm_zero] at k; linarith

end

end FGRPN1.ECB.CZ2F.GXZ2BR_0_0

#print axioms FGRPN1.ECB.CZ2F.GXZ2BR_0_0.hu
#print axioms FGRPN1.ECB.CZ2F.GXZ2BR_0_0.good
