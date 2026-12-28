import NSF1M.MA14cn2ecd8b21Ch0V1
import NSF1M.MA14cn2ecd8b21Ch1V1
import NSF1M.MA14cn2ecd8b21Ch2V1
import NSF1M.MA14cn2ecd8b21Ch3V1
import NSF1M.MA14cn2ecd8b21Ch4V1
import NSF1M.MA14cn2ecd8b21Ch5V1
import NSF1M.MA14cn2ecd8b21Ch6V1
import NSF1M.MA14cn2ecd8b21Ch7V1
import MMCK.TbV1
import MMCK.A14K7V1
import QMM1.KTCoreQMMA14d6ZLEqV1
import TSW1.GlueNBGSRF2NV1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NSF1M.MA14cn2ecd8b21

open PTM PTMCore1 SPSP1.D3PTM TSW1.NPG NPKC2.MR

theorem lay_ok : LayOK LAY_n3d6s184 := ⟨LAY_n3d6s184_ok, by decide, by decide⟩

theorem box_ok : boxB LAY_n3d6s184 CS HS = true := by decide +kernel

theorem tubeU_c : tubeBC LAY_n3d6s184 QMM1.KTCoreQMMA14ZLV1.KT (pins LAY_n3d6s184 CS HS) RU = true := MMCK.tb (MMCK.A14.K7.chunk rfl (by decide +kernel))

theorem tubeU_ok : tubeBC LAY_n3d6s184 QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2.KT (pins LAY_n3d6s184 CS HS) RU = true := QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans tubeU_c

theorem huA_ok : QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2.uAtom ∈ (decTube LAY_n3d6s184 RU).atoms := by decide +kernel

theorem hq_ok : nearB LAY_n3d6s184 ((mkAll LAY_n3d6s184 (decTube LAY_n3d6s184 RU).cen).1.getD 0 zero) (UQD.mod LAY_n3d6s184 CS HS) 0 UQD.d = true := by decide +kernel

theorem uok : UOK QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RU UQD := ⟨lay_ok, rfl, box_ok, rfl, tubeU_ok, rfl, huA_ok, hq_ok⟩

noncomputable def T0 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R0_0)

noncomputable def C0 : Cls := ⟨1, H0, T0⟩

theorem k0 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C0 := ⟨by decide +kernel, s0_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t0_0)⟩

noncomputable def T1 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R1_0)

noncomputable def C1 : Cls := ⟨1, H1, T1⟩

theorem k1 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C1 := ⟨by decide +kernel, s1_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t1_0)⟩

noncomputable def T2 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R2_0)

noncomputable def C2 : Cls := ⟨1, H2, T2⟩

theorem k2 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C2 := ⟨by decide +kernel, s2_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t2_0)⟩

noncomputable def T3 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R3_0)

noncomputable def C3 : Cls := ⟨1, H3, T3⟩

theorem k3 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C3 := ⟨by decide +kernel, s3_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t3_0)⟩

noncomputable def T4 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R4_0)

noncomputable def C4 : Cls := ⟨1, H4, T4⟩

theorem k4 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C4 := ⟨by decide +kernel, s4_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t4_0)⟩

noncomputable def T5 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R5_0)

noncomputable def C5 : Cls := ⟨1, H5, T5⟩

theorem k5 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C5 := ⟨by decide +kernel, s5_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t5_0)⟩

noncomputable def T6 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R6_0)

noncomputable def C6 : Cls := ⟨1, H6, T6⟩

theorem k6 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C6 := ⟨by decide +kernel, s6_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t6_0)⟩

noncomputable def T7 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R7_0)

noncomputable def C7 : Cls := ⟨1, H7, T7⟩

theorem k7 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C7 := ⟨by decide +kernel, s7_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t7_0)⟩

noncomputable def T8 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R8_0)

noncomputable def C8 : Cls := ⟨1, H8, T8⟩

theorem k8 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C8 := ⟨by decide +kernel, s8_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t8_0)⟩

noncomputable def T9 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R9_0)

noncomputable def C9 : Cls := ⟨1, H9, T9⟩

theorem k9 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C9 := ⟨by decide +kernel, s9_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t9_0)⟩

noncomputable def T10 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R10_0)

noncomputable def C10 : Cls := ⟨1, H10, T10⟩

theorem k10 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C10 := ⟨by decide +kernel, s10_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t10_0)⟩

noncomputable def T11 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R11_0)

noncomputable def C11 : Cls := ⟨1, H11, T11⟩

theorem k11 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C11 := ⟨by decide +kernel, s11_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t11_0)⟩

noncomputable def T12 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R12_0)

noncomputable def C12 : Cls := ⟨1, H12, T12⟩

theorem k12 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C12 := ⟨by decide +kernel, s12_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t12_0)⟩

noncomputable def T13 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R13_0)

noncomputable def C13 : Cls := ⟨1, H13, T13⟩

theorem k13 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C13 := ⟨by decide +kernel, s13_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t13_0)⟩

noncomputable def T14 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R14_0)

noncomputable def C14 : Cls := ⟨1, H14, T14⟩

theorem k14 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C14 := ⟨by decide +kernel, s14_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t14_0)⟩

noncomputable def T15 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R15_0)

noncomputable def C15 : Cls := ⟨1, H15, T15⟩

theorem k15 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C15 := ⟨by decide +kernel, s15_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t15_0)⟩

noncomputable def T16 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R16_0)

noncomputable def C16 : Cls := ⟨1, H16, T16⟩

theorem k16 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C16 := ⟨by decide +kernel, s16_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t16_0)⟩

noncomputable def T17 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R17_0)

noncomputable def C17 : Cls := ⟨1, H17, T17⟩

theorem k17 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C17 := ⟨by decide +kernel, s17_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t17_0)⟩

noncomputable def T18 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R18_0)

noncomputable def C18 : Cls := ⟨1, H18, T18⟩

theorem k18 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C18 := ⟨by decide +kernel, s18_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t18_0)⟩

noncomputable def T19 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R19_0)

noncomputable def C19 : Cls := ⟨1, H19, T19⟩

theorem k19 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C19 := ⟨by decide +kernel, s19_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t19_0)⟩

noncomputable def T20 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R20_0)

noncomputable def C20 : Cls := ⟨1, H20, T20⟩

theorem k20 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C20 := ⟨by decide +kernel, s20_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t20_0)⟩

noncomputable def T21 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R21_0)

noncomputable def C21 : Cls := ⟨1, H21, T21⟩

theorem k21 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C21 := ⟨by decide +kernel, s21_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t21_0)⟩

noncomputable def T22 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R22_0)

noncomputable def C22 : Cls := ⟨1, H22, T22⟩

theorem k22 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C22 := ⟨by decide +kernel, s22_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t22_0)⟩

noncomputable def T23 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R23_0)

noncomputable def C23 : Cls := ⟨1, H23, T23⟩

theorem k23 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C23 := ⟨by decide +kernel, s23_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t23_0)⟩

noncomputable def T24 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R24_0)

noncomputable def C24 : Cls := ⟨6, H24, T24⟩

theorem k24 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C24 := ⟨by decide +kernel, s24_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t24_0)⟩

noncomputable def T25 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R25_0)

noncomputable def C25 : Cls := ⟨6, H25, T25⟩

theorem k25 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C25 := ⟨by decide +kernel, s25_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t25_0)⟩

noncomputable def T26 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R26_0)

noncomputable def C26 : Cls := ⟨6, H26, T26⟩

theorem k26 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C26 := ⟨by decide +kernel, s26_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t26_0)⟩

noncomputable def T27 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R27_0)

noncomputable def C27 : Cls := ⟨6, H27, T27⟩

theorem k27 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C27 := ⟨by decide +kernel, s27_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t27_0)⟩

noncomputable def T28 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R28_0)

noncomputable def C28 : Cls := ⟨6, H28, T28⟩

theorem k28 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C28 := ⟨by decide +kernel, s28_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t28_0)⟩

noncomputable def T29 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R29_0)

noncomputable def C29 : Cls := ⟨4, H29, T29⟩

theorem k29 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C29 := ⟨by decide +kernel, s29_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t29_0)⟩

noncomputable def T30 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R30_0)

noncomputable def C30 : Cls := ⟨4, H30, T30⟩

theorem k30 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C30 := ⟨by decide +kernel, s30_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t30_0)⟩

noncomputable def T31 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R31_0)

noncomputable def C31 : Cls := ⟨4, H31, T31⟩

theorem k31 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C31 := ⟨by decide +kernel, s31_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t31_0)⟩

noncomputable def T32 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R32_0)

noncomputable def C32 : Cls := ⟨6, H32, T32⟩

theorem k32 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C32 := ⟨by decide +kernel, s32_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t32_0)⟩

noncomputable def T33 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R33_0)

noncomputable def C33 : Cls := ⟨4, H33, T33⟩

theorem k33 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C33 := ⟨by decide +kernel, s33_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t33_0)⟩

noncomputable def T34 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R34_0)

noncomputable def C34 : Cls := ⟨4, H34, T34⟩

theorem k34 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C34 := ⟨by decide +kernel, s34_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t34_0)⟩

noncomputable def T35 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R35_0)

noncomputable def C35 : Cls := ⟨4, H35, T35⟩

theorem k35 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C35 := ⟨by decide +kernel, s35_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t35_0)⟩

noncomputable def T36 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R36_0)

noncomputable def C36 : Cls := ⟨5, H36, T36⟩

theorem k36 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C36 := ⟨by decide +kernel, s36_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t36_0)⟩

noncomputable def T37 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R37_0)

noncomputable def C37 : Cls := ⟨5, H37, T37⟩

theorem k37 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C37 := ⟨by decide +kernel, s37_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t37_0)⟩

noncomputable def T38 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R38_0)

noncomputable def C38 : Cls := ⟨5, H38, T38⟩

theorem k38 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C38 := ⟨by decide +kernel, s38_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t38_0)⟩

noncomputable def T39 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R39_0)

noncomputable def C39 : Cls := ⟨5, H39, T39⟩

theorem k39 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C39 := ⟨by decide +kernel, s39_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t39_0)⟩

noncomputable def T40 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R40_0)

noncomputable def C40 : Cls := ⟨5, H40, T40⟩

theorem k40 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C40 := ⟨by decide +kernel, s40_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t40_0)⟩

noncomputable def T41 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R41_0)

noncomputable def C41 : Cls := ⟨5, H41, T41⟩

theorem k41 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C41 := ⟨by decide +kernel, s41_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t41_0)⟩

noncomputable def T42 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R42_0)

noncomputable def C42 : Cls := ⟨5, H42, T42⟩

theorem k42 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C42 := ⟨by decide +kernel, s42_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t42_0)⟩

noncomputable def T43 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R43_0)

noncomputable def C43 : Cls := ⟨5, H43, T43⟩

theorem k43 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C43 := ⟨by decide +kernel, s43_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t43_0)⟩

noncomputable def T44 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R44_0)

noncomputable def C44 : Cls := ⟨5, H44, T44⟩

theorem k44 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C44 := ⟨by decide +kernel, s44_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t44_0)⟩

noncomputable def T45 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R45_0)

noncomputable def C45 : Cls := ⟨5, H45, T45⟩

theorem k45 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C45 := ⟨by decide +kernel, s45_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t45_0)⟩

noncomputable def T46 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R46_0)

noncomputable def C46 : Cls := ⟨5, H46, T46⟩

theorem k46 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C46 := ⟨by decide +kernel, s46_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t46_0)⟩

noncomputable def T47 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R47_0)

noncomputable def C47 : Cls := ⟨5, H47, T47⟩

theorem k47 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C47 := ⟨by decide +kernel, s47_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t47_0)⟩

noncomputable def T48 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R48_0)

noncomputable def C48 : Cls := ⟨0, H48, T48⟩

theorem k48 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C48 := ⟨by decide +kernel, s48_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t48_0)⟩

noncomputable def T49 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R49_0)

noncomputable def C49 : Cls := ⟨0, H49, T49⟩

theorem k49 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C49 := ⟨by decide +kernel, s49_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t49_0)⟩

noncomputable def T50 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R50_0)

noncomputable def C50 : Cls := ⟨0, H50, T50⟩

theorem k50 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C50 := ⟨by decide +kernel, s50_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t50_0)⟩

noncomputable def T51 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R51_0)

noncomputable def C51 : Cls := ⟨0, H51, T51⟩

theorem k51 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C51 := ⟨by decide +kernel, s51_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t51_0)⟩

noncomputable def T52 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R52_0)

noncomputable def C52 : Cls := ⟨0, H52, T52⟩

theorem k52 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C52 := ⟨by decide +kernel, s52_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t52_0)⟩

noncomputable def T53 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R53_0)

noncomputable def C53 : Cls := ⟨0, H53, T53⟩

theorem k53 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C53 := ⟨by decide +kernel, s53_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t53_0)⟩

noncomputable def T54 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R54_0)

noncomputable def C54 : Cls := ⟨0, H54, T54⟩

theorem k54 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C54 := ⟨by decide +kernel, s54_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t54_0)⟩

noncomputable def T55 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R55_0)

noncomputable def C55 : Cls := ⟨0, H55, T55⟩

theorem k55 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C55 := ⟨by decide +kernel, s55_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t55_0)⟩

noncomputable def T56 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R56_0)

noncomputable def C56 : Cls := ⟨0, H56, T56⟩

theorem k56 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C56 := ⟨by decide +kernel, s56_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t56_0)⟩

noncomputable def T57 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R57_0)

noncomputable def C57 : Cls := ⟨0, H57, T57⟩

theorem k57 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C57 := ⟨by decide +kernel, s57_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t57_0)⟩

noncomputable def T58 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R58_0)

noncomputable def C58 : Cls := ⟨0, H58, T58⟩

theorem k58 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C58 := ⟨by decide +kernel, s58_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t58_0)⟩

noncomputable def T59 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R59_0)

noncomputable def C59 : Cls := ⟨0, H59, T59⟩

theorem k59 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C59 := ⟨by decide +kernel, s59_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t59_0)⟩

noncomputable def T60 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R60_0)

noncomputable def C60 : Cls := ⟨0, H60, T60⟩

theorem k60 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C60 := ⟨by decide +kernel, s60_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t60_0)⟩

noncomputable def T61 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R61_0)

noncomputable def C61 : Cls := ⟨0, H61, T61⟩

theorem k61 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C61 := ⟨by decide +kernel, s61_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t61_0)⟩

noncomputable def T62 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R62_0)

noncomputable def C62 : Cls := ⟨0, H62, T62⟩

theorem k62 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C62 := ⟨by decide +kernel, s62_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t62_0)⟩

noncomputable def T63 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R63_0)

noncomputable def C63 : Cls := ⟨0, H63, T63⟩

theorem k63 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C63 := ⟨by decide +kernel, s63_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t63_0)⟩

noncomputable def T64 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R64_0)

noncomputable def C64 : Cls := ⟨0, H64, T64⟩

theorem k64 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C64 := ⟨by decide +kernel, s64_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t64_0)⟩

noncomputable def T65 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R65_0)

noncomputable def C65 : Cls := ⟨0, H65, T65⟩

theorem k65 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C65 := ⟨by decide +kernel, s65_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t65_0)⟩

noncomputable def T66 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R66_0)

noncomputable def C66 : Cls := ⟨0, H66, T66⟩

theorem k66 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C66 := ⟨by decide +kernel, s66_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t66_0)⟩

noncomputable def T67 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R67_0)

noncomputable def C67 : Cls := ⟨0, H67, T67⟩

theorem k67 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C67 := ⟨by decide +kernel, s67_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t67_0)⟩

noncomputable def T68 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R68_0)

noncomputable def C68 : Cls := ⟨0, H68, T68⟩

theorem k68 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C68 := ⟨by decide +kernel, s68_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t68_0)⟩

noncomputable def T69 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R69_0)

noncomputable def C69 : Cls := ⟨0, H69, T69⟩

theorem k69 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C69 := ⟨by decide +kernel, s69_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t69_0)⟩

noncomputable def T70 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R70_0)

noncomputable def C70 : Cls := ⟨0, H70, T70⟩

theorem k70 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C70 := ⟨by decide +kernel, s70_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t70_0)⟩

noncomputable def T71 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R71_0)

noncomputable def C71 : Cls := ⟨0, H71, T71⟩

theorem k71 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C71 := ⟨by decide +kernel, s71_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t71_0)⟩

noncomputable def T72 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R72_0)

noncomputable def C72 : Cls := ⟨0, H72, T72⟩

theorem k72 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C72 := ⟨by decide +kernel, s72_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t72_0)⟩

noncomputable def T73 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R73_0)

noncomputable def C73 : Cls := ⟨0, H73, T73⟩

theorem k73 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C73 := ⟨by decide +kernel, s73_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t73_0)⟩

noncomputable def T74 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R74_0)

noncomputable def C74 : Cls := ⟨0, H74, T74⟩

theorem k74 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C74 := ⟨by decide +kernel, s74_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t74_0)⟩

noncomputable def T75 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R75_0)

noncomputable def C75 : Cls := ⟨0, H75, T75⟩

theorem k75 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C75 := ⟨by decide +kernel, s75_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t75_0)⟩

noncomputable def T76 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R76_0)

noncomputable def C76 : Cls := ⟨0, H76, T76⟩

theorem k76 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C76 := ⟨by decide +kernel, s76_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t76_0)⟩

noncomputable def T77 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R77_0)

noncomputable def C77 : Cls := ⟨0, H77, T77⟩

theorem k77 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C77 := ⟨by decide +kernel, s77_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t77_0)⟩

noncomputable def T78 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R78_0)

noncomputable def C78 : Cls := ⟨0, H78, T78⟩

theorem k78 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C78 := ⟨by decide +kernel, s78_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t78_0)⟩

noncomputable def T79 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R79_0)

noncomputable def C79 : Cls := ⟨0, H79, T79⟩

theorem k79 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C79 := ⟨by decide +kernel, s79_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t79_0)⟩

noncomputable def T80 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R80_0)

noncomputable def C80 : Cls := ⟨0, H80, T80⟩

theorem k80 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C80 := ⟨by decide +kernel, s80_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t80_0)⟩

noncomputable def T81 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R81_0)

noncomputable def C81 : Cls := ⟨0, H81, T81⟩

theorem k81 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C81 := ⟨by decide +kernel, s81_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t81_0)⟩

noncomputable def T82 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R82_0)

noncomputable def C82 : Cls := ⟨0, H82, T82⟩

theorem k82 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C82 := ⟨by decide +kernel, s82_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t82_0)⟩

noncomputable def T83 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R83_0)

noncomputable def C83 : Cls := ⟨0, H83, T83⟩

theorem k83 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C83 := ⟨by decide +kernel, s83_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t83_0)⟩

noncomputable def T84 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R84_0)

noncomputable def C84 : Cls := ⟨2, H84, T84⟩

theorem k84 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C84 := ⟨by decide +kernel, s84_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t84_0)⟩

noncomputable def T85 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R85_0)

noncomputable def C85 : Cls := ⟨2, H85, T85⟩

theorem k85 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C85 := ⟨by decide +kernel, s85_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t85_0)⟩

noncomputable def T86 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R86_0)

noncomputable def C86 : Cls := ⟨2, H86, T86⟩

theorem k86 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C86 := ⟨by decide +kernel, s86_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t86_0)⟩

noncomputable def T87 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R87_0)

noncomputable def C87 : Cls := ⟨2, H87, T87⟩

theorem k87 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C87 := ⟨by decide +kernel, s87_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t87_0)⟩

noncomputable def T88 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R88_0)

noncomputable def C88 : Cls := ⟨2, H88, T88⟩

theorem k88 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C88 := ⟨by decide +kernel, s88_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t88_0)⟩

noncomputable def T89 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R89_0)

noncomputable def C89 : Cls := ⟨2, H89, T89⟩

theorem k89 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C89 := ⟨by decide +kernel, s89_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t89_0)⟩

noncomputable def T90 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R90_0)

noncomputable def C90 : Cls := ⟨2, H90, T90⟩

theorem k90 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C90 := ⟨by decide +kernel, s90_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t90_0)⟩

noncomputable def T91 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R91_0)

noncomputable def C91 : Cls := ⟨2, H91, T91⟩

theorem k91 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C91 := ⟨by decide +kernel, s91_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t91_0)⟩

noncomputable def T92 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R92_0)

noncomputable def C92 : Cls := ⟨2, H92, T92⟩

theorem k92 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C92 := ⟨by decide +kernel, s92_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t92_0)⟩

noncomputable def T93 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R93_0)

noncomputable def C93 : Cls := ⟨2, H93, T93⟩

theorem k93 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C93 := ⟨by decide +kernel, s93_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t93_0)⟩

noncomputable def T94 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R94_0)

noncomputable def C94 : Cls := ⟨2, H94, T94⟩

theorem k94 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C94 := ⟨by decide +kernel, s94_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t94_0)⟩

noncomputable def T95 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R95_0)

noncomputable def C95 : Cls := ⟨2, H95, T95⟩

theorem k95 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C95 := ⟨by decide +kernel, s95_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t95_0)⟩

noncomputable def T96 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R96_0)

noncomputable def C96 : Cls := ⟨2, H96, T96⟩

theorem k96 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C96 := ⟨by decide +kernel, s96_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t96_0)⟩

noncomputable def T97 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R97_0)

noncomputable def C97 : Cls := ⟨2, H97, T97⟩

theorem k97 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C97 := ⟨by decide +kernel, s97_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t97_0)⟩

noncomputable def T98 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R98_0)

noncomputable def C98 : Cls := ⟨2, H98, T98⟩

theorem k98 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C98 := ⟨by decide +kernel, s98_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t98_0)⟩

noncomputable def T99 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R99_0)

noncomputable def C99 : Cls := ⟨2, H99, T99⟩

theorem k99 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C99 := ⟨by decide +kernel, s99_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t99_0)⟩

noncomputable def T100 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R100_0)

noncomputable def C100 : Cls := ⟨2, H100, T100⟩

theorem k100 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C100 := ⟨by decide +kernel, s100_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t100_0)⟩

noncomputable def T101 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R101_0)

noncomputable def C101 : Cls := ⟨2, H101, T101⟩

theorem k101 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C101 := ⟨by decide +kernel, s101_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t101_0)⟩

noncomputable def T102 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R102_0)

noncomputable def C102 : Cls := ⟨2, H102, T102⟩

theorem k102 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C102 := ⟨by decide +kernel, s102_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t102_0)⟩

noncomputable def T103 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R103_0)

noncomputable def C103 : Cls := ⟨2, H103, T103⟩

theorem k103 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C103 := ⟨by decide +kernel, s103_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t103_0)⟩

noncomputable def T104 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R104_0)

noncomputable def C104 : Cls := ⟨2, H104, T104⟩

theorem k104 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C104 := ⟨by decide +kernel, s104_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t104_0)⟩

noncomputable def T105 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R105_0)

noncomputable def C105 : Cls := ⟨2, H105, T105⟩

theorem k105 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C105 := ⟨by decide +kernel, s105_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t105_0)⟩

noncomputable def T106 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R106_0)

noncomputable def C106 : Cls := ⟨2, H106, T106⟩

theorem k106 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C106 := ⟨by decide +kernel, s106_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t106_0)⟩

noncomputable def T107 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R107_0)

noncomputable def C107 : Cls := ⟨2, H107, T107⟩

theorem k107 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C107 := ⟨by decide +kernel, s107_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t107_0)⟩

noncomputable def T108 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R108_0)

noncomputable def C108 : Cls := ⟨3, H108, T108⟩

theorem k108 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C108 := ⟨by decide +kernel, s108_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t108_0)⟩

noncomputable def T109 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R109_0)

noncomputable def C109 : Cls := ⟨3, H109, T109⟩

theorem k109 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C109 := ⟨by decide +kernel, s109_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t109_0)⟩

noncomputable def T110 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R110_0)

noncomputable def C110 : Cls := ⟨3, H110, T110⟩

theorem k110 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C110 := ⟨by decide +kernel, s110_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t110_0)⟩

noncomputable def T111 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R111_0)

noncomputable def C111 : Cls := ⟨3, H111, T111⟩

theorem k111 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C111 := ⟨by decide +kernel, s111_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t111_0)⟩

noncomputable def T112 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R112_0)

noncomputable def C112 : Cls := ⟨3, H112, T112⟩

theorem k112 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C112 := ⟨by decide +kernel, s112_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t112_0)⟩

noncomputable def T113 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R113_0)

noncomputable def C113 : Cls := ⟨3, H113, T113⟩

theorem k113 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C113 := ⟨by decide +kernel, s113_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t113_0)⟩

noncomputable def T114 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R114_0)

noncomputable def C114 : Cls := ⟨3, H114, T114⟩

theorem k114 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C114 := ⟨by decide +kernel, s114_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t114_0)⟩

noncomputable def T115 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R115_0)

noncomputable def C115 : Cls := ⟨3, H115, T115⟩

theorem k115 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C115 := ⟨by decide +kernel, s115_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t115_0)⟩

noncomputable def T116 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R116_0)

noncomputable def C116 : Cls := ⟨3, H116, T116⟩

theorem k116 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C116 := ⟨by decide +kernel, s116_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t116_0)⟩

noncomputable def T117 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R117_0)

noncomputable def C117 : Cls := ⟨3, H117, T117⟩

theorem k117 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C117 := ⟨by decide +kernel, s117_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t117_0)⟩

noncomputable def T118 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R118_0)

noncomputable def C118 : Cls := ⟨3, H118, T118⟩

theorem k118 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C118 := ⟨by decide +kernel, s118_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t118_0)⟩

noncomputable def T119 : MT := (.leaf [(Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1077063998383325184)), (Int.ofNat (nat_lit 0))] [(nat_lit 9007199254740992), (nat_lit 140737488355328), (nat_lit 216172782113783808)] R119_0)

noncomputable def C119 : Cls := ⟨3, H119, T119⟩

theorem k119 : ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD C119 := ⟨by decide +kernel, s119_0, (QMM1.KTCoreQMMA14d6ZLEqV1.tube_trans t119_0)⟩

noncomputable def CL : List Cls := [C0, C1, C2, C3, C4, C5, C6, C7, C8, C9, C10, C11, C12, C13, C14, C15, C16, C17, C18, C19, C20, C21, C22, C23, C24, C25, C26, C27, C28, C29, C30, C31, C32, C33, C34, C35, C36, C37, C38, C39, C40, C41, C42, C43, C44, C45, C46, C47, C48, C49, C50, C51, C52, C53, C54, C55, C56, C57, C58, C59, C60, C61, C62, C63, C64, C65, C66, C67, C68, C69, C70, C71, C72, C73, C74, C75, C76, C77, C78, C79, C80, C81, C82, C83, C84, C85, C86, C87, C88, C89, C90, C91, C92, C93, C94, C95, C96, C97, C98, C99, C100, C101, C102, C103, C104, C105, C106, C107, C108, C109, C110, C111, C112, C113, C114, C115, C116, C117, C118, C119]

theorem all_ok : AllC (ClsChk QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2 CS HS RW UQD) CL :=
  ⟨k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, k21, k22, k23, k24, k25, k26, k27, k28, k29, k30, k31, k32, k33, k34, k35, k36, k37, k38, k39, k40, k41, k42, k43, k44, k45, k46, k47, k48, k49, k50, k51, k52, k53, k54, k55, k56, k57, k58, k59, k60, k61, k62, k63, k64, k65, k66, k67, k68, k69, k70, k71, k72, k73, k74, k75, k76, k77, k78, k79, k80, k81, k82, k83, k84, k85, k86, k87, k88, k89, k90, k91, k92, k93, k94, k95, k96, k97, k98, k99, k100, k101, k102, k103, k104, k105, k106, k107, k108, k109, k110, k111, k112, k113, k114, k115, k116, k117, k118, k119, trivial⟩

theorem pairs_ok : triB (pairB QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2.gidT QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2.ncT QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2.xdT) (CL.map (fun c => (c.k, c.H))) RS = true := by decide +kernel

theorem hr_ok : RW ≤ (decTube LAY_n3d6s184 RU).rad.getD 0 0 := by decide +kernel

theorem hH_ok : CL.all (fun c => Nat.blt 0 c.H.length && Nat.blt 0 (QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su.toLeafTabRF2.ncT c.k)) = true := by decide +kernel

/-- the leaf: 120 classes on the box `(CS, HS)` as a regular family without the order `m2 <= m3` -/
noncomputable def G := famMRW QMM1.NPG.TabQMMA14d6ZL.tab_n3d6su uok hr_ok CL all_ok RS pairs_ok

theorem G_K : G.F.K = 120 := rfl

/-- all classes are there: the complete piece -/
noncomputable def piece : RGK1.D3G.PieceC (D3ASM1.Core.LeadCoreSU 1) := G.piece (by rw [G_K])

/-- the ordinary piece type of the covers, the owner step and the router (NP-G MM: m2 < m3) -/
noncomputable def pieceS : RGK1.D3G.PieceC (CHTail.LC.LeadCoreS 1) := G.F.piece (by rw [G_K])

end NSF1M.MA14cn2ecd8b21

#print axioms NSF1M.MA14cn2ecd8b21.G
#print axioms NSF1M.MA14cn2ecd8b21.G_K
#print axioms NSF1M.MA14cn2ecd8b21.hH_ok
#print axioms NSF1M.MA14cn2ecd8b21.piece
#print axioms NSF1M.MA14cn2ecd8b21.pieceS
