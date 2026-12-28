import GrpData_Fm27p15_0_m6_x0
import GrpData_Fm27p15_0_m6_x1
import GrpData_Fm27p15_0_m6_x2
import GrpData_Fm27p15_0_m6_x3
import GrpData_Fm27p15_0_m6_x4

set_option autoImplicit false
set_option maxRecDepth 200000

/-! The block of the 12 classes near T* of box -27+15 root 0: separation, the block and its facts. -/

namespace GrpD_Fm27p15_0_m6

open PTM PTMGb1 PTMF3Leaf MmGroup1 MmGroup1.S3 MmInt1.E MmDisc1.G MmDisc1.KS

noncomputable section

noncomputable def C : EndC := ⟨t, [g0.t, g1.t, g2.t, g3.t, g4.t, g5.t, g6.t, g7.t, g8.t, g9.t],
  [mv0, mv1, mv2, mv3, mv4, mv5, mv6, mv7, mv8, mv9],
  [⟨0, 1, 6, false, (nat_lit 2171607626939755383)⟩,
  ⟨0, 1, 4, true, (nat_lit 1108935018502677741)⟩,
  ⟨0, 2, 2, false, (nat_lit 2086008643358084101)⟩,
  ⟨0, 2, 6, true, (nat_lit 2861596995729183452)⟩,
  ⟨1, 2, 6, false, (nat_lit 2867571927093582380)⟩,
  ⟨1, 2, 2, true, (nat_lit 2049541239806468164)⟩,
  ⟨0, 3, 6, false, (nat_lit 2881754558957307978)⟩,
  ⟨0, 3, 2, true, (nat_lit 2130012725830062855)⟩,
  ⟨1, 3, 2, false, (nat_lit 2093552988132987164)⟩,
  ⟨1, 3, 6, true, (nat_lit 2887729349905523752)⟩,
  ⟨2, 3, 6, false, (nat_lit 3574601451716427314)⟩,
  ⟨2, 3, 4, true, (nat_lit 1284798625875822123)⟩,
  ⟨0, 4, 6, false, (nat_lit 5436710845969551518)⟩,
  ⟨0, 4, 6, true, (nat_lit 3350608433019731014)⟩,
  ⟨1, 4, 6, false, (nat_lit 3345209326121817068)⟩,
  ⟨1, 4, 6, true, (nat_lit 5442371066553848818)⟩,
  ⟨2, 4, 6, false, (nat_lit 6097261010587861997)⟩,
  ⟨2, 4, 6, true, (nat_lit 2744413188873032763)⟩,
  ⟨3, 4, 6, false, (nat_lit 2745111295614482138)⟩,
  ⟨3, 4, 6, true, (nat_lit 6108716945831138899)⟩,
  ⟨0, 5, 6, false, (nat_lit 3704617852024883537)⟩,
  ⟨0, 5, 6, true, (nat_lit 5881699462276498302)⟩,
  ⟨1, 5, 6, false, (nat_lit 5887215838083502652)⟩,
  ⟨1, 5, 6, true, (nat_lit 3699201973651008849)⟩,
  ⟨2, 5, 6, false, (nat_lit 3038770555774670324)⟩,
  ⟨2, 5, 6, true, (nat_lit 6554782168819939061)⟩,
  ⟨3, 5, 6, false, (nat_lit 6584751930695332813)⟩,
  ⟨3, 5, 6, true, (nat_lit 3002423585150334647)⟩,
  ⟨4, 5, 6, false, (nat_lit 8971922780469107221)⟩,
  ⟨4, 5, 6, true, (nat_lit 2119079812160152711)⟩,
  ⟨0, 6, 6, false, (nat_lit 5201221735160564990)⟩,
  ⟨0, 6, 6, true, (nat_lit 3764697997133953533)⟩,
  ⟨1, 6, 6, false, (nat_lit 3761548716718171128)⟩,
  ⟨1, 6, 6, true, (nat_lit 5205837995729411059)⟩,
  ⟨2, 6, 6, false, (nat_lit 5719845236952606811)⟩,
  ⟨2, 6, 6, true, (nat_lit 3511256368885291940)⟩,
  ⟨3, 6, 6, false, (nat_lit 3541731078363021532)⟩,
  ⟨3, 6, 6, true, (nat_lit 5713196836997865109)⟩,
  ⟨4, 6, 6, false, (nat_lit 2272696931249097958)⟩,
  ⟨4, 6, 6, true, (nat_lit 8464105620251520042)⟩,
  ⟨5, 6, 6, false, (nat_lit 8069105272221764375)⟩,
  ⟨5, 6, 6, true, (nat_lit 4375177617379450099)⟩,
  ⟨0, 7, 6, false, (nat_lit 4312630015038641346)⟩,
  ⟨0, 7, 6, true, (nat_lit 4784744814902862511)⟩,
  ⟨1, 7, 6, false, (nat_lit 4787461697090911273)⟩,
  ⟨1, 7, 6, true, (nat_lit 4312306959444492844)⟩,
  ⟨2, 7, 6, false, (nat_lit 4432257909198373896)⟩,
  ⟨2, 7, 6, true, (nat_lit 5070195977193030926)⟩,
  ⟨3, 7, 6, false, (nat_lit 5047046769027655576)⟩,
  ⟨3, 7, 6, true, (nat_lit 4475925833305990530)⟩,
  ⟨4, 7, 6, false, (nat_lit 7546540486629808109)⟩,
  ⟨4, 7, 6, true, (nat_lit 4337844444362080424)⟩,
  ⟨5, 7, 6, false, (nat_lit 6196565782141006686)⟩,
  ⟨5, 7, 6, true, (nat_lit 6619070137642396186)⟩,
  ⟨6, 7, 6, false, (nat_lit 8540655158105920964)⟩,
  ⟨6, 7, 6, true, (nat_lit 2201919395476457853)⟩,
  ⟨0, 8, 6, false, (nat_lit 3668217790996475180)⟩,
  ⟨0, 8, 6, true, (nat_lit 5235680880238400077)⟩,
  ⟨1, 8, 6, false, (nat_lit 5240252982094612898)⟩,
  ⟨1, 8, 6, true, (nat_lit 3665024907821656293)⟩,
  ⟨2, 8, 6, false, (nat_lit 3288638117050926622)⟩,
  ⟨2, 8, 6, true, (nat_lit 5814997942200808353)⟩,
  ⟨3, 8, 6, false, (nat_lit 5860176398798761022)⟩,
  ⟨3, 8, 6, true, (nat_lit 3237362221744637720)⟩,
  ⟨4, 8, 6, false, (nat_lit 7659301550385651302)⟩,
  ⟨4, 8, 6, true, (nat_lit 4468553886641428035)⟩,
  ⟨5, 8, 6, false, (nat_lit 2693781927782929392)⟩,
  ⟨5, 8, 6, true, (nat_lit 8740549283914305055)⟩,
  ⟨6, 8, 6, false, (nat_lit 6286747351414570009)⟩,
  ⟨6, 8, 6, true, (nat_lit 6387493093978944242)⟩,
  ⟨7, 8, 6, false, (nat_lit 7657035592319244908)⟩,
  ⟨7, 8, 6, true, (nat_lit 4390626135465295187)⟩,
  ⟨0, 9, 6, false, (nat_lit 4916005037666772954)⟩,
  ⟨0, 9, 6, true, (nat_lit 4105532918983536823)⟩,
  ⟨1, 9, 6, false, (nat_lit 4104580119973641754)⟩,
  ⟨1, 9, 6, true, (nat_lit 4919191886112397046)⟩,
  ⟨2, 9, 6, false, (nat_lit 5343205774594614564)⟩,
  ⟨2, 9, 6, true, (nat_lit 4023397963441354628)⟩,
  ⟨3, 9, 6, false, (nat_lit 3977314334682633448)⟩,
  ⟨3, 9, 6, true, (nat_lit 5393197630884843011)⟩,
  ⟨4, 9, 6, false, (nat_lit 5865504656816380859)⟩,
  ⟨4, 9, 6, true, (nat_lit 6508571894858561497)⟩,
  ⟨5, 9, 6, false, (nat_lit 7951294739851021315)⟩,
  ⟨5, 9, 6, true, (nat_lit 4375629757315117603)⟩,
  ⟨6, 9, 6, false, (nat_lit 7542344904470566822)⟩,
  ⟨6, 9, 6, true, (nat_lit 4850792340026323281)⟩,
  ⟨7, 9, 6, false, (nat_lit 2746074686446150193)⟩,
  ⟨7, 9, 6, true, (nat_lit 8474370459618291760)⟩,
  ⟨8, 9, 6, false, (nat_lit 8594178062695975606)⟩,
  ⟨8, 9, 6, true, (nat_lit 1764571704024759477)⟩,
  ⟨0, 0, 6, true, (nat_lit 2165623780359930490)⟩,
  ⟨1, 1, 6, true, (nat_lit 2177591476427708761)⟩,
  ⟨2, 2, 6, true, (nat_lit 3550348259585372177)⟩,
  ⟨3, 3, 6, true, (nat_lit 3595718181640597134)⟩,
  ⟨4, 4, 6, true, (nat_lit 8767326444924092802)⟩,
  ⟨5, 5, 6, true, (nat_lit 9581896926823197204)⟩,
  ⟨6, 6, 6, true, (nat_lit 8827304241034070471)⟩,
  ⟨7, 7, 6, true, (nat_lit 8855185001520062275)⟩,
  ⟨8, 8, 6, true, (nat_lit 8785156123352041200)⟩,
  ⟨9, 9, 6, true, (nat_lit 8810421267952065718)⟩],
  Mq, r15⟩

noncomputable def GC : GrpC3 := ⟨false, C, [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9]⟩

theorem sep_ok : sepOK LAY6 C.xs C.S = true := by decide +kernel

theorem GC_ok : OKG3 GC where
  xs := rfl
  hq := by decide
  dT := by decide
  kap := by decide +kernel
  kaph := Or.inr (by decide +kernel)
  mv := rfl
  cls := by
    intro i hi
    have hi' : i < 10 := hi
    interval_cases i
    · exact x0_ok
    · exact x1_ok
    · exact x2_ok
    · exact x3_ok
    · exact x4_ok
    · exact x5_ok
    · exact x6_ok
    · exact x7_ok
    · exact x8_ok
    · exact x9_ok
  sep := sep_ok

/-- the block of the cell -/
noncomputable def E : Blk := ofG3 GC

theorem E_ok : E.OK := ofG3_ok GC_ok

end

end GrpD_Fm27p15_0_m6

#print axioms GrpD_Fm27p15_0_m6.E_ok

