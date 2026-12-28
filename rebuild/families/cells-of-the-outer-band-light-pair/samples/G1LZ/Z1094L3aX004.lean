import G1LZ.Z1094L3ac00
import G1LZ.Z1094L3ac01
import G1LZ.Z1094L3ac02
import G1LZ.Z1094L3ac03
import G1LZ.Z1094L3ac04
import G1LZ.Z1094L3ac05
import G1LZ.Z1094L3ac06
import G1LZ.Z1094L3ac07
import G1LZ.Z1094L3ac08
import G1LZ.Z1094L3ac09
import G1LZ.Z1094L3ac10
import G1LZ.Z1094L3ac11
import G1LZ.Z1094L3ac12
import G1LZ.Z1094L3ac13
import G1LZ.Z1094L3ac14
import G1LZ.Z1094L3ac15
import G1LZ.Z1094L3ac16
import G1LZ.Z1094L3ac17
import G1LZ.Z1094L3ac18
import G1LZ.Z1094L3ac19
import G1LZ.Z1094L3ac20
import G1LZ.Z1094L3ac21
import G1LZ.Z1094L3ac22
import G1LZ.Z1094L3ac23
import G1LZ.Z1094L3ac24
import G1LZ.Z1094L3ac25
import G1LZ.Z1094L3ac26

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! # G1LZ.Z1094L3aX004 (c13FamG1, lf/py/split_top_v1.py): subtree 4 of 24 of the tree of G1LZ.Z1094L3a (10 leaves): its check, leaf conditions and kill.  Standard axioms only. -/

namespace G1LZ.Z1094L3a

open MixHoTM.V0 MixHoTM.Sem MixTM5 MixTMS MixTMKitsW192 PK2 NKTube.DC10 GBC127A1.TP PLT1PBox JR4K.BIG JR4K.BIG.TG JR4K.BIG.PC UEF LFAM

noncomputable def S004 : BT Lf := (.cut 0 4611686018427387904 true (4611686018427387904, 36028797018963968, 11529215046068469760) (.cut 0 3278620528725721088 true (3278620528725721088, 36028797018963968, 11529215046068469760) (.cut 0 1945555039024054272 true (1945555039024054272, 36028797018963968, 11529215046068469760) (.sep 1 2305843009213693952 (.leaf C261.L) .out) (.cut 2 13835058055282163712 true (2612087783874887680, 36028797018963968, 13835058055282163712) (.sep 1 2305843009213693952 (.leaf C4.L) .out) (.sep 1 2305843009213693952 (.leaf C6.L) .out))) (.cut 2 13835058055282163712 true (3778520087363846144, 2251799813685248, 13835058055282163712) (.sep 1 2305843009213693952 (.leaf C5.L) .out) (.cut 0 3945153273576554496 true (3945153273576554496, 36028797018963968, 16140901064495857664) (.sep 1 2305843009213693952 (.leaf C7.L) .out) (.sep 1 2305843009213693952 (.leaf C8.L) .out)))) (.sep 1 1152921504606846976 (.cut 0 5764607523034234880 true (5764607523034234880, 36028797018963968, 11529215046068469760) (.cut 2 13835058055282163712 true (5620492334958379008, 36028797018963968, 13835058055282163712) (.leaf C40.L) (.leaf C43.L)) (.cut 2 13835058055282163712 true (6629298651489370112, 36028797018963968, 13835058055282163712) (.leaf C41.L) (.leaf C44.L))) .out))

theorem S004_chk : chk (GFD (LFAM.mkL3a LFAM.HBD1)) S004 ⟨(1873497444986126336, 0, 9223372036854775808), (6917529027641081856, 6917529027641081856, 18446744073709551616)⟩ = true := by decide +kernel

theorem S004_ok : OkT (GFD (LFAM.mkL3a LFAM.HBD1)) S004 := (And.intro (And.intro (And.intro (And.intro C261.ok True.intro) (And.intro (And.intro C4.ok True.intro) (And.intro C6.ok True.intro))) (And.intro (And.intro C5.ok True.intro) (And.intro (And.intro C7.ok True.intro) (And.intro C8.ok True.intro)))) (And.intro (And.intro (And.intro C40.ok C43.ok) (And.intro C41.ok C44.ok)) True.intro))

theorem S004_kill : AllZ (killedP (LFAM.mkL3a LFAM.HBD1) T1P) S004 := (And.intro (And.intro (And.intro (And.intro C261.kill True.intro) (And.intro (And.intro C4.kill True.intro) (And.intro C6.kill True.intro))) (And.intro (And.intro C5.kill True.intro) (And.intro (And.intro C7.kill True.intro) (And.intro C8.kill True.intro)))) (And.intro (And.intro (And.intro C40.kill C43.kill) (And.intro C41.kill C44.kill)) True.intro))

end G1LZ.Z1094L3a

#print axioms G1LZ.Z1094L3a.S004_chk
#print axioms G1LZ.Z1094L3a.S004_kill
