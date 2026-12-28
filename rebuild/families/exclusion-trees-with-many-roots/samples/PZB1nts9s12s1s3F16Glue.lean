/- PZB1nts9s12s1s3F16: from its 97 checks (97 portions) to the statement about the box
   of every tree. -/
import NSVGGZk1DFB_k19
import PZB1nts9s12s1s3F16

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.PZB1nts9s12s1s3F16

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.HLQPack
open Smale6AllMasses.CaseIpB2.NSDFormGb
open Smale6AllMasses.CaseIpB2.NSVGZ

def OK (B : Box) (A : Nat) : Prop :=
  forall (Dom : NSDFormPoint -> Prop) (W0 : Real) (Reg : NSDFormPoint -> Prop) (H : Smale6AllMasses.CaseIpB2.NSVGZ.RL.RegHB2MA Dom W0 Reg), forall e, Nat.testBit A e = true -> KillOKGZ Dom W0 1 Reg B

theorem ok_of (B : Box) (A : Nat) (t : NSTree) (L : List (Prod Box Nat))
    (hc : tcK B A t = (true, L)) (hL : forall x, x ∈ L -> OK x.1 x.2) : OK B A :=
  fun Dom W0 Reg H => Smale6AllMasses.CaseIpB2.NSVGZ.GXk1DFBk19.treeCheckG_sound Dom W0 Reg H 0 B A t L hc (fun x hx => hL x hx Dom W0 Reg H)

theorem allK : forall k, k < NCH -> okAt k = true := fun k hk =>
  (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 0 1 ch_0
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 1 1 ch_1
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 2 1 ch_2
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 3 1 ch_3
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 4 1 ch_4
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 5 1 ch_5
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 6 1 ch_6
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 7 1 ch_7
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 8 1 ch_8
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 9 1 ch_9
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 10 1 ch_10
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 11 1 ch_11
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 12 1 ch_12
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 13 1 ch_13
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 14 1 ch_14
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 15 1 ch_15
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 16 1 ch_16
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 17 1 ch_17
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 18 1 ch_18
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 19 1 ch_19
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 20 1 ch_20
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 21 1 ch_21
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 22 1 ch_22
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 23 1 ch_23
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 24 1 ch_24
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 25 1 ch_25
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 26 1 ch_26
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 27 1 ch_27
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 28 1 ch_28
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 29 1 ch_29
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 30 1 ch_30
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 31 1 ch_31
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 32 1 ch_32
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 33 1 ch_33
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 34 1 ch_34
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 35 1 ch_35
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 36 1 ch_36
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 37 1 ch_37
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 38 1 ch_38
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 39 1 ch_39
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 40 1 ch_40
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 41 1 ch_41
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 42 1 ch_42
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 43 1 ch_43
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 44 1 ch_44
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 45 1 ch_45
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 46 1 ch_46
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 47 1 ch_47
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 48 1 ch_48
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 49 1 ch_49
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 50 1 ch_50
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 51 1 ch_51
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 52 1 ch_52
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 53 1 ch_53
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 54 1 ch_54
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 55 1 ch_55
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 56 1 ch_56
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 57 1 ch_57
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 58 1 ch_58
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 59 1 ch_59
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 60 1 ch_60
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 61 1 ch_61
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 62 1 ch_62
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 63 1 ch_63
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 64 1 ch_64
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 65 1 ch_65
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 66 1 ch_66
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 67 1 ch_67
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 68 1 ch_68
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 69 1 ch_69
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 70 1 ch_70
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 71 1 ch_71
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 72 1 ch_72
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 73 1 ch_73
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 74 1 ch_74
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 75 1 ch_75
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 76 1 ch_76
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 77 1 ch_77
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 78 1 ch_78
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 79 1 ch_79
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 80 1 ch_80
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 81 1 ch_81
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 82 1 ch_82
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 83 1 ch_83
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 84 1 ch_84
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 85 1 ch_85
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 86 1 ch_86
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 87 1 ch_87
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 88 1 ch_88
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 89 1 ch_89
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 90 1 ch_90
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 91 1 ch_91
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 92 1 ch_92
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 93 1 ch_93
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 94 1 ch_94
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 95 1 ch_95
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 97) 96 1 ch_96
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_nil (okAt := okAt) 97)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) k (Nat.zero_le k) (Nat.lt_of_lt_of_le hk (by decide))

theorem allR : forall i, i < NR -> okRoot i = true := fun i hi =>
  (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_cons (T := 64) 0 64 rr_0
    (Smale6AllMasses.CaseIpB2.NSO2.SlabK.ranges_nil (okAt := okRoot) 64)) i (Nat.zero_le i) (Nat.lt_of_lt_of_le hi (by decide))

theorem rootsOK_PZB1nts9s12s1s3F16 (Dom : NSDFormPoint -> Prop) (W0 : Real) (Reg : NSDFormPoint -> Prop) (H : Smale6AllMasses.CaseIpB2.NSVGZ.RL.RegHB2MA Dom W0 Reg) :
    forall i, i < NR -> KillOKGZ Dom W0 1 Reg (rootBoxR i) := fun i hi =>
  have ok_c0 : OK (rootBoxR i) 255 := Smale6AllMasses.CaseIpB2.NSO2.SlabK.roots_ok tcK boxK aK treeK kidsK rK rootBoxR NCH NR OK ok_of allK allR i hi
  ok_c0 Dom W0 Reg H 0 (by decide)

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.PZB1nts9s12s1s3F16

#print axioms Smale6AllMasses.CaseIpB2.NSO2.SlabCert.PZB1nts9s12s1s3F16.rootsOK_PZB1nts9s12s1s3F16
