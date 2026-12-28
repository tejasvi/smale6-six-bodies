import FPK.PackV1
import PMH1T0K.KJ
import W0AB.T0K.R793L20

set_option autoImplicit false
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! kills of certificates of the fold row 793, which begins at t = 0 (pmHoles1 t0print_v2.py, 2026-12-24; INPUT 3, hD): data of the certificates from the modules of the row, printed polynomials packed, one theorem a certificate -/

namespace PMH1T0K.F.R793.M15

open MixTM5 MixTMS MixTMKits5 HDP1.KL2 FPK PMH1T0K

noncomputable def p0 : List CP := [cp 0x7ffffffffffff95000007ffffffffffeede000008000000000102520000080000000006eb65000007ffffffffee9c580000080000000000000c000007ffffffffffff86000007fffffffffff18d00000800000000000fb4000008000000000000000000080000000000000700000800000000000007000008000000000000000000080000000000000000000800000000000000000007ffffffffff46fa00000800000000064f8500000800000000e031ac000007ffffffff267d2d000008000000000000a6000007ffffffffff0fd1000007ffffffffff8bf900000800000000000031000008000000000000b900000800000000000000000007ffffffffd2a2da00000800000017e9e2e700000800000012507871000007ffffffffeab553000007ffffffffafe21000000800000000002e9d0000080000024fa79b45000008000030c829946c000007ffffffe87fb9ae000007fff0fcf0fce50c00000 0x7ffffffffffff94000008000000000010f00000080000000001054f000007fffffffff928da000007ffffffffee6913000007fffffffffffffc000007fffffffffffe8f000008000000000004cb000008000000000030c90000080000000000000000000800000000000001000007ffffffffffffdd000008000000000000000000080000000000000000000800000000000000000008000000000034f600000800000000160c4c000007ffffffffbfd4c2000007fffffffd081dfd000007fffffffffff416000007fffffffffff8650000080000000004b90100000800000000000006000007fffffffffffe2100000800000000000000000008000000012d07ba000008000000039ab9fe000007ffffff866b953c000007fffffffff604e900000800000000ce3623000007ffffffffffcc37000008000004cc18a314000007ffffe87fa18869000007ffffffefb87d2b000008000e7746c01a2700000 75009946196 49763359099, cp 0x800000000000000000008000000000000010000080000000000000f000007ffffffffffffba000007fffffffffffefa000008000000000000000000080000000000001f000007ffffffffffff99000007fffffffffffbf300000800000000000000000007ffffffffffffff00000800000000000005000008000000000000000000080000000000000000000800000000000000000008000000000000040000080000000000011a000007fffffffffffc5f000007ffffffffffdb7700000800000000000161000007fffffffffff9d3000007ffffffffff78d2000007fffffffffffff5000008000000000000650000080000000000000000000800000000000c6f000007ffffffffffc89d000007fffffffffb3de0000007ffffffffff4668000007ffffffffeeb34300000800000000000b29000007fffffffff97d1a000007ffffffff642d72000007fffffffe93f5d3000007fffffff3301ced00000 0x80000000000000000000800000000000001000007fffffffffffff5000007ffffffffffff98000008000000000000a200000800000000000001000007fffffffffffff4000007fffffffffffec80000080000000000011200000800000000000000000008000000000000010000080000000000000300000800000000000000000008000000000000000000080000000000000000000800000000000009000007ffffffffffff91000007fffffffffff504000008000000000009a2000007ffffffffffff8d000007ffffffffffe4ae000008000000000010420000080000000000000d0000080000000000007200000800000000000000000007fffffffffffbf5000007ffffffffff09c80000080000000000913d000007fffffffffe523f0000080000000000a9ae00000800000000000956000007fffffffff0dfef0000080000000005d2e4000008000000027a31e90000080000001648cc5f00000 67404811 60039603, cp 0x800000000000000000007ffffffffffffff0000080000000000000c00000800000000000053000007ffffffffffff2f000007ffffffffffffff000008000000000000080000080000000000012a000007fffffffffffede00000800000000000000000007ffffffffffffff000007fffffffffffffe000008000000000000000000080000000000000000000800000000000000000007fffffffffffff70000080000000000004c00000800000000000a82000007fffffffffff5ca000007ffffffffffffc400000800000000001fda0000080000000000184a000007fffffffffffff5000007ffffffffffff8500000800000000000000000007fffffffffffde100000800000000011f020000080000000000db490000080000000003151e000008000000000905fb000007ffffffffffea53000008000000001bc17200000800000000515cc9000007ffffffffc37fdd000008000ffffde65a9e00000 0x800000000000000000008000000000000010000080000000000000c000007ffffffffffffae000007ffffffffffff2d000008000000000000000000080000000000001d000007ffffffffffffaa000007fffffffffffc0d0000080000000000000000000800000000000000000008000000000000060000080000000000000000000800000000000000000008000000000000000000080000000000000200000800000000000109000007fffffffffffcfd000007ffffffffffdc6100000800000000000191000008000000000004c7000007ffffffffff5e11000007fffffffffffff40000080000000000005f0000080000000000000000000800000000000e1d00000800000000002b22000007fffffffffa4cd10000080000000000e327000007ffffffffe0a7380000080000000000046300000800000000080052000007fffffffee5c2c2000007fffffff9b8db9e000007ffffffc77e556400000 58214198 57454099, cp 0x800000000000022000007fffffffffff72e000007ffffffffffad0d0000080000000003900a000008000000000595660000080000000000000300000800000000000096000007fffffffffffcc9000007ffffffffffebeb000008000000000000000000080000000000000000000800000000000010000008000000000000000000080000000000000000000800000000000000000007ffffffffffe04a000007fffffffff8681400000800000000266c7f0000080000000105b322000008000000000005d8000007fffffffffff17c000007fffffffffda00b000007fffffffffffff40000080000000000011000000800000000000000000007ffffffff7ae89f000007fffffffac58bdf00000800000035c03b9f000007ffffffffffcc28000007ffffffffd497fd000008000000000011d0000007ffffff2cd85089000008000018c3eab555000007fffffffd665fd80000080009e5e9a219a800000 0x7ffffffffffffc8000007fffffffffffa900000080000000000868a0000080000000002324f000007fffffffff6f17b00000800000000000005000007ffffffffffffad000007fffffffffffa1700000800000000000a6d000008000000000000000000080000000000000300000800000000000000000008000000000000000000080000000000000000000800000000000000000007ffffffffffc0470000080000000003c754000008000000004d365f000007ffffffff7dc04d000007ffffffffffff9c000007ffffffffff8c51000008000000000046c4000008000000000000150000080000000000009800000800000000000000000007ffffffffbe31ee0000080000000a92af650000080000001a94a962000007fffffffffaaa0b0000080000000005bc0d000007fffffffffff6690000080000026f79011f000008000008632cf020000007fffffff27128b6000007fffa28de49caac00000 15972295801 30772642475, cp 0x80000000000000000000800000000000000000007fffffffffffffd000007ffffffffffffeb0000080000000000003400000800000000000000000007fffffffffffffe000007ffffffffffffb50000080000000000004900000800000000000000000008000000000000000000080000000000000100000800000000000000000008000000000000000000080000000000000000000800000000000002000007ffffffffffffed000007fffffffffffd5f0000080000000000028d0000080000000000000f000007fffffffffff80a000007fffffffffff9ee000008000000000000040000080000000000002e0000080000000000000000000800000000000088000007ffffffffffb841000007ffffffffffc931000007ffffffffff3ac8000007fffffffffdbf8b00000800000000000420000007fffffffff90feb000007ffffffffebad7a000008000000000f08bf0000080008000086009800000 0x80000000000000000000800000000000000000007fffffffffffffd000008000000000000150000080000000000003500000800000000000000000007fffffffffffff900000800000000000015000008000000000000fd0000080000000000000000000800000000000000000007ffffffffffffff000008000000000000000000080000000000000000000800000000000000000007ffffffffffffff000007ffffffffffffbe000008000000000000c1000008000000000008e8000007ffffffffffff9c000007fffffffffffecf0000080000000000287b00000800000000000004000007ffffffffffffe500000800000000000000000007fffffffffffc79000007fffffffffff53900000800000000016cc6000007ffffffffffc7410000080000000007d5f4000007fffffffffffcf0000007fffffffffe001b00000800000000468e3a0000080000000191a5bf0000080000000e1fcb9900000 24706390 23280317, cp 0x7fffffffffffff4000007ffffffffffe7cb00000800000000001c560000080000000009c701000007fffffffffe17560000080000000000000e000008000000000000be000007ffffffffffefd9000007ffffffffffe61200000800000000000000000008000000000000060000080000000000002a000008000000000000000000080000000000000000000800000000000000000007ffffffffff5abf000007fffffffff53cfd00000800000000c83fe00000080000000172e04300000800000000000cba000007ffffffffff57b8000007fffffffffb1c66000008000000000000050000080000000000035b00000800000000000000000007ffffffff08e1c5000008000000090d837800000800000063cfe2f9000007ffffffffffb224000007ffffffff690d7f000008000000000028e7000007ffffff46279300000008000017c8f859b0000007fffffff4f4ff140000080009e46a99758d00000 0x7ffffffffffff68000008000000000001db0000080000000001713a000007ffffffffff3fdd000007ffffffffe7251c00000800000000000006000007fffffffffffe60000007fffffffffff87b000008000000000035880000080000000000000000000800000000000008000007ffffffffffffe6000008000000000000000000080000000000000000000800000000000000000007ffffffffffa5b10000080000000013b152000008000000006d6d90000007fffffffd593ce1000007fffffffffff77d000007ffffffffff06f700000800000000031d6e00000800000000000056000007ffffffffffffff000008000000000000000000080000000071f39e00000800000013a1ca04000007ffffffd1f79813000007ffffffffee7b2700000800000000060bd500000800000000001a0a00000800000256bc819e00000800000761cca12d000007fffffff193ebb7000008000579edc6386200000 67372491022 75033784235]
noncomputable def s0_0 : HDP1.KL2.KT := (.n1 (.n2 (.n3 (.n1 (.leaf 0 0 0) (.leaf 0 0 0)) (.n1 (.leaf 0 0 0) (.leaf 0 0 0))) (.n3 (.n1 (.leaf 0 0 0) (.leaf 0 0 0)) (.n1 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n2 (.n3 (.n1 (.leaf 0 0 0) (.leaf 0 0 0)) (.n1 (.leaf 0 0 0) (.leaf 0 0 0))) (.n3 (.n1 (.leaf 0 0 0) (.leaf 0 0 0)) (.n1 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_0 : Bx := ⟨(-17293822571115970560), 1152921504741064704, (-16140901067314429952), 2305843009616347136, 0, 18446744076393906176⟩
theorem h0_0 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_0 b0_0 = true := by decide +kernel
noncomputable def s0_1 : HDP1.KL2.KT := (.n1 (.n2 (.n3 (.n1 (.leaf 0 0 0) (.leaf 0 0 0)) (.n1 (.leaf 0 0 0) (.leaf 0 0 0))) (.n3 (.n1 (.leaf 0 0 0) (.leaf 0 0 0)) (.n1 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n2 (.n3 (.n1 (.leaf 0 0 0) (.leaf 0 0 0)) (.n1 (.leaf 0 0 0) (.leaf 0 0 0))) (.n3 (.n1 (.leaf 0 0 0) (.leaf 0 0 0)) (.n1 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_1 : Bx := ⟨(-17293822571115970560), 1152921504741064704, (-11529215048081735680), 2305843009616347136, 0, 18446744076393906176⟩
theorem h0_1 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_1 b0_1 = true := by decide +kernel
noncomputable def s0_2 : HDP1.KL2.KT := (.n1 (.n2 (.n3 (.n1 (.leaf 0 0 0) (.leaf 0 0 0)) (.n1 (.leaf 0 0 0) (.leaf 0 0 0))) (.n3 (.n1 (.leaf 0 0 0) (.leaf 0 0 0)) (.n1 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n2 (.n3 (.n1 (.leaf 0 0 0) (.leaf 0 0 0)) (.n1 (.leaf 0 0 0) (.leaf 0 0 0))) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))))
noncomputable def b0_2 : Bx := ⟨(-14987979561633841152), 1152921504741064704, (-16140901067314429952), 2305843009616347136, 0, 18446744076393906176⟩
theorem h0_2 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_2 b0_2 = true := by decide +kernel
noncomputable def s0_3 : HDP1.KL2.KT := (.n1 (.n2 (.n3 (.n1 (.leaf 0 0 0) (.leaf 0 0 0)) (.n1 (.leaf 0 0 0) (.leaf 0 0 0))) (.n3 (.n1 (.leaf 0 0 0) (.leaf 0 0 0)) (.n1 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))))
noncomputable def b0_3 : Bx := ⟨(-14987979561633841152), 1152921504741064704, (-11529215048081735680), 2305843009616347136, 0, 18446744076393906176⟩
theorem h0_3 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_3 b0_3 = true := by decide +kernel
noncomputable def s0_4 : HDP1.KL2.KT := (.n1 (.n2 (.n3 (.n1 (.leaf 0 0 0) (.leaf 0 0 0)) (.n1 (.leaf 0 0 0) (.leaf 0 0 0))) (.n3 (.n1 (.leaf 0 0 0) (.leaf 0 0 0)) (.n1 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n2 (.n3 (.n1 (.leaf 0 0 0) (.leaf 0 0 0)) (.n1 (.leaf 0 0 0) (.leaf 0 0 0))) (.n3 (.n1 (.leaf 0 0 0) (.leaf 0 0 0)) (.n1 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_4 : Bx := ⟨(-17293822571115970560), 1152921504741064704, (-6917529028849041408), 2305843009616347136, 0, 18446744076393906176⟩
theorem h0_4 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_4 b0_4 = true := by decide +kernel
noncomputable def s0_5 : HDP1.KL2.KT := (.n1 (.n2 (.n3 (.n1 (.leaf 0 0 0) (.leaf 0 0 0)) (.n1 (.leaf 0 0 0) (.leaf 0 0 0))) (.n3 (.n1 (.leaf 0 0 0) (.leaf 0 0 0)) (.n1 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n2 (.n3 (.n1 (.leaf 0 0 0) (.leaf 0 0 0)) (.n1 (.leaf 0 0 0) (.leaf 0 0 0))) (.n3 (.n1 (.leaf 0 0 0) (.leaf 0 0 0)) (.n1 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_5 : Bx := ⟨(-17293822571115970560), 1152921504741064704, (-2305843009616347136), 2305843009616347136, 0, 18446744076393906176⟩
theorem h0_5 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_5 b0_5 = true := by decide +kernel
noncomputable def s0_6 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.n1 (.leaf 0 0 0) (.leaf 0 0 0))) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_6 : Bx := ⟨(-14987979561633841152), 1152921504741064704, (-4611686019232694272), 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_6 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_6 b0_6 = true := by decide +kernel
noncomputable def s0_7 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_7 : Bx := ⟨(-12682136552151711744), 1152921504741064704, (-13835058057698082816), 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_7 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_7 b0_7 = true := by decide +kernel
noncomputable def s0_8 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_8 : Bx := ⟨(-10376293542669582336), 1152921504741064704, (-13835058057698082816), 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_8 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_8 b0_8 = true := by decide +kernel
noncomputable def s0_9 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_9 : Bx := ⟨(-12682136552151711744), 1152921504741064704, (-4611686019232694272), 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_9 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_9 b0_9 = true := by decide +kernel
noncomputable def s0_10 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_10 : Bx := ⟨(-10376293542669582336), 1152921504741064704, (-4611686019232694272), 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_10 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_10 b0_10 = true := by decide +kernel
noncomputable def s0_11 : HDP1.KL2.KT := (.n1 (.n2 (.n3 (.n1 (.leaf 0 0 0) (.leaf 0 0 0)) (.n1 (.leaf 0 0 0) (.leaf 0 0 0))) (.n3 (.n1 (.leaf 0 0 0) (.leaf 0 0 0)) (.n1 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n2 (.n3 (.n1 (.leaf 0 0 0) (.leaf 0 0 0)) (.n1 (.leaf 0 0 0) (.leaf 0 0 0))) (.n3 (.n1 (.leaf 0 0 0) (.leaf 0 0 0)) (.n1 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_11 : Bx := ⟨(-17293822571115970560), 1152921504741064704, 2305843009616347136, 2305843009616347136, 0, 18446744076393906176⟩
theorem h0_11 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_11 b0_11 = true := by decide +kernel
noncomputable def s0_12 : HDP1.KL2.KT := (.n1 (.n2 (.n3 (.n1 (.leaf 0 0 0) (.leaf 0 0 0)) (.n1 (.leaf 0 0 0) (.leaf 0 0 0))) (.n3 (.n1 (.leaf 0 0 0) (.leaf 0 0 0)) (.n1 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n2 (.n3 (.n1 (.leaf 0 0 0) (.leaf 0 0 0)) (.n1 (.leaf 0 0 0) (.leaf 0 0 0))) (.n3 (.n1 (.leaf 0 0 0) (.leaf 0 0 0)) (.n1 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_12 : Bx := ⟨(-17293822571115970560), 1152921504741064704, 6917529028849041408, 2305843009616347136, 0, 18446744076393906176⟩
theorem h0_12 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_12 b0_12 = true := by decide +kernel
noncomputable def s0_13 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.n1 (.leaf 0 0 0) (.leaf 0 0 0)) (.n1 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_13 : Bx := ⟨(-14987979561633841152), 1152921504741064704, 4611686019232694272, 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_13 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_13 b0_13 = true := by decide +kernel
noncomputable def s0_14 : HDP1.KL2.KT := (.n1 (.n2 (.n3 (.n1 (.leaf 0 0 0) (.leaf 0 0 0)) (.n1 (.leaf 0 0 0) (.leaf 0 0 0))) (.n3 (.n1 (.leaf 0 0 0) (.leaf 0 0 0)) (.n1 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n2 (.n3 (.n1 (.leaf 0 0 0) (.leaf 0 0 0)) (.n1 (.leaf 0 0 0) (.leaf 0 0 0))) (.n3 (.n1 (.leaf 0 0 0) (.leaf 0 0 0)) (.n1 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_14 : Bx := ⟨(-17293822571115970560), 1152921504741064704, 11529215048081735680, 2305843009616347136, 0, 18446744076393906176⟩
theorem h0_14 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_14 b0_14 = true := by decide +kernel
noncomputable def s0_15 : HDP1.KL2.KT := (.n1 (.n2 (.n3 (.n1 (.leaf 0 0 0) (.leaf 0 0 0)) (.n1 (.leaf 0 0 0) (.leaf 0 0 0))) (.n3 (.n1 (.leaf 0 0 0) (.leaf 0 0 0)) (.n1 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n2 (.n3 (.n1 (.leaf 0 0 0) (.leaf 0 0 0)) (.n1 (.leaf 0 0 0) (.leaf 0 0 0))) (.n3 (.n1 (.leaf 0 0 0) (.leaf 0 0 0)) (.n1 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_15 : Bx := ⟨(-17293822571115970560), 1152921504741064704, 16140901067314429952, 2305843009616347136, 0, 18446744076393906176⟩
theorem h0_15 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_15 b0_15 = true := by decide +kernel
noncomputable def s0_16 : HDP1.KL2.KT := (.n1 (.n2 (.n3 (.n1 (.leaf 0 0 0) (.leaf 0 0 0)) (.n1 (.leaf 0 0 0) (.leaf 0 0 0))) (.n3 (.n1 (.leaf 0 0 0) (.leaf 0 0 0)) (.n1 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.n1 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_16 : Bx := ⟨(-14987979561633841152), 1152921504741064704, 11529215048081735680, 2305843009616347136, 0, 18446744076393906176⟩
theorem h0_16 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_16 b0_16 = true := by decide +kernel
noncomputable def s0_17 : HDP1.KL2.KT := (.n1 (.n2 (.n3 (.n1 (.leaf 0 0 0) (.leaf 0 0 0)) (.n1 (.leaf 0 0 0) (.leaf 0 0 0))) (.n3 (.n1 (.leaf 0 0 0) (.leaf 0 0 0)) (.n1 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n2 (.n3 (.n1 (.leaf 0 0 0) (.leaf 0 0 0)) (.n1 (.leaf 0 0 0) (.leaf 0 0 0))) (.n3 (.n1 (.leaf 0 0 0) (.leaf 0 0 0)) (.n1 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_17 : Bx := ⟨(-14987979561633841152), 1152921504741064704, 16140901067314429952, 2305843009616347136, 0, 18446744076393906176⟩
theorem h0_17 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_17 b0_17 = true := by decide +kernel
noncomputable def s0_18 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_18 : Bx := ⟨(-12682136552151711744), 1152921504741064704, 4611686019232694272, 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_18 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_18 b0_18 = true := by decide +kernel
noncomputable def s0_19 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_19 : Bx := ⟨(-10376293542669582336), 1152921504741064704, 4611686019232694272, 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_19 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_19 b0_19 = true := by decide +kernel
noncomputable def s0_20 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_20 : Bx := ⟨(-12682136552151711744), 1152921504741064704, 13835058057698082816, 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_20 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_20 b0_20 = true := by decide +kernel
noncomputable def s0_21 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_21 : Bx := ⟨(-10376293542669582336), 1152921504741064704, 13835058057698082816, 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_21 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_21 b0_21 = true := by decide +kernel
noncomputable def s0_22 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_22 : Bx := ⟨(-8070450533187452928), 1152921504741064704, (-13835058057698082816), 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_22 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_22 b0_22 = true := by decide +kernel
noncomputable def s0_23 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_23 : Bx := ⟨(-5764607523705323520), 1152921504741064704, (-13835058057698082816), 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_23 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_23 b0_23 = true := by decide +kernel
noncomputable def s0_24 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_24 : Bx := ⟨(-8070450533187452928), 1152921504741064704, (-4611686019232694272), 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_24 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_24 b0_24 = true := by decide +kernel
noncomputable def s0_25 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_25 : Bx := ⟨(-5764607523705323520), 1152921504741064704, (-4611686019232694272), 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_25 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_25 b0_25 = true := by decide +kernel
noncomputable def s0_26 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_26 : Bx := ⟨(-3458764514223194112), 1152921504741064704, (-13835058057698082816), 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_26 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_26 b0_26 = true := by decide +kernel
noncomputable def s0_27 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_27 : Bx := ⟨(-1152921504741064704), 1152921504741064704, (-13835058057698082816), 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_27 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_27 b0_27 = true := by decide +kernel
noncomputable def s0_28 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_28 : Bx := ⟨(-3458764514223194112), 1152921504741064704, (-4611686019232694272), 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_28 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_28 b0_28 = true := by decide +kernel
noncomputable def s0_29 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_29 : Bx := ⟨(-1152921504741064704), 1152921504741064704, (-4611686019232694272), 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_29 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_29 b0_29 = true := by decide +kernel
noncomputable def s0_30 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_30 : Bx := ⟨(-8070450533187452928), 1152921504741064704, 4611686019232694272, 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_30 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_30 b0_30 = true := by decide +kernel
noncomputable def s0_31 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_31 : Bx := ⟨(-5764607523705323520), 1152921504741064704, 4611686019232694272, 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_31 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_31 b0_31 = true := by decide +kernel
noncomputable def s0_32 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_32 : Bx := ⟨(-8070450533187452928), 1152921504741064704, 13835058057698082816, 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_32 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_32 b0_32 = true := by decide +kernel
noncomputable def s0_33 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_33 : Bx := ⟨(-5764607523705323520), 1152921504741064704, 13835058057698082816, 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_33 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_33 b0_33 = true := by decide +kernel
noncomputable def s0_34 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_34 : Bx := ⟨(-3458764514223194112), 1152921504741064704, 4611686019232694272, 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_34 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_34 b0_34 = true := by decide +kernel
noncomputable def s0_35 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_35 : Bx := ⟨(-1152921504741064704), 1152921504741064704, 4611686019232694272, 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_35 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_35 b0_35 = true := by decide +kernel
noncomputable def s0_36 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_36 : Bx := ⟨(-3458764514223194112), 1152921504741064704, 13835058057698082816, 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_36 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_36 b0_36 = true := by decide +kernel
noncomputable def s0_37 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_37 : Bx := ⟨(-1152921504741064704), 1152921504741064704, 13835058057698082816, 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_37 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_37 b0_37 = true := by decide +kernel
noncomputable def s0_38 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_38 : Bx := ⟨1152921504741064704, 1152921504741064704, (-13835058057698082816), 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_38 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_38 b0_38 = true := by decide +kernel
noncomputable def s0_39 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_39 : Bx := ⟨3458764514223194112, 1152921504741064704, (-13835058057698082816), 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_39 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_39 b0_39 = true := by decide +kernel
noncomputable def s0_40 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_40 : Bx := ⟨1152921504741064704, 1152921504741064704, (-4611686019232694272), 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_40 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_40 b0_40 = true := by decide +kernel
noncomputable def s0_41 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_41 : Bx := ⟨3458764514223194112, 1152921504741064704, (-4611686019232694272), 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_41 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_41 b0_41 = true := by decide +kernel
noncomputable def s0_42 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_42 : Bx := ⟨5764607523705323520, 1152921504741064704, (-13835058057698082816), 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_42 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_42 b0_42 = true := by decide +kernel
noncomputable def s0_43 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_43 : Bx := ⟨8070450533187452928, 1152921504741064704, (-13835058057698082816), 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_43 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_43 b0_43 = true := by decide +kernel
noncomputable def s0_44 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_44 : Bx := ⟨5764607523705323520, 1152921504741064704, (-4611686019232694272), 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_44 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_44 b0_44 = true := by decide +kernel
noncomputable def s0_45 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_45 : Bx := ⟨8070450533187452928, 1152921504741064704, (-4611686019232694272), 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_45 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_45 b0_45 = true := by decide +kernel
noncomputable def s0_46 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_46 : Bx := ⟨1152921504741064704, 1152921504741064704, 4611686019232694272, 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_46 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_46 b0_46 = true := by decide +kernel
noncomputable def s0_47 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_47 : Bx := ⟨3458764514223194112, 1152921504741064704, 4611686019232694272, 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_47 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_47 b0_47 = true := by decide +kernel
noncomputable def s0_48 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_48 : Bx := ⟨1152921504741064704, 1152921504741064704, 13835058057698082816, 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_48 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_48 b0_48 = true := by decide +kernel
noncomputable def s0_49 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_49 : Bx := ⟨3458764514223194112, 1152921504741064704, 13835058057698082816, 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_49 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_49 b0_49 = true := by decide +kernel
noncomputable def s0_50 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_50 : Bx := ⟨5764607523705323520, 1152921504741064704, 4611686019232694272, 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_50 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_50 b0_50 = true := by decide +kernel
noncomputable def s0_51 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_51 : Bx := ⟨8070450533187452928, 1152921504741064704, 4611686019232694272, 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_51 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_51 b0_51 = true := by decide +kernel
noncomputable def s0_52 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_52 : Bx := ⟨5764607523705323520, 1152921504741064704, 13835058057698082816, 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_52 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_52 b0_52 = true := by decide +kernel
noncomputable def s0_53 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_53 : Bx := ⟨8070450533187452928, 1152921504741064704, 13835058057698082816, 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_53 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_53 b0_53 = true := by decide +kernel
noncomputable def s0_54 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_54 : Bx := ⟨10376293542669582336, 1152921504741064704, (-13835058057698082816), 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_54 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_54 b0_54 = true := by decide +kernel
noncomputable def s0_55 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_55 : Bx := ⟨12682136552151711744, 1152921504741064704, (-13835058057698082816), 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_55 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_55 b0_55 = true := by decide +kernel
noncomputable def s0_56 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_56 : Bx := ⟨10376293542669582336, 1152921504741064704, (-4611686019232694272), 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_56 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_56 b0_56 = true := by decide +kernel
noncomputable def s0_57 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_57 : Bx := ⟨12682136552151711744, 1152921504741064704, (-4611686019232694272), 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_57 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_57 b0_57 = true := by decide +kernel
noncomputable def s0_58 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_58 : Bx := ⟨14987979561633841152, 1152921504741064704, (-13835058057698082816), 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_58 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_58 b0_58 = true := by decide +kernel
noncomputable def s0_59 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_59 : Bx := ⟨17293822571115970560, 1152921504741064704, (-13835058057698082816), 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_59 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_59 b0_59 = true := by decide +kernel
noncomputable def s0_60 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_60 : Bx := ⟨14987979561633841152, 1152921504741064704, (-4611686019232694272), 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_60 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_60 b0_60 = true := by decide +kernel
noncomputable def s0_61 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_61 : Bx := ⟨17293822571115970560, 1152921504741064704, (-4611686019232694272), 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_61 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_61 b0_61 = true := by decide +kernel
noncomputable def s0_62 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_62 : Bx := ⟨10376293542669582336, 1152921504741064704, 4611686019232694272, 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_62 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_62 b0_62 = true := by decide +kernel
noncomputable def s0_63 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_63 : Bx := ⟨12682136552151711744, 1152921504741064704, 4611686019232694272, 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_63 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_63 b0_63 = true := by decide +kernel
noncomputable def s0_64 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_64 : Bx := ⟨10376293542669582336, 1152921504741064704, 13835058057698082816, 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_64 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_64 b0_64 = true := by decide +kernel
noncomputable def s0_65 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_65 : Bx := ⟨12682136552151711744, 1152921504741064704, 13835058057698082816, 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_65 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_65 b0_65 = true := by decide +kernel
noncomputable def s0_66 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_66 : Bx := ⟨14987979561633841152, 1152921504741064704, 4611686019232694272, 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_66 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_66 b0_66 = true := by decide +kernel
noncomputable def s0_67 : HDP1.KL2.KT := (.n2 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_67 : Bx := ⟨17293822571115970560, 1152921504741064704, 4611686019232694272, 4611686019232694272, 0, 18446744076393906176⟩
theorem h0_67 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_67 b0_67 = true := by decide +kernel
noncomputable def s0_68 : HDP1.KL2.KT := (.n1 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n2 (.n1 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n1 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_68 : Bx := ⟨16140901066374905856, 2305843009482129408, 11529215048081735680, 2305843009616347136, 0, 18446744076393906176⟩
theorem h0_68 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_68 b0_68 = true := by decide +kernel
noncomputable def s0_69 : HDP1.KL2.KT := (.n1 (.n1 (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n2 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))) (.n2 (.n1 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0))) (.n1 (.n3 (.leaf 0 0 0) (.leaf 0 0 0)) (.n3 (.leaf 0 0 0) (.leaf 0 0 0)))))
noncomputable def b0_69 : Bx := ⟨16140901066374905856, 2305843009482129408, 16140901067314429952, 2305843009616347136, 0, 18446744076393906176⟩
theorem h0_69 : treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) s0_69 b0_69 = true := by decide +kernel
noncomputable def sf0 : ℕ → HDP1.KL2.KT
  | 0 => s0_0
  | 1 => s0_1
  | 2 => s0_2
  | 3 => s0_3
  | 4 => s0_4
  | 5 => s0_5
  | 6 => s0_6
  | 7 => s0_7
  | 8 => s0_8
  | 9 => s0_9
  | 10 => s0_10
  | 11 => s0_11
  | 12 => s0_12
  | 13 => s0_13
  | 14 => s0_14
  | 15 => s0_15
  | 16 => s0_16
  | 17 => s0_17
  | 18 => s0_18
  | 19 => s0_19
  | 20 => s0_20
  | 21 => s0_21
  | 22 => s0_22
  | 23 => s0_23
  | 24 => s0_24
  | 25 => s0_25
  | 26 => s0_26
  | 27 => s0_27
  | 28 => s0_28
  | 29 => s0_29
  | 30 => s0_30
  | 31 => s0_31
  | 32 => s0_32
  | 33 => s0_33
  | 34 => s0_34
  | 35 => s0_35
  | 36 => s0_36
  | 37 => s0_37
  | 38 => s0_38
  | 39 => s0_39
  | 40 => s0_40
  | 41 => s0_41
  | 42 => s0_42
  | 43 => s0_43
  | 44 => s0_44
  | 45 => s0_45
  | 46 => s0_46
  | 47 => s0_47
  | 48 => s0_48
  | 49 => s0_49
  | 50 => s0_50
  | 51 => s0_51
  | 52 => s0_52
  | 53 => s0_53
  | 54 => s0_54
  | 55 => s0_55
  | 56 => s0_56
  | 57 => s0_57
  | 58 => s0_58
  | 59 => s0_59
  | 60 => s0_60
  | 61 => s0_61
  | 62 => s0_62
  | 63 => s0_63
  | 64 => s0_64
  | 65 => s0_65
  | 66 => s0_66
  | 67 => s0_67
  | 68 => s0_68
  | 69 => s0_69
  | _ => .drop
noncomputable def cf0 : ℕ → Bx
  | 0 => b0_0
  | 1 => b0_1
  | 2 => b0_2
  | 3 => b0_3
  | 4 => b0_4
  | 5 => b0_5
  | 6 => b0_6
  | 7 => b0_7
  | 8 => b0_8
  | 9 => b0_9
  | 10 => b0_10
  | 11 => b0_11
  | 12 => b0_12
  | 13 => b0_13
  | 14 => b0_14
  | 15 => b0_15
  | 16 => b0_16
  | 17 => b0_17
  | 18 => b0_18
  | 19 => b0_19
  | 20 => b0_20
  | 21 => b0_21
  | 22 => b0_22
  | 23 => b0_23
  | 24 => b0_24
  | 25 => b0_25
  | 26 => b0_26
  | 27 => b0_27
  | 28 => b0_28
  | 29 => b0_29
  | 30 => b0_30
  | 31 => b0_31
  | 32 => b0_32
  | 33 => b0_33
  | 34 => b0_34
  | 35 => b0_35
  | 36 => b0_36
  | 37 => b0_37
  | 38 => b0_38
  | 39 => b0_39
  | 40 => b0_40
  | 41 => b0_41
  | 42 => b0_42
  | 43 => b0_43
  | 44 => b0_44
  | 45 => b0_45
  | 46 => b0_46
  | 47 => b0_47
  | 48 => b0_48
  | 49 => b0_49
  | 50 => b0_50
  | 51 => b0_51
  | 52 => b0_52
  | 53 => b0_53
  | 54 => b0_54
  | 55 => b0_55
  | 56 => b0_56
  | 57 => b0_57
  | 58 => b0_58
  | 59 => b0_59
  | 60 => b0_60
  | 61 => b0_61
  | 62 => b0_62
  | 63 => b0_63
  | 64 => b0_64
  | 65 => b0_65
  | 66 => b0_66
  | 67 => b0_67
  | 68 => b0_68
  | 69 => b0_69
  | _ => Bx.top
noncomputable def pt0 : PT := (.n1 (.n1 (.n2 (.n1 (.n2 (.n1 (.n2 (.cut 0) (.cut 1)) (.n2 (.cut 2) (.cut 3))) (.n1 (.n2 (.cut 4) (.cut 5)) (.cut 6))) (.n2 (.n1 (.cut 7) (.cut 8)) (.n1 (.cut 9) (.cut 10)))) (.n1 (.n2 (.n1 (.n2 (.cut 11) (.cut 12)) (.cut 13)) (.n1 (.n2 (.cut 14) (.cut 15)) (.n2 (.cut 16) (.cut 17)))) (.n2 (.n1 (.cut 18) (.cut 19)) (.n1 (.cut 20) (.cut 21))))) (.n2 (.n1 (.n2 (.n1 (.cut 22) (.cut 23)) (.n1 (.cut 24) (.cut 25))) (.n2 (.n1 (.cut 26) (.cut 27)) (.n1 (.cut 28) (.cut 29)))) (.n1 (.n2 (.n1 (.cut 30) (.cut 31)) (.n1 (.cut 32) (.cut 33))) (.n2 (.n1 (.cut 34) (.cut 35)) (.n1 (.cut 36) (.cut 37)))))) (.n1 (.n2 (.n1 (.n2 (.n1 (.cut 38) (.cut 39)) (.n1 (.cut 40) (.cut 41))) (.n2 (.n1 (.cut 42) (.cut 43)) (.n1 (.cut 44) (.cut 45)))) (.n1 (.n2 (.n1 (.cut 46) (.cut 47)) (.n1 (.cut 48) (.cut 49))) (.n2 (.n1 (.cut 50) (.cut 51)) (.n1 (.cut 52) (.cut 53))))) (.n2 (.n1 (.n2 (.n1 (.cut 54) (.cut 55)) (.n1 (.cut 56) (.cut 57))) (.n2 (.n1 (.cut 58) (.cut 59)) (.n1 (.cut 60) (.cut 61)))) (.n1 (.n2 (.n1 (.cut 62) (.cut 63)) (.n1 (.cut 64) (.cut 65))) (.n2 (.n1 (.cut 66) (.cut 67)) (.n2 (.cut 68) (.cut 69)))))))
theorem hp0 : polysG K5 (envMof K10 K5 6 W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h W0AB.T0K.R793L20.c0_rR W0AB.T0K.R793L20.c0_rI (xR K10 K8 W0AB.T0K.R793L20.c0_X)) 6 p0 = true := by decide +kernel
theorem hh0 : ∀ j < 70, treeR (leafT1G false W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h p0) (fun _ => false) (sf0 j) (cf0 j) = true
  | 0, _ => h0_0
  | 1, _ => h0_1
  | 2, _ => h0_2
  | 3, _ => h0_3
  | 4, _ => h0_4
  | 5, _ => h0_5
  | 6, _ => h0_6
  | 7, _ => h0_7
  | 8, _ => h0_8
  | 9, _ => h0_9
  | 10, _ => h0_10
  | 11, _ => h0_11
  | 12, _ => h0_12
  | 13, _ => h0_13
  | 14, _ => h0_14
  | 15, _ => h0_15
  | 16, _ => h0_16
  | 17, _ => h0_17
  | 18, _ => h0_18
  | 19, _ => h0_19
  | 20, _ => h0_20
  | 21, _ => h0_21
  | 22, _ => h0_22
  | 23, _ => h0_23
  | 24, _ => h0_24
  | 25, _ => h0_25
  | 26, _ => h0_26
  | 27, _ => h0_27
  | 28, _ => h0_28
  | 29, _ => h0_29
  | 30, _ => h0_30
  | 31, _ => h0_31
  | 32, _ => h0_32
  | 33, _ => h0_33
  | 34, _ => h0_34
  | 35, _ => h0_35
  | 36, _ => h0_36
  | 37, _ => h0_37
  | 38, _ => h0_38
  | 39, _ => h0_39
  | 40, _ => h0_40
  | 41, _ => h0_41
  | 42, _ => h0_42
  | 43, _ => h0_43
  | 44, _ => h0_44
  | 45, _ => h0_45
  | 46, _ => h0_46
  | 47, _ => h0_47
  | 48, _ => h0_48
  | 49, _ => h0_49
  | 50, _ => h0_50
  | 51, _ => h0_51
  | 52, _ => h0_52
  | 53, _ => h0_53
  | 54, _ => h0_54
  | 55, _ => h0_55
  | 56, _ => h0_56
  | 57, _ => h0_57
  | 58, _ => h0_58
  | 59, _ => h0_59
  | 60, _ => h0_60
  | 61, _ => h0_61
  | 62, _ => h0_62
  | 63, _ => h0_63
  | 64, _ => h0_64
  | 65, _ => h0_65
  | 66, _ => h0_66
  | 67, _ => h0_67
  | 68, _ => h0_68
  | 69, _ => h0_69
  | m + 70, h => absurd h (by omega)
theorem k0 : killT1 false K10 K5 K8 W0AB.T0K.R793L20.c0_pc W0AB.T0K.R793L20.c0_h W0AB.T0K.R793L20.c0_rR W0AB.T0K.R793L20.c0_rI W0AB.T0K.R793L20.c0_X p0 (plug sf0 pt0) = true := killT1_split 70 cf0 sf0 pt0 hp0 hh0 (by decide +kernel)

end PMH1T0K.F.R793.M15

#print axioms PMH1T0K.F.R793.M15.k0
