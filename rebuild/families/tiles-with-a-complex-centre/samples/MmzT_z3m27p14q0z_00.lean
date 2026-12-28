import MmzT_z3m27p14q0z_00_x0
import MmzT_z3m27p14q0z_00_x1
import MmzT_z3m27p14q0z_00_x2
import MmzT_z3m27p14q0z_00_x3
import MmzT_z3m27p14q0z_00_x4
import MmzT_z3m27p14q0z_00_x5
import MmzT_z3m27p14q0z_00_x6
import MmzT_z3m27p14q0z_00_x7
import MmzT_z3m27p14q0z_00_x8
import MmzT_z3m27p14q0z_00_x9
import MmzT_z3m27p14q0z_00_x10
import MmzT_z3m27p14q0z_00_x11

set_option autoImplicit false
set_option maxHeartbeats 0

/-! The special tile z3m27p14q0z_00: all pairs apart, 120 classes, the tile is closed. -/

namespace MmzD_z3m27p14q0z_00

open PTM PTMF3Leaf MmSpec MmF3Z

noncomputable section

theorem sep : pairAll2 (CTz.sup τz) (Rs.map Prod.fst) = true := by decide +kernel

theorem pos : posZ τz = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem cls : ∀ Kl Kh : ℝ, ∀ i < Rs.length, UCertZ .x0 .ab τz Kl Kh (Rs.getD i default).1 (Rs.getD i default).2 := by
  intro Kl Kh i hi
  have hi2 : i < 120 := hi
  clear hi
  interval_cases i
  · have h : UCertZ .x0 .ab τz Kl Kh r0 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r0 h_r0 c_r0
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r1 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r1 h_r1 c_r1
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r2 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r2 h_r2 c_r2
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r3 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r3 h_r3 c_r3
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r4 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r4 h_r4 c_r4
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r5 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r5 h_r5 c_r5
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r6 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r6 h_r6 c_r6
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r7 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r7 h_r7 c_r7
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r8 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r8 h_r8 c_r8
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r9 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r9 h_r9 c_r9
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r10 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r10 h_r10 c_r10
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r11 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r11 h_r11 c_r11
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r12 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r12 h_r12 c_r12
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r13 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r13 h_r13 c_r13
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r14 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r14 h_r14 c_r14
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r15 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r15 h_r15 c_r15
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r16 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r16 h_r16 c_r16
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r17 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r17 h_r17 c_r17
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r18 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r18 h_r18 c_r18
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r19 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r19 h_r19 c_r19
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r20 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r20 h_r20 c_r20
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r21 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r21 h_r21 c_r21
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r22 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r22 h_r22 c_r22
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r23 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r23 h_r23 c_r23
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r24 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r24 h_r24 c_r24
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r25 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r25 h_r25 c_r25
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r26 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r26 h_r26 c_r26
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r27 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r27 h_r27 c_r27
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r28 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r28 h_r28 c_r28
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r29 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r29 h_r29 c_r29
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r30 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r30 h_r30 c_r30
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r31 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r31 h_r31 c_r31
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r32 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r32 h_r32 c_r32
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r33 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r33 h_r33 c_r33
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r34 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r34 h_r34 c_r34
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r35 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r35 h_r35 c_r35
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r36 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r36 h_r36 c_r36
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r37 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r37 h_r37 c_r37
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r38 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r38 h_r38 c_r38
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r39 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r39 h_r39 c_r39
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r40 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r40 h_r40 c_r40
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r41 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r41 h_r41 c_r41
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r42 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r42 h_r42 c_r42
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r43 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r43 h_r43 c_r43
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r44 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r44 h_r44 c_r44
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r45 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r45 h_r45 c_r45
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r46 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r46 h_r46 c_r46
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r47 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r47 h_r47 c_r47
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r48 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r48 h_r48 c_r48
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r49 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r49 h_r49 c_r49
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r50 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r50 h_r50 c_r50
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r51 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r51 h_r51 c_r51
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r52 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r52 h_r52 c_r52
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r53 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r53 h_r53 c_r53
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r54 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r54 h_r54 c_r54
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r55 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r55 h_r55 c_r55
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r56 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r56 h_r56 c_r56
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r57 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r57 h_r57 c_r57
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r58 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r58 h_r58 c_r58
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r59 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r59 h_r59 c_r59
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r60 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r60 h_r60 c_r60
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r61 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r61 h_r61 c_r61
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r62 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r62 h_r62 c_r62
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r63 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r63 h_r63 c_r63
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r64 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r64 h_r64 c_r64
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r65 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r65 h_r65 c_r65
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r66 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r66 h_r66 c_r66
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r67 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r67 h_r67 c_r67
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r68 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r68 h_r68 c_r68
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r69 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r69 h_r69 c_r69
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r70 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r70 h_r70 c_r70
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r71 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r71 h_r71 c_r71
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r72 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r72 h_r72 c_r72
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r73 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r73 h_r73 c_r73
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r74 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r74 h_r74 c_r74
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r75 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r75 h_r75 c_r75
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r76 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r76 h_r76 c_r76
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r77 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r77 h_r77 c_r77
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r78 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r78 h_r78 c_r78
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r79 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r79 h_r79 c_r79
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r80 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r80 h_r80 c_r80
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r81 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r81 h_r81 c_r81
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r82 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r82 h_r82 c_r82
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r83 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r83 h_r83 c_r83
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r84 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r84 h_r84 c_r84
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r85 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r85 h_r85 c_r85
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r86 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r86 h_r86 c_r86
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r87 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r87 h_r87 c_r87
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r88 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r88 h_r88 c_r88
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r89 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r89 h_r89 c_r89
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r90 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r90 h_r90 c_r90
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r91 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r91 h_r91 c_r91
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r92 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r92 h_r92 c_r92
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r93 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r93 h_r93 c_r93
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r94 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r94 h_r94 c_r94
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r95 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r95 h_r95 c_r95
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r96 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r96 h_r96 c_r96
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r97 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r97 h_r97 c_r97
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r98 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r98 h_r98 c_r98
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r99 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r99 h_r99 c_r99
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r100 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r100 h_r100 c_r100
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r101 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r101 h_r101 c_r101
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r102 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r102 h_r102 c_r102
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r103 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r103 h_r103 c_r103
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r104 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r104 h_r104 c_r104
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r105 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r105 h_r105 c_r105
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r106 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r106 h_r106 c_r106
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r107 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r107 h_r107 c_r107
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r108 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r108 h_r108 c_r108
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r109 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r109 h_r109 c_r109
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r110 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r110 h_r110 c_r110
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r111 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r111 h_r111 c_r111
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r112 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r112 h_r112 c_r112
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r113 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r113 h_r113 c_r113
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r114 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r114 h_r114 c_r114
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r115 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r115 h_r115 c_r115
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r116 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r116 h_r116 c_r116
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r117 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r117 h_r117 c_r117
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r118 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r118 h_r118 c_r118
    exact @h
  · have h : UCertZ .x0 .ab τz Kl Kh r119 1 := @ucertZ_of_pln .x0 .ab τz Kl Kh pos r119 h_r119 c_r119
    exact @h

/-- the special tile: `|a - 1 - e| ≤ r`, `e = -0.064679 +0.012681 i`, `r = 0.007792`, every `T` -/
def σ : MmSpecZ.STileZ := ⟨3, (Int.ofNat (nat_lit 158376926)), (Int.ofNat (nat_lit 416074954)), (Int.ofNat (nat_lit 2684355)), (Int.ofNat (nat_lit 536870912)), (Int.ofNat (nat_lit 536870912)), (Int.negSucc (nat_lit 69448983)), (Int.ofNat (nat_lit 13616346)), 8366919⟩

/-- **no MM lead point lies in the tile** -/
theorem closed : MmSpecZ.SClosedZ σ :=
  sclosedZ_of .x0 .ab (m1c := 158376926) (m2c := 416074954) (hq := 2684355) (sr := (Int.ofNat (nat_lit 26643435))) (si := (Int.ofNat (nat_lit 274372287))) (rq := 16807493) (Tc := 536870912) (dT := 536870912) (er := (Int.negSucc (nat_lit 69448983))) (ei := (Int.ofNat (nat_lit 13616346))) (r := 8366919) (L := 275662881) (E := 688620914)
    (by decide +kernel) (Rs := Rs) cls sep (by decide +kernel)

end

end MmzD_z3m27p14q0z_00

#print axioms MmzD_z3m27p14q0z_00.closed
