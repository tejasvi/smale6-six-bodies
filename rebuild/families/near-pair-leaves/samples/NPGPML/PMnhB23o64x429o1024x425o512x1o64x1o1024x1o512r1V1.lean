import NPGPML.PMnhB23o64x429o1024x425o512x1o64x1o1024x1o512r1Ch0V1
import NPGPML.PMnhB23o64x429o1024x425o512x1o64x1o1024x1o512r1Sep0V1
import SPSP4.PTMDec4SepV1
import FPTMD.ChunkSoundV1
import FPTMD.KTcPMNKEqV1
import NPGLAY.TabPMNKd6V1
import SPSP4.PTKSepEqV1
import SPSP1.D3PTMLeafNBGV2

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! # NPGPML.PMnhB23o64x429o1024x425o512x1o64x1o1024x1o512r1V1 (gen/emit_tab_leaf_v9.py): the angsu piece of far root 1 of rec_b_23o64_429o1024_425o512_1o64_1o1024_1o512_r1.json (TEST: conditional on the count) -/

namespace NPGPML.D3PTMT.PMnhB23o64x429o1024x425o512x1o64x1o1024x1o512r1

open PTM PTMCore1 SPSP1.D3PTM

theorem c1 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 1 = true := (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t0))

theorem c2 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 2 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 1 0 1 c1 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t1))

theorem c3 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 3 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 2 0 1 c2 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t2))

theorem c4 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 4 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 3 0 1 c3 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t3))

theorem c5 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 5 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 4 0 1 c4 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t4))

theorem c6 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 6 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 5 0 1 c5 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t5))

theorem c7 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 7 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 6 0 1 c6 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t6))

theorem c8 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 8 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 7 0 1 c7 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t7))

theorem c9 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 9 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 8 0 1 c8 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t8))

theorem c10 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 10 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 9 0 1 c9 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t9))

theorem c11 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 11 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 10 0 1 c10 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t10))

theorem c12 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 12 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 11 0 1 c11 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t11))

theorem c13 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 13 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 12 0 1 c12 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t12))

theorem c14 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 14 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 13 0 1 c13 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t13))

theorem c15 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 15 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 14 0 1 c14 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t14))

theorem c16 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 16 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 15 0 1 c15 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t15))

theorem c17 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 17 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 16 0 1 c16 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t16))

theorem c18 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 18 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 17 0 1 c17 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t17))

theorem c19 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 19 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 18 0 1 c18 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t18))

theorem c20 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 20 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 19 0 1 c19 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t19))

theorem c21 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 21 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 20 0 1 c20 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t20))

theorem c22 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 22 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 21 0 1 c21 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t21))

theorem c23 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 23 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 22 0 1 c22 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t22))

theorem c24 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 24 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 23 0 1 c23 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t23))

theorem c25 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 25 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 24 0 1 c24 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t24))

theorem c26 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 26 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 25 0 1 c25 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t25))

theorem c27 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 27 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 26 0 1 c26 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t26))

theorem c28 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 28 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 27 0 1 c27 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t27))

theorem c29 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 29 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 28 0 1 c28 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t28))

theorem c30 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 30 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 29 0 1 c29 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t29))

theorem c31 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 31 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 30 0 1 c30 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t30))

theorem c32 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 32 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 31 0 1 c31 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t31))

theorem c33 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 33 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 32 0 1 c32 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t32))

theorem c34 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 34 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 33 0 1 c33 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t33))

theorem c35 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 35 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 34 0 1 c34 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t34))

theorem c36 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 36 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 35 0 1 c35 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t35))

theorem c37 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 37 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 36 0 1 c36 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t36))

theorem c38 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 38 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 37 0 1 c37 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t37))

theorem c39 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 39 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 38 0 1 c38 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t38))

theorem c40 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 40 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 39 0 1 c39 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t39))

theorem c41 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 41 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 40 0 1 c40 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t40))

theorem c42 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 42 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 41 0 1 c41 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t41))

theorem c43 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 43 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 42 0 1 c42 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t42))

theorem c44 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 44 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 43 0 1 c43 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t43))

theorem c45 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 45 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 44 0 1 c44 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t44))

theorem c46 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 46 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 45 0 1 c45 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t45))

theorem c47 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 47 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 46 0 1 c46 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t46))

theorem c48 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 48 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 47 0 1 c47 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t47))

theorem c49 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 49 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 48 0 1 c48 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t48))

theorem c50 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 50 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 49 0 1 c49 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t49))

theorem c51 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 51 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 50 0 1 c50 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t50))

theorem c52 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 52 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 51 0 1 c51 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t51))

theorem c53 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 53 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 52 0 1 c52 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t52))

theorem c54 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 54 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 53 0 1 c53 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t53))

theorem c55 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 55 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 54 0 1 c54 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t54))

theorem c56 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 56 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 55 0 1 c55 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t55))

theorem c57 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 57 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 56 0 1 c56 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t56))

theorem c58 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 58 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 57 0 1 c57 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t57))

theorem c59 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 59 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 58 0 1 c58 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t58))

theorem c60 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 60 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 59 0 1 c59 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t59))

theorem c61 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 61 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 60 0 1 c60 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t60))

theorem c62 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 62 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 61 0 1 c61 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t61))

theorem c63 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 63 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 62 0 1 c62 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t62))

theorem c64 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 64 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 63 0 1 c63 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t63))

theorem c65 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 65 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 64 0 1 c64 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t64))

theorem c66 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 66 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 65 0 1 c65 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t65))

theorem c67 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 67 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 66 0 1 c66 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t66))

theorem c68 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 68 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 67 0 1 c67 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t67))

theorem c69 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 69 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 68 0 1 c68 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t68))

theorem c70 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 70 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 69 0 1 c69 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t69))

theorem c71 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 71 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 70 0 1 c70 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t70))

theorem c72 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 72 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 71 0 1 c71 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t71))

theorem c73 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 73 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 72 0 1 c72 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t72))

theorem c74 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 74 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 73 0 1 c73 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t73))

theorem c75 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 75 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 74 0 1 c74 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t74))

theorem c76 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 76 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 75 0 1 c75 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t75))

theorem c77 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 77 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 76 0 1 c76 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t76))

theorem c78 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 78 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 77 0 1 c77 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t77))

theorem c79 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 79 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 78 0 1 c78 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t78))

theorem c80 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 80 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 79 0 1 c79 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t79))

theorem c81 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 81 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 80 0 1 c80 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t80))

theorem c82 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 82 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 81 0 1 c81 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t81))

theorem c83 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 83 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 82 0 1 c82 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t82))

theorem c84 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 84 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 83 0 1 c83 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t83))

theorem c85 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 85 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 84 0 1 c84 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t84))

theorem c86 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 86 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 85 0 1 c85 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t85))

theorem c87 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 87 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 86 0 1 c86 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t86))

theorem c88 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 88 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 87 0 1 c87 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t87))

theorem c89 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 89 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 88 0 1 c88 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t88))

theorem c90 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 90 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 89 0 1 c89 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t89))

theorem c91 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 91 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 90 0 1 c90 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t90))

theorem c92 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 92 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 91 0 1 c91 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t91))

theorem c93 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 93 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 92 0 1 c92 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t92))

theorem c94 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 94 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 93 0 1 c93 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t93))

theorem c95 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 95 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 94 0 1 c94 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t94))

theorem c96 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 96 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 95 0 1 c95 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t95))

theorem c97 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 97 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 96 0 1 c96 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t96))

theorem c98 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 98 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 97 0 1 c97 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t97))

theorem c99 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 99 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 98 0 1 c98 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t98))

theorem c100 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 100 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 99 0 1 c99 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t99))

theorem c101 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 101 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 100 0 1 c100 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t100))

theorem c102 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 102 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 101 0 1 c101 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t101))

theorem c103 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 103 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 102 0 1 c102 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t102))

theorem c104 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 104 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 103 0 1 c103 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t103))

theorem c105 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 105 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 104 0 1 c104 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t104))

theorem c106 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 106 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 105 0 1 c105 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t105))

theorem c107 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 107 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 106 0 1 c106 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t106))

theorem c108 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 108 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 107 0 1 c107 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t107))

theorem c109 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 109 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 108 0 1 c108 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t108))

theorem c110 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 110 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 109 0 1 c109 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t109))

theorem c111 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 111 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 110 0 1 c110 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t110))

theorem c112 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 112 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 111 0 1 c111 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t111))

theorem c113 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 113 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 112 0 1 c112 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t112))

theorem c114 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 114 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 113 0 1 c113 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t113))

theorem c115 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 115 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 114 0 1 c114 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t114))

theorem c116 : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 116 = true := @chunkBC_cat LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 115 0 1 c115 (FPTMD.KTcPMNK.chunkBC_KT (FPTMD.chunkBC_of_V t115))

theorem hlen : R.length = 116 := by decide +kernel

theorem chunk_all : chunkBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) R 0 R.length = true := by
  rw [hlen]
  exact c116

theorem tubeU_ok : tubeBC LAY_n3d6s184 CZ909.D3PTMTabPMNKV1.KT (pins LAY_n3d6s184 CS HS) RU = true := FPTMD.tubeBC_of_V (by decide +kernel)

theorem side_ok : sideB NPGLAY.TabPMNKd6V1.tabsu.nK (fun _ => []) R RU = true := by decide +kernel

theorem menu_ok : menuSideB NPGLAY.TabPMNKd6V1.tabsu.specM R = true := by decide +kernel

theorem r0 : sepRB LAY_n3d6s184 (keysOfC LAY_n3d6s184 R) 116 KSM 0 11 = true := (SPSP4.PTK.sepRB_of_c (by rw [← FPTMD.keysOfF_eq]; exact s0))

theorem r1 : sepRB LAY_n3d6s184 (keysOfC LAY_n3d6s184 R) 116 KSM 0 23 = true := @sepRB_cat LAY_n3d6s184 (keysOfC LAY_n3d6s184 R) 116 KSM 11 0 12 r0 (SPSP4.PTK.sepRB_of_c (by rw [← FPTMD.keysOfF_eq]; exact s1))

theorem r2 : sepRB LAY_n3d6s184 (keysOfC LAY_n3d6s184 R) 116 KSM 0 37 = true := @sepRB_cat LAY_n3d6s184 (keysOfC LAY_n3d6s184 R) 116 KSM 23 0 14 r1 (SPSP4.PTK.sepRB_of_c (by rw [← FPTMD.keysOfF_eq]; exact s2))

theorem r3 : sepRB LAY_n3d6s184 (keysOfC LAY_n3d6s184 R) 116 KSM 0 54 = true := @sepRB_cat LAY_n3d6s184 (keysOfC LAY_n3d6s184 R) 116 KSM 37 0 17 r2 (SPSP4.PTK.sepRB_of_c (by rw [← FPTMD.keysOfF_eq]; exact s3))

theorem r4 : sepRB LAY_n3d6s184 (keysOfC LAY_n3d6s184 R) 116 KSM 0 77 = true := @sepRB_cat LAY_n3d6s184 (keysOfC LAY_n3d6s184 R) 116 KSM 54 0 23 r3 (SPSP4.PTK.sepRB_of_c (by rw [← FPTMD.keysOfF_eq]; exact s4))

theorem r5 : sepRB LAY_n3d6s184 (keysOfC LAY_n3d6s184 R) 116 KSM 0 116 = true := @sepRB_cat LAY_n3d6s184 (keysOfC LAY_n3d6s184 R) 116 KSM 77 0 39 r4 (SPSP4.PTK.sepRB_of_c (by rw [← FPTMD.keysOfF_eq]; exact s5))

theorem sep_ok : sepB LAY_n3d6s184 (keysOfC LAY_n3d6s184 R) (pairsOf R.length KSM) = true := by
  rw [hlen]
  exact sepB_pairsOf_of_rows r5

theorem sepS_ok : sepSB LAY_n3d6s184 (keysOfC LAY_n3d6s184 R) (quadsOf R.length KNM SGM) = true := by rw [← FPTMD.keysOfF_eq]; decide +kernel

theorem hks_ok : hksBNX R KSM KNM SGM NPGLAY.TabPMNKd6V1.tabsu.xdT = true := by decide +kernel

theorem lay_ok : LayOK LAY_n3d6s184 := ⟨LAY_n3d6s184_ok, by decide, by decide⟩

/-- the count-free labeled regular family -/
noncomputable def reg :=
  regOfTabNBG (NPGLAY.TabPMNKd6V1.tabsu).toLeafTabNBG lay_ok rfl box_ok rfl R RU side_ok menu_ok chunk_all tubeU_ok rfl KSM KNM SGM sep_ok sepS_ok hks_ok

/-- TEST: the piece, conditional on the count -/
noncomputable def piece (hK : 120 ≤ R.length) : RGK1.D3G.PieceC (D3ASM1.Core.LeadCoreSU 1) :=
  pieceOfTabNBGsu NPGLAY.TabPMNKd6V1.tabsu lay_ok rfl box_ok rfl R RU side_ok menu_ok chunk_all tubeU_ok rfl KSM KNM SGM sep_ok sepS_ok hks_ok hK

end NPGPML.D3PTMT.PMnhB23o64x429o1024x425o512x1o64x1o1024x1o512r1

#print axioms NPGPML.D3PTMT.PMnhB23o64x429o1024x425o512x1o64x1o1024x1o512r1.chunk_all
#print axioms NPGPML.D3PTMT.PMnhB23o64x429o1024x425o512x1o64x1o1024x1o512r1.tubeU_ok
#print axioms NPGPML.D3PTMT.PMnhB23o64x429o1024x425o512x1o64x1o1024x1o512r1.side_ok
#print axioms NPGPML.D3PTMT.PMnhB23o64x429o1024x425o512x1o64x1o1024x1o512r1.sep_ok
#print axioms NPGPML.D3PTMT.PMnhB23o64x429o1024x425o512x1o64x1o1024x1o512r1.sepS_ok
#print axioms NPGPML.D3PTMT.PMnhB23o64x429o1024x425o512x1o64x1o1024x1o512r1.hks_ok
#print axioms NPGPML.D3PTMT.PMnhB23o64x429o1024x425o512x1o64x1o1024x1o512r1.piece
#print axioms NPGPML.D3PTMT.PMnhB23o64x429o1024x425o512x1o64x1o1024x1o512r1.reg
