import PVF1L.PVFB101o512x41o256x25o64x1o512x1o256x1o64r2Ch0V1
import PVF1L.PVFB101o512x41o256x25o64x1o512x1o256x1o64r2Ch1V1
import PVF1L.PVFB101o512x41o256x25o64x1o512x1o256x1o64r2Ch2V1
import PVF1L.PVFB101o512x41o256x25o64x1o512x1o256x1o64r2Ch3V1
import PVF1L.PVFB101o512x41o256x25o64x1o512x1o256x1o64r2Ch4V1
import PVF1L.PVFB101o512x41o256x25o64x1o512x1o256x1o64r2Ch5V1
import PVF1L.PVFB101o512x41o256x25o64x1o512x1o256x1o64r2Ch6V1
import PVF1L.PVFB101o512x41o256x25o64x1o512x1o256x1o64r2Ch7V1
import PVF1L.PVFB101o512x41o256x25o64x1o512x1o256x1o64r2Sep0V1
import PVF1L.PVFB101o512x41o256x25o64x1o512x1o256x1o64r2Sep1V1
import PVF1L.PVFB101o512x41o256x25o64x1o512x1o256x1o64r2Sep2V1
import PVF1L.PVFB101o512x41o256x25o64x1o512x1o256x1o64r2Sep3V1
import PVF1L.PVFB101o512x41o256x25o64x1o512x1o256x1o64r2Sep4V1
import PVF1L.PVFB101o512x41o256x25o64x1o512x1o256x1o64r2Sep5V1
import PVF1L.PVFB101o512x41o256x25o64x1o512x1o256x1o64r2Sep6V1
import PVF1L.PVFB101o512x41o256x25o64x1o512x1o256x1o64r2Sep7V1
import PVF1L.PVFB101o512x41o256x25o64x1o512x1o256x1o64r2Sep8V1
import PVF1L.PVFB101o512x41o256x25o64x1o512x1o256x1o64r2Sep9V1
import PVF1L.PVFB101o512x41o256x25o64x1o512x1o256x1o64r2Sep10V1
import PVF1L.PVFB101o512x41o256x25o64x1o512x1o256x1o64r2Sep11V1
import SPSP1.D3PTMLeafNBGV2

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! # PVF1L.PVFB101o512x41o256x25o64x1o512x1o256x1o64r2V1 (gen/emit_tab_leaf_v9.py): the angsu piece of far root 2 of rec_b_101o512_41o256_25o64_1o512_1o256_1o64.json -/

namespace PVF1L.D3PTMT.PVFB101o512x41o256x25o64x1o512x1o256x1o64r2

open PTM PTMCore1 SPSP1.D3PTM

theorem c1 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 1 = true := t0

theorem c2 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 2 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 1 0 1 c1 t1

theorem c3 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 3 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 2 0 1 c2 t2

theorem c4 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 4 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 3 0 1 c3 t3

theorem c5 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 5 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 4 0 1 c4 t4

theorem c6 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 6 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 5 0 1 c5 t5

theorem c7 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 7 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 6 0 1 c6 t6

theorem c8 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 8 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 7 0 1 c7 t7

theorem c9 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 9 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 8 0 1 c8 t8

theorem c10 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 10 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 9 0 1 c9 t9

theorem c11 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 11 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 10 0 1 c10 t10

theorem c12 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 12 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 11 0 1 c11 t11

theorem c13 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 13 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 12 0 1 c12 t12

theorem c14 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 14 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 13 0 1 c13 t13

theorem c15 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 15 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 14 0 1 c14 t14

theorem c16 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 16 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 15 0 1 c15 t15

theorem c17 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 17 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 16 0 1 c16 t16

theorem c18 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 18 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 17 0 1 c17 t17

theorem c19 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 19 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 18 0 1 c18 t18

theorem c20 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 20 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 19 0 1 c19 t19

theorem c21 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 21 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 20 0 1 c20 t20

theorem c22 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 22 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 21 0 1 c21 t21

theorem c23 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 23 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 22 0 1 c22 t22

theorem c24 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 24 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 23 0 1 c23 t23

theorem c25 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 25 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 24 0 1 c24 t24

theorem c26 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 26 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 25 0 1 c25 t25

theorem c27 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 27 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 26 0 1 c26 t26

theorem c28 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 28 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 27 0 1 c27 t27

theorem c29 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 29 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 28 0 1 c28 t28

theorem c30 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 30 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 29 0 1 c29 t29

theorem c31 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 31 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 30 0 1 c30 t30

theorem c32 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 32 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 31 0 1 c31 t31

theorem c33 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 33 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 32 0 1 c32 t32

theorem c34 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 34 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 33 0 1 c33 t33

theorem c35 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 35 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 34 0 1 c34 t34

theorem c36 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 36 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 35 0 1 c35 t35

theorem c37 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 37 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 36 0 1 c36 t36

theorem c38 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 38 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 37 0 1 c37 t37

theorem c39 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 39 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 38 0 1 c38 t38

theorem c40 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 40 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 39 0 1 c39 t39

theorem c41 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 41 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 40 0 1 c40 t40

theorem c42 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 42 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 41 0 1 c41 t41

theorem c43 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 43 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 42 0 1 c42 t42

theorem c44 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 44 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 43 0 1 c43 t43

theorem c45 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 45 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 44 0 1 c44 t44

theorem c46 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 46 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 45 0 1 c45 t45

theorem c47 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 47 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 46 0 1 c46 t46

theorem c48 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 48 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 47 0 1 c47 t47

theorem c49 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 49 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 48 0 1 c48 t48

theorem c50 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 50 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 49 0 1 c49 t49

theorem c51 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 51 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 50 0 1 c50 t50

theorem c52 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 52 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 51 0 1 c51 t51

theorem c53 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 53 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 52 0 1 c52 t52

theorem c54 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 54 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 53 0 1 c53 t53

theorem c55 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 55 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 54 0 1 c54 t54

theorem c56 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 56 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 55 0 1 c55 t55

theorem c57 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 57 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 56 0 1 c56 t56

theorem c58 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 58 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 57 0 1 c57 t57

theorem c59 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 59 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 58 0 1 c58 t58

theorem c60 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 60 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 59 0 1 c59 t59

theorem c61 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 61 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 60 0 1 c60 t60

theorem c62 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 62 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 61 0 1 c61 t61

theorem c63 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 63 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 62 0 1 c62 t62

theorem c64 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 64 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 63 0 1 c63 t63

theorem c65 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 65 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 64 0 1 c64 t64

theorem c66 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 66 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 65 0 1 c65 t65

theorem c67 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 67 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 66 0 1 c66 t66

theorem c68 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 68 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 67 0 1 c67 t67

theorem c69 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 69 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 68 0 1 c68 t68

theorem c70 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 70 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 69 0 1 c69 t69

theorem c71 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 71 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 70 0 1 c70 t70

theorem c72 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 72 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 71 0 1 c71 t71

theorem c73 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 73 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 72 0 1 c72 t72

theorem c74 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 74 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 73 0 1 c73 t73

theorem c75 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 75 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 74 0 1 c74 t74

theorem c76 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 76 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 75 0 1 c75 t75

theorem c77 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 77 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 76 0 1 c76 t76

theorem c78 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 78 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 77 0 1 c77 t77

theorem c79 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 79 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 78 0 1 c78 t78

theorem c80 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 80 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 79 0 1 c79 t79

theorem c81 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 81 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 80 0 1 c80 t80

theorem c82 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 82 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 81 0 1 c81 t81

theorem c83 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 83 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 82 0 1 c82 t82

theorem c84 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 84 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 83 0 1 c83 t83

theorem c85 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 85 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 84 0 1 c84 t84

theorem c86 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 86 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 85 0 1 c85 t85

theorem c87 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 87 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 86 0 1 c86 t86

theorem c88 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 88 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 87 0 1 c87 t87

theorem c89 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 89 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 88 0 1 c88 t88

theorem c90 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 90 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 89 0 1 c89 t89

theorem c91 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 91 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 90 0 1 c90 t90

theorem c92 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 92 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 91 0 1 c91 t91

theorem c93 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 93 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 92 0 1 c92 t92

theorem c94 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 94 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 93 0 1 c93 t93

theorem c95 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 95 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 94 0 1 c94 t94

theorem c96 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 96 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 95 0 1 c95 t95

theorem c97 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 97 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 96 0 1 c96 t96

theorem c98 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 98 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 97 0 1 c97 t97

theorem c99 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 99 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 98 0 1 c98 t98

theorem c100 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 100 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 99 0 1 c99 t99

theorem c101 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 101 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 100 0 1 c100 t100

theorem c102 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 102 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 101 0 1 c101 t101

theorem c103 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 103 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 102 0 1 c102 t102

theorem c104 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 104 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 103 0 1 c103 t103

theorem c105 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 105 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 104 0 1 c104 t104

theorem c106 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 106 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 105 0 1 c105 t105

theorem c107 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 107 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 106 0 1 c106 t106

theorem c108 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 108 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 107 0 1 c107 t107

theorem c109 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 109 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 108 0 1 c108 t108

theorem c110 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 110 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 109 0 1 c109 t109

theorem c111 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 111 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 110 0 1 c110 t110

theorem c112 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 112 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 111 0 1 c111 t111

theorem c113 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 113 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 112 0 1 c112 t112

theorem c114 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 114 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 113 0 1 c113 t113

theorem c115 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 115 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 114 0 1 c114 t114

theorem c116 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 116 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 115 0 1 c115 t115

theorem c117 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 117 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 116 0 1 c116 t116

theorem c118 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 118 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 117 0 1 c117 t117

theorem c119 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 119 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 118 0 1 c118 t118

theorem c120 : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 120 = true := @chunkBC_cat LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 119 0 1 c119 t119

theorem hlen : R.length = 120 := by decide +kernel

theorem chunk_all : chunkBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) R 0 R.length = true := by
  rw [hlen]
  exact c120

theorem tubeU_ok : tubeBC LAY_n3d8s184 PMVC1.D3PTML.D3PTMTabPMVC2V1.KT (pins LAY_n3d8s184 CS HS) RU = true := by decide +kernel

theorem side_ok : sideB PMVC1.D3PTML.D3PTMTabPMVC2V1.tabsu_n3d8.nK (fun _ => []) R RU = true := by decide +kernel

theorem menu_ok : menuSideB PMVC1.D3PTML.D3PTMTabPMVC2V1.tabsu_n3d8.specM R = true := by decide +kernel

theorem r0 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 1 = true := s0

theorem r1 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 2 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 1 0 1 r0 s1

theorem r2 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 3 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 2 0 1 r1 s2

theorem r3 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 4 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 3 0 1 r2 s3

theorem r4 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 5 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 4 0 1 r3 s4

theorem r5 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 6 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 5 0 1 r4 s5

theorem r6 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 7 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 6 0 1 r5 s6

theorem r7 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 8 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 7 0 1 r6 s7

theorem r8 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 9 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 8 0 1 r7 s8

theorem r9 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 10 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 9 0 1 r8 s9

theorem r10 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 11 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 10 0 1 r9 s10

theorem r11 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 12 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 11 0 1 r10 s11

theorem r12 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 13 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 12 0 1 r11 s12

theorem r13 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 14 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 13 0 1 r12 s13

theorem r14 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 15 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 14 0 1 r13 s14

theorem r15 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 16 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 15 0 1 r14 s15

theorem r16 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 17 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 16 0 1 r15 s16

theorem r17 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 18 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 17 0 1 r16 s17

theorem r18 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 19 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 18 0 1 r17 s18

theorem r19 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 20 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 19 0 1 r18 s19

theorem r20 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 21 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 20 0 1 r19 s20

theorem r21 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 22 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 21 0 1 r20 s21

theorem r22 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 23 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 22 0 1 r21 s22

theorem r23 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 24 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 23 0 1 r22 s23

theorem r24 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 25 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 24 0 1 r23 s24

theorem r25 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 26 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 25 0 1 r24 s25

theorem r26 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 27 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 26 0 1 r25 s26

theorem r27 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 28 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 27 0 1 r26 s27

theorem r28 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 29 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 28 0 1 r27 s28

theorem r29 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 30 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 29 0 1 r28 s29

theorem r30 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 31 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 30 0 1 r29 s30

theorem r31 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 32 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 31 0 1 r30 s31

theorem r32 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 33 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 32 0 1 r31 s32

theorem r33 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 34 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 33 0 1 r32 s33

theorem r34 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 35 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 34 0 1 r33 s34

theorem r35 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 36 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 35 0 1 r34 s35

theorem r36 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 37 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 36 0 1 r35 s36

theorem r37 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 38 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 37 0 1 r36 s37

theorem r38 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 39 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 38 0 1 r37 s38

theorem r39 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 40 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 39 0 1 r38 s39

theorem r40 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 41 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 40 0 1 r39 s40

theorem r41 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 42 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 41 0 1 r40 s41

theorem r42 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 43 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 42 0 1 r41 s42

theorem r43 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 44 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 43 0 1 r42 s43

theorem r44 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 45 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 44 0 1 r43 s44

theorem r45 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 46 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 45 0 1 r44 s45

theorem r46 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 47 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 46 0 1 r45 s46

theorem r47 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 48 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 47 0 1 r46 s47

theorem r48 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 49 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 48 0 1 r47 s48

theorem r49 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 50 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 49 0 1 r48 s49

theorem r50 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 51 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 50 0 1 r49 s50

theorem r51 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 52 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 51 0 1 r50 s51

theorem r52 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 53 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 52 0 1 r51 s52

theorem r53 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 54 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 53 0 1 r52 s53

theorem r54 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 55 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 54 0 1 r53 s54

theorem r55 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 56 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 55 0 1 r54 s55

theorem r56 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 57 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 56 0 1 r55 s56

theorem r57 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 58 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 57 0 1 r56 s57

theorem r58 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 59 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 58 0 1 r57 s58

theorem r59 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 60 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 59 0 1 r58 s59

theorem r60 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 61 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 60 0 1 r59 s60

theorem r61 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 62 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 61 0 1 r60 s61

theorem r62 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 63 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 62 0 1 r61 s62

theorem r63 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 64 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 63 0 1 r62 s63

theorem r64 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 65 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 64 0 1 r63 s64

theorem r65 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 66 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 65 0 1 r64 s65

theorem r66 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 67 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 66 0 1 r65 s66

theorem r67 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 68 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 67 0 1 r66 s67

theorem r68 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 69 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 68 0 1 r67 s68

theorem r69 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 70 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 69 0 1 r68 s69

theorem r70 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 71 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 70 0 1 r69 s70

theorem r71 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 72 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 71 0 1 r70 s71

theorem r72 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 73 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 72 0 1 r71 s72

theorem r73 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 74 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 73 0 1 r72 s73

theorem r74 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 75 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 74 0 1 r73 s74

theorem r75 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 76 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 75 0 1 r74 s75

theorem r76 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 77 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 76 0 1 r75 s76

theorem r77 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 78 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 77 0 1 r76 s77

theorem r78 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 79 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 78 0 1 r77 s78

theorem r79 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 80 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 79 0 1 r78 s79

theorem r80 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 81 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 80 0 1 r79 s80

theorem r81 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 82 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 81 0 1 r80 s81

theorem r82 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 83 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 82 0 1 r81 s82

theorem r83 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 84 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 83 0 1 r82 s83

theorem r84 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 85 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 84 0 1 r83 s84

theorem r85 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 86 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 85 0 1 r84 s85

theorem r86 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 87 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 86 0 1 r85 s86

theorem r87 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 88 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 87 0 1 r86 s87

theorem r88 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 89 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 88 0 1 r87 s88

theorem r89 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 90 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 89 0 1 r88 s89

theorem r90 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 91 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 90 0 1 r89 s90

theorem r91 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 92 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 91 0 1 r90 s91

theorem r92 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 93 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 92 0 1 r91 s92

theorem r93 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 94 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 93 0 1 r92 s93

theorem r94 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 95 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 94 0 1 r93 s94

theorem r95 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 96 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 95 0 1 r94 s95

theorem r96 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 97 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 96 0 1 r95 s96

theorem r97 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 98 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 97 0 1 r96 s97

theorem r98 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 99 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 98 0 1 r97 s98

theorem r99 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 100 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 99 0 1 r98 s99

theorem r100 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 101 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 100 0 1 r99 s100

theorem r101 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 102 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 101 0 1 r100 s101

theorem r102 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 103 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 102 0 1 r101 s102

theorem r103 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 104 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 103 0 1 r102 s103

theorem r104 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 105 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 104 0 1 r103 s104

theorem r105 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 106 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 105 0 1 r104 s105

theorem r106 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 107 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 106 0 1 r105 s106

theorem r107 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 108 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 107 0 1 r106 s107

theorem r108 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 109 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 108 0 1 r107 s108

theorem r109 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 110 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 109 0 1 r108 s109

theorem r110 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 111 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 110 0 1 r109 s110

theorem r111 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 112 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 111 0 1 r110 s111

theorem r112 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 113 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 112 0 1 r111 s112

theorem r113 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 114 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 113 0 1 r112 s113

theorem r114 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 115 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 114 0 1 r113 s114

theorem r115 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 116 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 115 0 1 r114 s115

theorem r116 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 117 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 116 0 1 r115 s116

theorem r117 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 118 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 117 0 1 r116 s117

theorem r118 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 119 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 118 0 1 r117 s118

theorem r119 : sepRB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 0 120 = true := @sepRB_cat LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) 120 KSM 119 0 1 r118 s119

theorem sep_ok : sepB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) (pairsOf R.length KSM) = true := by
  rw [hlen]
  exact sepB_pairsOf_of_rows r119

theorem sepS_ok : sepSB LAY_n3d8s184 (keysOfC LAY_n3d8s184 R) (quadsOf R.length KNM SGM) = true := by decide +kernel

theorem hks_ok : hksBNX R KSM KNM SGM PMVC1.D3PTML.D3PTMTabPMVC2V1.tabsu_n3d8.xdT = true := by decide +kernel

theorem lay_ok : LayOK LAY_n3d8s184 := ⟨LAY_n3d8s184_ok, by decide, by decide⟩

/-- the count-free label regular family over the table base system -/
noncomputable def reg :=
  regOfTabNBG (PMVC1.D3PTML.D3PTMTabPMVC2V1.tabsu_n3d8).toLeafTabNBG lay_ok rfl box_ok rfl R RU side_ok menu_ok chunk_all tubeU_ok rfl KSM KNM SGM sep_ok sepS_ok hks_ok

theorem count_ok : 120 ≤ R.length := by
  rw [hlen]
  all_goals decide

noncomputable def piece : RGK1.D3G.PieceC (D3ASM1.Core.LeadCoreSU 1) :=
  pieceOfTabNBGsu PMVC1.D3PTML.D3PTMTabPMVC2V1.tabsu_n3d8 lay_ok rfl box_ok rfl R RU side_ok menu_ok chunk_all tubeU_ok rfl KSM KNM SGM sep_ok sepS_ok hks_ok count_ok

end PVF1L.D3PTMT.PVFB101o512x41o256x25o64x1o512x1o256x1o64r2

#print axioms PVF1L.D3PTMT.PVFB101o512x41o256x25o64x1o512x1o256x1o64r2.chunk_all
#print axioms PVF1L.D3PTMT.PVFB101o512x41o256x25o64x1o512x1o256x1o64r2.tubeU_ok
#print axioms PVF1L.D3PTMT.PVFB101o512x41o256x25o64x1o512x1o256x1o64r2.side_ok
#print axioms PVF1L.D3PTMT.PVFB101o512x41o256x25o64x1o512x1o256x1o64r2.sep_ok
#print axioms PVF1L.D3PTMT.PVFB101o512x41o256x25o64x1o512x1o256x1o64r2.sepS_ok
#print axioms PVF1L.D3PTMT.PVFB101o512x41o256x25o64x1o512x1o256x1o64r2.hks_ok
#print axioms PVF1L.D3PTMT.PVFB101o512x41o256x25o64x1o512x1o256x1o64r2.piece
#print axioms PVF1L.D3PTMT.PVFB101o512x41o256x25o64x1o512x1o256x1o64r2.reg
