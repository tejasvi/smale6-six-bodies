import NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.R2V1
import NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.R2V1
import SPSP1.D3PTMJoinNV2
import SPSP1.D3PTMLeafNLiftV1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! # NRL1.J2.B1o32x17o128x13o32x1o32x1o128x1o32.R2.E1o32x17o128x25o64x1o32x1o128x1o64 (gen/emit_join_n_v3.py): the near join piece of base root NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.R2 (108 tubes) and E2 root NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.R2 (12 tubes)
on the joint base of the two boxes (SPSP1.D3PTMJoinNV2.joinPieceNX2, correlated disc check discCB). -/

namespace NRL1.J2.B1o32x17o128x13o32x1o32x1o128x1o32.R2.D3PTMJ.E1o32x17o128x25o64x1o32x1o128x1o64

open PTM PTMCore1 SPSP1.D3PTM

theorem cr0 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 0 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr1 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 1 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr2 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 2 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr3 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 3 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr4 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 4 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr5 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 5 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr6 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 6 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr7 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 7 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr8 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 8 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr9 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 9 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr10 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 10 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr11 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 11 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr12 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 12 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr13 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 13 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr14 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 14 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr15 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 15 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr16 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 16 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr17 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 17 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr18 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 18 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr19 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 19 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr20 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 20 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr21 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 21 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr22 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 22 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr23 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 23 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr24 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 24 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr25 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 25 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr26 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 26 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr27 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 27 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr28 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 28 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr29 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 29 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr30 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 30 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr31 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 31 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr32 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 32 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr33 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 33 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr34 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 34 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr35 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 35 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr36 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 36 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr37 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 37 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr38 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 38 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr39 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 39 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr40 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 40 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr41 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 41 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr42 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 42 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr43 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 43 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr44 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 44 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr45 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 45 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr46 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 46 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr47 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 47 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr48 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 48 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr49 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 49 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr50 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 50 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr51 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 51 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr52 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 52 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr53 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 53 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr54 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 54 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr55 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 55 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr56 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 56 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr57 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 57 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr58 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 58 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr59 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 59 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr60 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 60 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr61 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 61 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr62 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 62 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr63 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 63 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr64 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 64 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr65 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 65 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr66 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 66 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr67 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 67 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr68 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 68 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr69 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 69 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr70 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 70 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr71 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 71 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr72 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 72 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr73 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 73 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr74 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 74 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr75 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 75 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr76 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 76 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr77 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 77 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr78 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 78 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr79 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 79 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr80 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 80 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr81 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 81 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr82 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 82 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr83 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 83 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr84 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 84 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr85 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 85 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr86 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 86 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr87 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 87 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr88 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 88 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr89 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 89 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr90 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 90 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr91 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 91 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr92 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 92 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr93 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 93 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr94 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 94 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr95 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 95 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr96 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 96 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr97 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 97 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr98 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 98 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr99 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 99 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr100 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 100 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr101 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 101 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr102 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 102 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr103 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 103 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr104 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 104 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr105 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 105 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr106 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 106 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cr107 : crossRowB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R 107 LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true := by decide +kernel

theorem cross_ok : crossB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R = true :=
  crossB_of_rows (fun i hi => match i, hi with
    | 0, _ => cr0
    | 1, _ => cr1
    | 2, _ => cr2
    | 3, _ => cr3
    | 4, _ => cr4
    | 5, _ => cr5
    | 6, _ => cr6
    | 7, _ => cr7
    | 8, _ => cr8
    | 9, _ => cr9
    | 10, _ => cr10
    | 11, _ => cr11
    | 12, _ => cr12
    | 13, _ => cr13
    | 14, _ => cr14
    | 15, _ => cr15
    | 16, _ => cr16
    | 17, _ => cr17
    | 18, _ => cr18
    | 19, _ => cr19
    | 20, _ => cr20
    | 21, _ => cr21
    | 22, _ => cr22
    | 23, _ => cr23
    | 24, _ => cr24
    | 25, _ => cr25
    | 26, _ => cr26
    | 27, _ => cr27
    | 28, _ => cr28
    | 29, _ => cr29
    | 30, _ => cr30
    | 31, _ => cr31
    | 32, _ => cr32
    | 33, _ => cr33
    | 34, _ => cr34
    | 35, _ => cr35
    | 36, _ => cr36
    | 37, _ => cr37
    | 38, _ => cr38
    | 39, _ => cr39
    | 40, _ => cr40
    | 41, _ => cr41
    | 42, _ => cr42
    | 43, _ => cr43
    | 44, _ => cr44
    | 45, _ => cr45
    | 46, _ => cr46
    | 47, _ => cr47
    | 48, _ => cr48
    | 49, _ => cr49
    | 50, _ => cr50
    | 51, _ => cr51
    | 52, _ => cr52
    | 53, _ => cr53
    | 54, _ => cr54
    | 55, _ => cr55
    | 56, _ => cr56
    | 57, _ => cr57
    | 58, _ => cr58
    | 59, _ => cr59
    | 60, _ => cr60
    | 61, _ => cr61
    | 62, _ => cr62
    | 63, _ => cr63
    | 64, _ => cr64
    | 65, _ => cr65
    | 66, _ => cr66
    | 67, _ => cr67
    | 68, _ => cr68
    | 69, _ => cr69
    | 70, _ => cr70
    | 71, _ => cr71
    | 72, _ => cr72
    | 73, _ => cr73
    | 74, _ => cr74
    | 75, _ => cr75
    | 76, _ => cr76
    | 77, _ => cr77
    | 78, _ => cr78
    | 79, _ => cr79
    | 80, _ => cr80
    | 81, _ => cr81
    | 82, _ => cr82
    | 83, _ => cr83
    | 84, _ => cr84
    | 85, _ => cr85
    | 86, _ => cr86
    | 87, _ => cr87
    | 88, _ => cr88
    | 89, _ => cr89
    | 90, _ => cr90
    | 91, _ => cr91
    | 92, _ => cr92
    | 93, _ => cr93
    | 94, _ => cr94
    | 95, _ => cr95
    | 96, _ => cr96
    | 97, _ => cr97
    | 98, _ => cr98
    | 99, _ => cr99
    | 100, _ => cr100
    | 101, _ => cr101
    | 102, _ => cr102
    | 103, _ => cr103
    | 104, _ => cr104
    | 105, _ => cr105
    | 106, _ => cr106
    | 107, _ => cr107
    | n + 108, h => absurd h (by rw [NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.hlen]; omega))

/-- the last-coordinate map of the E2 box into the base box, `phi = [c2 - c1, h2]` -/
def PHI : List ℤ := [NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.CS.getD 2 0 - NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.CS.getD 2 0, ((NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.HS.getD 2 0 : ℕ) : ℤ)]

/-- the powers `phi^k`, `k ≤ d` -/
def PW : List (List ℤ) := (List.range (LAY_n3d8s184.d + 1)).map (fun k => Nat.iterate (convL PHI) k [1])

theorem disc_ok : discCB LAY_n3d8s184 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.CS NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.HS NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.RU LAY_n3d8s184 NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.CS NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.HS NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.RU PW = true := by decide +kernel

theorem count_ok : 120 ≤ NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R.length + NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R.length := by
  rw [NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.hlen, NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.hlen]
  all_goals decide

/-- **the joined near piece** (base root + E2 root, count 120) -/
noncomputable def piece : RGK1.D3G.PieceC (CHTail.LC.LeadCoreS 1) :=
  joinPieceNX2 SPSP1.D3PTML.D3PTMTabNV5.tab_n3d8 SPSP1.D3PTML.D3PTMTabNV5.tab_n3d8 NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.lay_ok NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.lay_ok rfl rfl NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.box_ok NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.box_ok rfl rfl
    NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.R NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.RU NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.side_ok NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.menu_ok NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.chunk_all NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.tubeU_ok rfl NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.KSM NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.KNM NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.SGM NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.sep_ok NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.sepS_ok NRL1.Ref2.B1o32x17o128x13o32x1o32x1o128x1o32.D3PTMT.R2.hks_ok
    NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.R NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.RU NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.side_ok NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.menu_ok NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.chunk_all NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.tubeU_ok rfl NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.KSM NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.KNM NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.SGM NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.sep_ok NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.sepS_ok NRL1.E2f1.B1o32x17o128x25o64x1o32x1o128x1o64.D3PTMT.R2.hks_ok
    cross_ok rfl rfl rfl PW disc_ok count_ok

end NRL1.J2.B1o32x17o128x13o32x1o32x1o128x1o32.R2.D3PTMJ.E1o32x17o128x25o64x1o32x1o128x1o64

#print axioms NRL1.J2.B1o32x17o128x13o32x1o32x1o128x1o32.R2.D3PTMJ.E1o32x17o128x25o64x1o32x1o128x1o64.cross_ok
#print axioms NRL1.J2.B1o32x17o128x13o32x1o32x1o128x1o32.R2.D3PTMJ.E1o32x17o128x25o64x1o32x1o128x1o64.disc_ok
#print axioms NRL1.J2.B1o32x17o128x13o32x1o32x1o128x1o32.R2.D3PTMJ.E1o32x17o128x25o64x1o32x1o128x1o64.count_ok
#print axioms NRL1.J2.B1o32x17o128x13o32x1o32x1o128x1o32.R2.D3PTMJ.E1o32x17o128x25o64x1o32x1o128x1o64.piece
