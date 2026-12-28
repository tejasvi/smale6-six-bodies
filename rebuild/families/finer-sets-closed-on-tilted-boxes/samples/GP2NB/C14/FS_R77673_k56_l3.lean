import GP2NB.C14.FS_R77673_k56_l3.E
import GP2NB.PStarCoreV1

/-! # GP2NB.C14.FS_R77673_k56_l3 (gPathH2, 2026-12-25; input 3, hD, row 77673 of 1007/1): **the finer set `FS.R77673.k56.l3` lies in `KW .two`, with its sign partners**
Side N and side S but for one box: 57 tiles (`GP2NB.C14.FS_R77673_k56_l3.E`); that box, at the face `1 / rho2 = 0`: the limit theorem `GP2NB.PStarCoreV1.limit` (engine and pieces: w_hd_ab1, network and end: gPathH2). Standard axioms only. -/

namespace GP2NB.C14.FS_R77673_k56_l3

/-- **the finer set `FS.R77673.k56.l3`** -/
theorem kw (hEq : GBRest.EdgeClosed GBRest.EqCubesReg) : RTHD1.InKW .two (FPK.FS.FSet HDP1.Ch.m1k0.ch FPK.YD.R77673.M0.p1 FPK.YD.R77673.M0.h1 FPK.YD.R77673.M0.c1) :=
  GP2NB.C14.FS_R77673_k56_l3.E.kw_of GP2NB.PStarCoreV1.limit hEq

end GP2NB.C14.FS_R77673_k56_l3

#print axioms GP2NB.C14.FS_R77673_k56_l3.kw
