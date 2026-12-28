import TTRFar1.SW.TwinW
import TWC_C1XY_xM23_yP3_h5_c1445x175b_L0_D
namespace TTRFar1.CWC.C1XY_xM23_yP3_h5_c1445x175b.L0
open TTR41CX.T1 Smale6AllMasses.C41PfaffOps Smale6AllMasses.C41Case1Ops Smale6AllMasses.C41Case1XTOps TTRFar1.SW TTRFar1.CWC.C1XY_xM23_yP3_h5_c1445x175b
open TTRFar1.CL2 (SgKill PatKill BrCert CellCert CellTree ptSh)
open TTRFar1.CL3 (PairFac NodeCert ClusterCert pt0 checkCLLoc)
theorem okS : checkCLStructW c1P c1K c1Kd c1S3h x0 y0 dx dy bc dc clsAll cl = true := TTRFar1.SW.TwS.ok (by decide +kernel)
end TTRFar1.CWC.C1XY_xM23_yP3_h5_c1445x175b.L0
