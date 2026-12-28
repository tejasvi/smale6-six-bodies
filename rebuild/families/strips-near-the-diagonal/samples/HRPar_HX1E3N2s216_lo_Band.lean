import HpureHRParDefs_v1
import HRPar_HX1E3N2s216_lo_e3_s000

set_option Elab.async false

namespace HRPar_HX1E3N2s216_lo_Band
open L8B.F1.Iv L8B.F1.Geo HpureTM3ProtoV3 HpureHRParDefsV1

def e3_tree : HRParTree E3UParLeaf := HRPar_HX1E3N2s216_lo_e3_s000.tr_0
theorem e3_ok : e3_tree.checkCover checkE3UPar (1020031160299843366158336) (1024753526782713011372032) (14462247353788288466944) (118059162071741130342400) = true :=
  HRPar_HX1E3N2s216_lo_e3_s000.tr_0_ok


end HRPar_HX1E3N2s216_lo_Band
