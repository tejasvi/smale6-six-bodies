import W4E1Q.r6k00aabaz.Q0_1
import HpG354L.TubeMasterV1

set_option autoImplicit false

/-! W4-E1 extras wrapper (gbipbnd5h1, py/e1_emit_v1.py): the QMix composite tube of the sigma-fold pair of box r6k00aabaz
on [27/512, 59/1024] x [143/64, 9/4] in the form of hpLB4x's gen_disch_extra_v1 (ValidTubeIS4 on literal 2^80 box ints). -/

namespace W4E1Q.r6k00aabaz.X

def xLo : Int := 63751947518740210384896
def xHi : Int := 69654905622327266902016
def yLo : Int := 2701193628201437062234112
def yHi : Int := 2720083094132915643088896

theorem valid4 : HpG354L.TubeMasterV1.ValidTubeIS4 (63751947518740210384896) (69654905622327266902016) (2701193628201437062234112) (2720083094132915643088896) W4E1Q.r6k00aabaz.Q0_1.U :=
  W4E1Q.r6k00aabaz.Q0_1.validU

end W4E1Q.r6k00aabaz.X

#print axioms W4E1Q.r6k00aabaz.X.valid4
