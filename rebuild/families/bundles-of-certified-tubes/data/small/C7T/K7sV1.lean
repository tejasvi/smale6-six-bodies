import C7T.SfmV2
import KCOLL.DBLE0V1
import FCL.Ev.N0S10B00000
import FCL.Ev.N0S10B00009
import FCL.Ev.N0S12B00001
import FCL.Ev.N0S12B00002
import FCL.Ev.N0S12B00003
import FCL.Ev.N0S14B00001
import FCL.Ev.N0S16B00005
import FCL.Ev.N0S16B00007
import FCL.Ev.N0S17B00006
import FCL.Ev.N0S17B00007
import FCL.Ev.N0S17B00010
import FCL.Ev.N0S17B00011
import FCL.Ev.N0S18B00011
import FCL.Ev.N0S19B00000
import FCL.Ev.N0S19B00003
import FCL.Ev.N0S19B00004
import FCL.Ev.N0S19B00005
import FCL.Ev.N0S19B00009
import FCL.Ev.N0S19B00010
import FCL.Ev.N0S20B00004
import FCL.Ev.N0S21B00006
import FCL.Ev.N0S3B00006
import FCL.Ev.N0S6B00003
import FCL.Ev.N0S6B00004
import FCL.Ev.N0S6B00010
import FCL.Ev.N0S7B00010
import FCL.Ev.N0S7B00011
import FCL.Ev.N0S8B00000
import FCL.Ev.N0S9B00003
import FCL.Ev.N0S9B00006
import FCL.Ev.N0S9B00007
import FCL.Ev.N0S9B00011

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-!
# C7T.K7sV1 (c1pSeam1, 2026-12-23, py/gen_k7s_v1.py): the 48 class 0 sides of the named statement K7S lie in the c7 window

**`k7s_sub`**: for every side `p` of `DBLE0.K7SL` (cnTail2, KCOLL.DBLE0V1) the zeros `p.1.zside p.2` lie in `C7T.Win7` (24 solutions of the seam set N0S, chart SFM, two tubes each).
**`k7s_of`**: a leaf of class 0 on every set of blocks inside `Win7` gives `DBLE0.K7S T`. No theorem on kind c7 is imported here. Generated; standard axioms only.
-/

noncomputable section

open MixTMKitsW192

namespace C7T

/-- the zeros of a side lie in the window -/
def InWin (p : KCOLL.Tube × Bool) : Prop := p.1.zside p.2 ⊆ Win7

theorem s_N0S10C000009 : InWin (KCOLL.N0.A001.t_N0S10C000009, true) :=
  zside_sub KCOLL.N0.A001.t_N0S10C000009 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S10B00000.N0S10C000009.R) (fun q y h1 h2 => EKSL.Ev.N0S10B00000.N0S10C000009.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) true

theorem s_N0S10C000236 : InWin (KCOLL.N0.A002.t_N0S10C000236, false) :=
  zside_sub KCOLL.N0.A002.t_N0S10C000236 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S10B00009.N0S10C000236.R) (fun q y h1 h2 => EKSL.Ev.N0S10B00009.N0S10C000236.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) false

theorem s_N0S10C000247 : InWin (KCOLL.N0.A002.t_N0S10C000247, false) :=
  zside_sub KCOLL.N0.A002.t_N0S10C000247 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S10B00009.N0S10C000247.R) (fun q y h1 h2 => EKSL.Ev.N0S10B00009.N0S10C000247.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) false

theorem s_N0S12C000044 : InWin (KCOLL.N0.A003.t_N0S12C000044, true) :=
  zside_sub KCOLL.N0.A003.t_N0S12C000044 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S12B00001.N0S12C000044.R) (fun q y h1 h2 => EKSL.Ev.N0S12B00001.N0S12C000044.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) true

theorem s_N0S12C000055 : InWin (KCOLL.N0.A003.t_N0S12C000055, true) :=
  zside_sub KCOLL.N0.A003.t_N0S12C000055 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S12B00002.N0S12C000055.R) (fun q y h1 h2 => EKSL.Ev.N0S12B00002.N0S12C000055.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) true

theorem s_N0S12C000076 : InWin (KCOLL.N0.A003.t_N0S12C000076, false) :=
  zside_sub KCOLL.N0.A003.t_N0S12C000076 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S12B00003.N0S12C000076.R) (fun q y h1 h2 => EKSL.Ev.N0S12B00003.N0S12C000076.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) false

theorem s_N0S12C000087 : InWin (KCOLL.N0.A003.t_N0S12C000087, false) :=
  zside_sub KCOLL.N0.A003.t_N0S12C000087 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S12B00003.N0S12C000087.R) (fun q y h1 h2 => EKSL.Ev.N0S12B00003.N0S12C000087.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) false

theorem s_N0S14C000038 : InWin (KCOLL.N0.A006.t_N0S14C000038, true) :=
  zside_sub KCOLL.N0.A006.t_N0S14C000038 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S14B00001.N0S14C000038.R) (fun q y h1 h2 => EKSL.Ev.N0S14B00001.N0S14C000038.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) true

theorem s_N0S14C000027 : InWin (KCOLL.N0.A006.t_N0S14C000027, true) :=
  zside_sub KCOLL.N0.A006.t_N0S14C000027 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S14B00001.N0S14C000027.R) (fun q y h1 h2 => EKSL.Ev.N0S14B00001.N0S14C000027.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) true

theorem s_N0S16C000125 : InWin (KCOLL.N0.A008.t_N0S16C000125, false) :=
  zside_sub KCOLL.N0.A008.t_N0S16C000125 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S16B00005.N0S16C000125.R) (fun q y h1 h2 => EKSL.Ev.N0S16B00005.N0S16C000125.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) false

theorem s_N0S16C000136 : InWin (KCOLL.N0.A008.t_N0S16C000136, false) :=
  zside_sub KCOLL.N0.A008.t_N0S16C000136 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S16B00005.N0S16C000136.R) (fun q y h1 h2 => EKSL.Ev.N0S16B00005.N0S16C000136.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) false

theorem s_N0S16C000185 : InWin (KCOLL.N0.A009.t_N0S16C000185, false) :=
  zside_sub KCOLL.N0.A009.t_N0S16C000185 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S16B00007.N0S16C000185.R) (fun q y h1 h2 => EKSL.Ev.N0S16B00007.N0S16C000185.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) false

theorem s_N0S16C000196 : InWin (KCOLL.N0.A009.t_N0S16C000196, false) :=
  zside_sub KCOLL.N0.A009.t_N0S16C000196 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S16B00007.N0S16C000196.R) (fun q y h1 h2 => EKSL.Ev.N0S16B00007.N0S16C000196.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) false

theorem s_N0S17C000168 : InWin (KCOLL.N0.A010.t_N0S17C000168, true) :=
  zside_sub KCOLL.N0.A010.t_N0S17C000168 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S17B00006.N0S17C000168.R) (fun q y h1 h2 => EKSL.Ev.N0S17B00006.N0S17C000168.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) true

theorem s_N0S17C000179 : InWin (KCOLL.N0.A010.t_N0S17C000179, true) :=
  zside_sub KCOLL.N0.A010.t_N0S17C000179 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S17B00007.N0S17C000179.R) (fun q y h1 h2 => EKSL.Ev.N0S17B00007.N0S17C000179.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) true

theorem s_N0S17C000270 : InWin (KCOLL.N0.A010.t_N0S17C000270, true) :=
  zside_sub KCOLL.N0.A010.t_N0S17C000270 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S17B00010.N0S17C000270.R) (fun q y h1 h2 => EKSL.Ev.N0S17B00010.N0S17C000270.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) true

theorem s_N0S17C000281 : InWin (KCOLL.N0.A010.t_N0S17C000281, true) :=
  zside_sub KCOLL.N0.A010.t_N0S17C000281 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S17B00011.N0S17C000281.R) (fun q y h1 h2 => EKSL.Ev.N0S17B00011.N0S17C000281.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) true

theorem s_N0S18C000276 : InWin (KCOLL.N0.A011.t_N0S18C000276, false) :=
  zside_sub KCOLL.N0.A011.t_N0S18C000276 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S18B00011.N0S18C000276.R) (fun q y h1 h2 => EKSL.Ev.N0S18B00011.N0S18C000276.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) false

theorem s_N0S18C000287 : InWin (KCOLL.N0.A011.t_N0S18C000287, false) :=
  zside_sub KCOLL.N0.A011.t_N0S18C000287 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S18B00011.N0S18C000287.R) (fun q y h1 h2 => EKSL.Ev.N0S18B00011.N0S18C000287.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) false

theorem s_N0S18C000295 : InWin (KCOLL.N0.A011.t_N0S18C000295, false) :=
  zside_sub KCOLL.N0.A011.t_N0S18C000295 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S18B00011.N0S18C000295.R) (fun q y h1 h2 => EKSL.Ev.N0S18B00011.N0S18C000295.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) false

theorem s_N0S19C000006 : InWin (KCOLL.N0.A012.t_N0S19C000006, false) :=
  zside_sub KCOLL.N0.A012.t_N0S19C000006 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S19B00000.N0S19C000006.R) (fun q y h1 h2 => EKSL.Ev.N0S19B00000.N0S19C000006.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) false

theorem s_N0S19C000090 : InWin (KCOLL.N0.A012.t_N0S19C000090, false) :=
  zside_sub KCOLL.N0.A012.t_N0S19C000090 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S19B00003.N0S19C000090.R) (fun q y h1 h2 => EKSL.Ev.N0S19B00003.N0S19C000090.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) false

theorem s_N0S19C000079 : InWin (KCOLL.N0.A012.t_N0S19C000079, false) :=
  zside_sub KCOLL.N0.A012.t_N0S19C000079 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S19B00003.N0S19C000079.R) (fun q y h1 h2 => EKSL.Ev.N0S19B00003.N0S19C000079.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) false

theorem s_N0S19C000123 : InWin (KCOLL.N0.A012.t_N0S19C000123, true) :=
  zside_sub KCOLL.N0.A012.t_N0S19C000123 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S19B00004.N0S19C000123.R) (fun q y h1 h2 => EKSL.Ev.N0S19B00004.N0S19C000123.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) true

theorem s_N0S19C000134 : InWin (KCOLL.N0.A012.t_N0S19C000134, true) :=
  zside_sub KCOLL.N0.A012.t_N0S19C000134 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S19B00005.N0S19C000134.R) (fun q y h1 h2 => EKSL.Ev.N0S19B00005.N0S19C000134.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) true

theorem s_N0S19C000249 : InWin (KCOLL.N0.A012.t_N0S19C000249, false) :=
  zside_sub KCOLL.N0.A012.t_N0S19C000249 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S19B00009.N0S19C000249.R) (fun q y h1 h2 => EKSL.Ev.N0S19B00009.N0S19C000249.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) false

theorem s_N0S19C000260 : InWin (KCOLL.N0.A013.t_N0S19C000260, false) :=
  zside_sub KCOLL.N0.A013.t_N0S19C000260 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S19B00010.N0S19C000260.R) (fun q y h1 h2 => EKSL.Ev.N0S19B00010.N0S19C000260.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) false

theorem s_N0S20C000113 : InWin (KCOLL.N0.A014.t_N0S20C000113, false) :=
  zside_sub KCOLL.N0.A014.t_N0S20C000113 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S20B00004.N0S20C000113.R) (fun q y h1 h2 => EKSL.Ev.N0S20B00004.N0S20C000113.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) false

theorem s_N0S20C000102 : InWin (KCOLL.N0.A014.t_N0S20C000102, false) :=
  zside_sub KCOLL.N0.A014.t_N0S20C000102 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S20B00004.N0S20C000102.R) (fun q y h1 h2 => EKSL.Ev.N0S20B00004.N0S20C000102.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) false

theorem s_N0S21C000160 : InWin (KCOLL.N0.A016.t_N0S21C000160, true) :=
  zside_sub KCOLL.N0.A016.t_N0S21C000160 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S21B00006.N0S21C000160.R) (fun q y h1 h2 => EKSL.Ev.N0S21B00006.N0S21C000160.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) true

theorem s_N0S21C000171 : InWin (KCOLL.N0.A016.t_N0S21C000171, true) :=
  zside_sub KCOLL.N0.A016.t_N0S21C000171 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S21B00006.N0S21C000171.R) (fun q y h1 h2 => EKSL.Ev.N0S21B00006.N0S21C000171.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) true

theorem s_N0S3C000163 : InWin (KCOLL.N0.A018.t_N0S3C000163, false) :=
  zside_sub KCOLL.N0.A018.t_N0S3C000163 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S3B00006.N0S3C000163.R) (fun q y h1 h2 => EKSL.Ev.N0S3B00006.N0S3C000163.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) false

theorem s_N0S3C000174 : InWin (KCOLL.N0.A018.t_N0S3C000174, false) :=
  zside_sub KCOLL.N0.A018.t_N0S3C000174 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S3B00006.N0S3C000174.R) (fun q y h1 h2 => EKSL.Ev.N0S3B00006.N0S3C000174.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) false

theorem s_N0S6C000090 : InWin (KCOLL.N0.A022.t_N0S6C000090, true) :=
  zside_sub KCOLL.N0.A022.t_N0S6C000090 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S6B00003.N0S6C000090.R) (fun q y h1 h2 => EKSL.Ev.N0S6B00003.N0S6C000090.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) true

theorem s_N0S6C000101 : InWin (KCOLL.N0.A022.t_N0S6C000101, true) :=
  zside_sub KCOLL.N0.A022.t_N0S6C000101 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S6B00004.N0S6C000101.R) (fun q y h1 h2 => EKSL.Ev.N0S6B00004.N0S6C000101.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) true

theorem s_N0S6C000269 : InWin (KCOLL.N0.A022.t_N0S6C000269, false) :=
  zside_sub KCOLL.N0.A022.t_N0S6C000269 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S6B00010.N0S6C000269.R) (fun q y h1 h2 => EKSL.Ev.N0S6B00010.N0S6C000269.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) false

theorem s_N0S6C000258 : InWin (KCOLL.N0.A022.t_N0S6C000258, false) :=
  zside_sub KCOLL.N0.A022.t_N0S6C000258 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S6B00010.N0S6C000258.R) (fun q y h1 h2 => EKSL.Ev.N0S6B00010.N0S6C000258.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) false

theorem s_N0S7C000270 : InWin (KCOLL.N0.A023.t_N0S7C000270, true) :=
  zside_sub KCOLL.N0.A023.t_N0S7C000270 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S7B00010.N0S7C000270.R) (fun q y h1 h2 => EKSL.Ev.N0S7B00010.N0S7C000270.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) true

theorem s_N0S7C000289 : InWin (KCOLL.N0.A024.t_N0S7C000289, false) :=
  zside_sub KCOLL.N0.A024.t_N0S7C000289 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S7B00011.N0S7C000289.R) (fun q y h1 h2 => EKSL.Ev.N0S7B00011.N0S7C000289.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) false

theorem s_N0S7C000281 : InWin (KCOLL.N0.A024.t_N0S7C000281, true) :=
  zside_sub KCOLL.N0.A024.t_N0S7C000281 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S7B00011.N0S7C000281.R) (fun q y h1 h2 => EKSL.Ev.N0S7B00011.N0S7C000281.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) true

theorem s_N0S8C000000 : InWin (KCOLL.N0.A024.t_N0S8C000000, false) :=
  zside_sub KCOLL.N0.A024.t_N0S8C000000 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S8B00000.N0S8C000000.R) (fun q y h1 h2 => EKSL.Ev.N0S8B00000.N0S8C000000.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) false

theorem s_N0S9C000089 : InWin (KCOLL.N0.A025.t_N0S9C000089, false) :=
  zside_sub KCOLL.N0.A025.t_N0S9C000089 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S9B00003.N0S9C000089.R) (fun q y h1 h2 => EKSL.Ev.N0S9B00003.N0S9C000089.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) false

theorem s_N0S9C000078 : InWin (KCOLL.N0.A025.t_N0S9C000078, false) :=
  zside_sub KCOLL.N0.A025.t_N0S9C000078 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S9B00003.N0S9C000078.R) (fun q y h1 h2 => EKSL.Ev.N0S9B00003.N0S9C000078.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) false

theorem s_N0S9C000166 : InWin (KCOLL.N0.A025.t_N0S9C000166, false) :=
  zside_sub KCOLL.N0.A025.t_N0S9C000166 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S9B00006.N0S9C000166.R) (fun q y h1 h2 => EKSL.Ev.N0S9B00006.N0S9C000166.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) false

theorem s_N0S9C000155 : InWin (KCOLL.N0.A025.t_N0S9C000155, false) :=
  zside_sub KCOLL.N0.A025.t_N0S9C000155 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S9B00006.N0S9C000155.R) (fun q y h1 h2 => EKSL.Ev.N0S9B00006.N0S9C000155.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) false

theorem s_N0S9C000187 : InWin (KCOLL.N0.A026.t_N0S9C000187, true) :=
  zside_sub KCOLL.N0.A026.t_N0S9C000187 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S9B00007.N0S9C000187.R) (fun q y h1 h2 => EKSL.Ev.N0S9B00007.N0S9C000187.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) true

theorem s_N0S9C000198 : InWin (KCOLL.N0.A026.t_N0S9C000198, true) :=
  zside_sub KCOLL.N0.A026.t_N0S9C000198 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S9B00007.N0S9C000198.R) (fun q y h1 h2 => EKSL.Ev.N0S9B00007.N0S9C000198.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) true

theorem s_N0S9C000298 : InWin (KCOLL.N0.A026.t_N0S9C000298, true) :=
  zside_sub KCOLL.N0.A026.t_N0S9C000298 rfl K10_lok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (R := EKSL.Ev.N0S9B00011.N0S9C000298.R) (fun q y h1 h2 => EKSL.Ev.N0S9B00011.N0S9C000298.hrectH q y h1 h2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) true

theorem g_AN001 : ∀ p ∈ KCOLL.N0.AN001.K7S, InWin p :=
  List.forall_mem_cons.mpr ⟨s_N0S10C000009, List.forall_mem_nil _⟩

theorem g_AN002 : ∀ p ∈ KCOLL.N0.AN002.K7S, InWin p :=
  List.forall_mem_cons.mpr ⟨s_N0S10C000236, List.forall_mem_cons.mpr ⟨s_N0S10C000247, List.forall_mem_nil _⟩⟩

theorem g_AN003 : ∀ p ∈ KCOLL.N0.AN003.K7S, InWin p :=
  List.forall_mem_cons.mpr ⟨s_N0S12C000044, List.forall_mem_cons.mpr ⟨s_N0S12C000055, List.forall_mem_cons.mpr ⟨s_N0S12C000076, List.forall_mem_cons.mpr ⟨s_N0S12C000087, List.forall_mem_nil _⟩⟩⟩⟩

theorem g_AN006 : ∀ p ∈ KCOLL.N0.AN006.K7S, InWin p :=
  List.forall_mem_cons.mpr ⟨s_N0S14C000038, List.forall_mem_cons.mpr ⟨s_N0S14C000027, List.forall_mem_nil _⟩⟩

theorem g_AN008 : ∀ p ∈ KCOLL.N0.AN008.K7S, InWin p :=
  List.forall_mem_cons.mpr ⟨s_N0S16C000125, List.forall_mem_cons.mpr ⟨s_N0S16C000136, List.forall_mem_nil _⟩⟩

theorem g_AN009 : ∀ p ∈ KCOLL.N0.AN009.K7S, InWin p :=
  List.forall_mem_cons.mpr ⟨s_N0S16C000185, List.forall_mem_cons.mpr ⟨s_N0S16C000196, List.forall_mem_nil _⟩⟩

theorem g_AN010 : ∀ p ∈ KCOLL.N0.AN010.K7S, InWin p :=
  List.forall_mem_cons.mpr ⟨s_N0S17C000168, List.forall_mem_cons.mpr ⟨s_N0S17C000179, List.forall_mem_cons.mpr ⟨s_N0S17C000270, List.forall_mem_cons.mpr ⟨s_N0S17C000281, List.forall_mem_nil _⟩⟩⟩⟩

theorem g_AN011 : ∀ p ∈ KCOLL.N0.AN011.K7S, InWin p :=
  List.forall_mem_cons.mpr ⟨s_N0S18C000276, List.forall_mem_cons.mpr ⟨s_N0S18C000287, List.forall_mem_cons.mpr ⟨s_N0S18C000295, List.forall_mem_nil _⟩⟩⟩

theorem g_AN012 : ∀ p ∈ KCOLL.N0.AN012.K7S, InWin p :=
  List.forall_mem_cons.mpr ⟨s_N0S19C000006, List.forall_mem_cons.mpr ⟨s_N0S19C000090, List.forall_mem_cons.mpr ⟨s_N0S19C000079, List.forall_mem_cons.mpr ⟨s_N0S19C000123, List.forall_mem_cons.mpr ⟨s_N0S19C000134, List.forall_mem_cons.mpr ⟨s_N0S19C000249, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩

theorem g_AN013 : ∀ p ∈ KCOLL.N0.AN013.K7S, InWin p :=
  List.forall_mem_cons.mpr ⟨s_N0S19C000260, List.forall_mem_nil _⟩

theorem g_AN014 : ∀ p ∈ KCOLL.N0.AN014.K7S, InWin p :=
  List.forall_mem_cons.mpr ⟨s_N0S20C000113, List.forall_mem_cons.mpr ⟨s_N0S20C000102, List.forall_mem_nil _⟩⟩

theorem g_AN016 : ∀ p ∈ KCOLL.N0.AN016.K7S, InWin p :=
  List.forall_mem_cons.mpr ⟨s_N0S21C000160, List.forall_mem_cons.mpr ⟨s_N0S21C000171, List.forall_mem_nil _⟩⟩

theorem g_AN018 : ∀ p ∈ KCOLL.N0.AN018.K7S, InWin p :=
  List.forall_mem_cons.mpr ⟨s_N0S3C000163, List.forall_mem_cons.mpr ⟨s_N0S3C000174, List.forall_mem_nil _⟩⟩

theorem g_AN022 : ∀ p ∈ KCOLL.N0.AN022.K7S, InWin p :=
  List.forall_mem_cons.mpr ⟨s_N0S6C000090, List.forall_mem_cons.mpr ⟨s_N0S6C000101, List.forall_mem_cons.mpr ⟨s_N0S6C000269, List.forall_mem_cons.mpr ⟨s_N0S6C000258, List.forall_mem_nil _⟩⟩⟩⟩

theorem g_AN023 : ∀ p ∈ KCOLL.N0.AN023.K7S, InWin p :=
  List.forall_mem_cons.mpr ⟨s_N0S7C000270, List.forall_mem_nil _⟩

theorem g_AN024 : ∀ p ∈ KCOLL.N0.AN024.K7S, InWin p :=
  List.forall_mem_cons.mpr ⟨s_N0S7C000289, List.forall_mem_cons.mpr ⟨s_N0S7C000281, List.forall_mem_cons.mpr ⟨s_N0S8C000000, List.forall_mem_nil _⟩⟩⟩

theorem g_AN025 : ∀ p ∈ KCOLL.N0.AN025.K7S, InWin p :=
  List.forall_mem_cons.mpr ⟨s_N0S9C000089, List.forall_mem_cons.mpr ⟨s_N0S9C000078, List.forall_mem_cons.mpr ⟨s_N0S9C000166, List.forall_mem_cons.mpr ⟨s_N0S9C000155, List.forall_mem_nil _⟩⟩⟩⟩

theorem g_AN026 : ∀ p ∈ KCOLL.N0.AN026.K7S, InWin p :=
  List.forall_mem_cons.mpr ⟨s_N0S9C000187, List.forall_mem_cons.mpr ⟨s_N0S9C000198, List.forall_mem_cons.mpr ⟨s_N0S9C000298, List.forall_mem_nil _⟩⟩⟩

/-- **every side of K7S lies in the c7 window** -/
theorem k7s_sub : ∀ p ∈ DBLE0.K7SL, InWin p :=
  List.forall_mem_append.mpr ⟨g_AN001, List.forall_mem_append.mpr ⟨g_AN002, List.forall_mem_append.mpr ⟨g_AN003, List.forall_mem_append.mpr ⟨g_AN006, List.forall_mem_append.mpr ⟨g_AN008, List.forall_mem_append.mpr ⟨g_AN009, List.forall_mem_append.mpr ⟨g_AN010, List.forall_mem_append.mpr ⟨g_AN011, List.forall_mem_append.mpr ⟨g_AN012, List.forall_mem_append.mpr ⟨g_AN013, List.forall_mem_append.mpr ⟨g_AN014, List.forall_mem_append.mpr ⟨g_AN016, List.forall_mem_append.mpr ⟨g_AN018, List.forall_mem_append.mpr ⟨g_AN022, List.forall_mem_append.mpr ⟨g_AN023, List.forall_mem_append.mpr ⟨g_AN024, List.forall_mem_append.mpr ⟨g_AN025, g_AN026⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- **K7S from a class 0 leaf on the c7 window** -/
theorem k7s_of {T : ℝ} (h : ∀ S : Set RG.BK, S ⊆ Win7 → RLF1.LeafCloseDXrG T S 0) : DBLE0.K7S T :=
  fun p hp => h _ (k7s_sub p hp)

theorem k7s_count : DBLE0.K7SL.length = 48 := DBLE0.count_K7S

end C7T

end

#print axioms C7T.k7s_sub
#print axioms C7T.k7s_of
#print axioms C7T.k7s_count
