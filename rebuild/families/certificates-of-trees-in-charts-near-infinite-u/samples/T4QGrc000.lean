/- T4QGrc000: statements about some boxes, from the statements of the files that it imports. -/
import NSVHQfromT4_v3
import NSNFUIQ8Root_v1
import NSNFBox_v1
import NSO2WPackGlue_v3
import NSO2PackDefs_v2
import KDecide_v3
import T4G001q0Pil
import T4G001q1Pil
import T4G001q2Pil
import T4G001q3Pil

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s12

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSVPol
open Smale6AllMasses.CaseIpB2.NSDFormGb

def pbox : Box := { a0 := 618475290624, b0 := 687194767360, a1 := 824633720832, b1 := 962072674304, a2 := 3993939160537, b2 := 4101883462173, a3 := 824633720832, b3 := 879609302221, a4 := (-769658139444), b4 := (-714682558055) }
noncomputable def TC0 : NSTree := unpackT2 (nat_lit 0x61fff45)
theorem hC0 : Smale6AllMasses.CaseIpB2.NSWV.Q8K.treeCheckK pbox 255 TC0 = (true, []) := kdecide%
theorem hK : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) Q8K.RegK pbox :=
  (Q8K.treeCheckK_sound pbox TC0 hC0)
theorem pilot_B3Q8p5c73s12 : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) (fun (p : NSDFormPoint) => RegUinfQB p \/ Smale6AllMasses.CaseIpB2.NSVUP.QHybrid.PiSide p) pbox :=
  (HQfromT4.q8_of_t4K 549755813888 687194767360 824633720832 962072674304 3885994858900 4317772065449
      Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q0.pilot_T4G001q0 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q1.pilot_T4G001q1 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q2.pilot_T4G001q2 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q3.pilot_T4G001q3 (by decide) (by decide) pbox (by decide) hK)

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s12

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s14

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSVPol
open Smale6AllMasses.CaseIpB2.NSDFormGb

def pbox : Box := { a0 := 618475290624, b0 := 687194767360, a1 := 824633720832, b1 := 962072674304, a2 := 3993939160537, b2 := 4101883462173, a3 := 852121511526, b3 := 879609302221, a4 := (-714682558055), b4 := (-659706976666) }
noncomputable def TC0 : NSTree := unpackT2 (nat_lit 0x61fff45)
theorem hC0 : Smale6AllMasses.CaseIpB2.NSWV.Q8K.treeCheckK pbox 255 TC0 = (true, []) := kdecide%
theorem hK : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) Q8K.RegK pbox :=
  (Q8K.treeCheckK_sound pbox TC0 hC0)
theorem pilot_B3Q8p5c73s14 : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) (fun (p : NSDFormPoint) => RegUinfQB p \/ Smale6AllMasses.CaseIpB2.NSVUP.QHybrid.PiSide p) pbox :=
  (HQfromT4.q8_of_t4K 549755813888 687194767360 824633720832 962072674304 3885994858900 4317772065449
      Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q0.pilot_T4G001q0 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q1.pilot_T4G001q1 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q2.pilot_T4G001q2 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q3.pilot_T4G001q3 (by decide) (by decide) pbox (by decide) hK)

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s14

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s18

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSVPol
open Smale6AllMasses.CaseIpB2.NSDFormGb

def pbox : Box := { a0 := 618475290624, b0 := 687194767360, a1 := 824633720832, b1 := 962072674304, a2 := 4209827763809, b2 := 4317772065446, a3 := 769658139443, b3 := 879609302221, a4 := (-879609302221), b4 := (-769658139444) }
noncomputable def TC0 : NSTree := unpackT2 (nat_lit 0x61fff4561fff4561fff4500)
theorem hC0 : Smale6AllMasses.CaseIpB2.NSWV.Q8K.treeCheckK pbox 255 TC0 = (true, []) := kdecide%
theorem hK : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) Q8K.RegK pbox :=
  (Q8K.treeCheckK_sound pbox TC0 hC0)
theorem pilot_B3Q8p5c73s18 : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) (fun (p : NSDFormPoint) => RegUinfQB p \/ Smale6AllMasses.CaseIpB2.NSVUP.QHybrid.PiSide p) pbox :=
  (HQfromT4.q8_of_t4K 549755813888 687194767360 824633720832 962072674304 3885994858900 4317772065449
      Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q0.pilot_T4G001q0 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q1.pilot_T4G001q1 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q2.pilot_T4G001q2 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q3.pilot_T4G001q3 (by decide) (by decide) pbox (by decide) hK)

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s18

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s20

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSVPol
open Smale6AllMasses.CaseIpB2.NSDFormGb

def pbox : Box := { a0 := 549755813888, b0 := 618475290624, a1 := 824633720832, b1 := 962072674304, a2 := 4101883462173, b2 := 4209827763809, a3 := 769658139443, b3 := 824633720832, a4 := (-714682558055), b4 := (-659706976666) }
noncomputable def TC0 : NSTree := unpackT2 (nat_lit 0x61fff45)
theorem hC0 : Smale6AllMasses.CaseIpB2.NSWV.Q8K.treeCheckK pbox 255 TC0 = (true, []) := kdecide%
theorem hK : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) Q8K.RegK pbox :=
  (Q8K.treeCheckK_sound pbox TC0 hC0)
theorem pilot_B3Q8p5c73s20 : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) (fun (p : NSDFormPoint) => RegUinfQB p \/ Smale6AllMasses.CaseIpB2.NSVUP.QHybrid.PiSide p) pbox :=
  (HQfromT4.q8_of_t4K 549755813888 687194767360 824633720832 962072674304 3885994858900 4317772065449
      Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q0.pilot_T4G001q0 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q1.pilot_T4G001q1 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q2.pilot_T4G001q2 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q3.pilot_T4G001q3 (by decide) (by decide) pbox (by decide) hK)

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s20

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s21

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSVPol
open Smale6AllMasses.CaseIpB2.NSDFormGb

def pbox : Box := { a0 := 549755813888, b0 := 618475290624, a1 := 824633720832, b1 := 962072674304, a2 := 4101883462173, b2 := 4209827763809, a3 := 824633720832, b3 := 852121511526, a4 := (-769658139444), b4 := (-714682558055) }
noncomputable def TC0 : NSTree := unpackT2 (nat_lit 0x61fff4561fff450)
theorem hC0 : Smale6AllMasses.CaseIpB2.NSWV.Q8K.treeCheckK pbox 255 TC0 = (true, []) := kdecide%
theorem hK : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) Q8K.RegK pbox :=
  (Q8K.treeCheckK_sound pbox TC0 hC0)
theorem pilot_B3Q8p5c73s21 : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) (fun (p : NSDFormPoint) => RegUinfQB p \/ Smale6AllMasses.CaseIpB2.NSVUP.QHybrid.PiSide p) pbox :=
  (HQfromT4.q8_of_t4K 549755813888 687194767360 824633720832 962072674304 3885994858900 4317772065449
      Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q0.pilot_T4G001q0 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q1.pilot_T4G001q1 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q2.pilot_T4G001q2 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q3.pilot_T4G001q3 (by decide) (by decide) pbox (by decide) hK)

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s21

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s22

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSVPol
open Smale6AllMasses.CaseIpB2.NSDFormGb

def pbox : Box := { a0 := 549755813888, b0 := 618475290624, a1 := 824633720832, b1 := 962072674304, a2 := 4101883462173, b2 := 4209827763809, a3 := 852121511526, b3 := 879609302221, a4 := (-769658139444), b4 := (-714682558055) }
noncomputable def TC0 : NSTree := unpackT2 (nat_lit 0x61fff4561fff450)
theorem hC0 : Smale6AllMasses.CaseIpB2.NSWV.Q8K.treeCheckK pbox 255 TC0 = (true, []) := kdecide%
theorem hK : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) Q8K.RegK pbox :=
  (Q8K.treeCheckK_sound pbox TC0 hC0)
theorem pilot_B3Q8p5c73s22 : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) (fun (p : NSDFormPoint) => RegUinfQB p \/ Smale6AllMasses.CaseIpB2.NSVUP.QHybrid.PiSide p) pbox :=
  (HQfromT4.q8_of_t4K 549755813888 687194767360 824633720832 962072674304 3885994858900 4317772065449
      Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q0.pilot_T4G001q0 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q1.pilot_T4G001q1 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q2.pilot_T4G001q2 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q3.pilot_T4G001q3 (by decide) (by decide) pbox (by decide) hK)

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s22

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s24

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSVPol
open Smale6AllMasses.CaseIpB2.NSDFormGb

def pbox : Box := { a0 := 549755813888, b0 := 618475290624, a1 := 824633720832, b1 := 962072674304, a2 := 4101883462173, b2 := 4209827763809, a3 := 824633720832, b3 := 852121511526, a4 := (-687194767361), b4 := (-659706976666) }
noncomputable def TC0 : NSTree := unpackT2 (nat_lit 0x61fff45)
theorem hC0 : Smale6AllMasses.CaseIpB2.NSWV.Q8K.treeCheckK pbox 255 TC0 = (true, []) := kdecide%
theorem hK : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) Q8K.RegK pbox :=
  (Q8K.treeCheckK_sound pbox TC0 hC0)
theorem pilot_B3Q8p5c73s24 : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) (fun (p : NSDFormPoint) => RegUinfQB p \/ Smale6AllMasses.CaseIpB2.NSVUP.QHybrid.PiSide p) pbox :=
  (HQfromT4.q8_of_t4K 549755813888 687194767360 824633720832 962072674304 3885994858900 4317772065449
      Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q0.pilot_T4G001q0 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q1.pilot_T4G001q1 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q2.pilot_T4G001q2 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q3.pilot_T4G001q3 (by decide) (by decide) pbox (by decide) hK)

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s24

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s25

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSVPol
open Smale6AllMasses.CaseIpB2.NSDFormGb

def pbox : Box := { a0 := 549755813888, b0 := 618475290624, a1 := 824633720832, b1 := 962072674304, a2 := 4101883462173, b2 := 4209827763809, a3 := 852121511526, b3 := 879609302221, a4 := (-714682558055), b4 := (-687194767361) }
noncomputable def TC0 : NSTree := unpackT2 (nat_lit 0x61fff45)
theorem hC0 : Smale6AllMasses.CaseIpB2.NSWV.Q8K.treeCheckK pbox 255 TC0 = (true, []) := kdecide%
theorem hK : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) Q8K.RegK pbox :=
  (Q8K.treeCheckK_sound pbox TC0 hC0)
theorem pilot_B3Q8p5c73s25 : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) (fun (p : NSDFormPoint) => RegUinfQB p \/ Smale6AllMasses.CaseIpB2.NSVUP.QHybrid.PiSide p) pbox :=
  (HQfromT4.q8_of_t4K 549755813888 687194767360 824633720832 962072674304 3885994858900 4317772065449
      Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q0.pilot_T4G001q0 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q1.pilot_T4G001q1 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q2.pilot_T4G001q2 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q3.pilot_T4G001q3 (by decide) (by decide) pbox (by decide) hK)

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s25

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s26

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSVPol
open Smale6AllMasses.CaseIpB2.NSDFormGb

def pbox : Box := { a0 := 549755813888, b0 := 618475290624, a1 := 824633720832, b1 := 962072674304, a2 := 4101883462173, b2 := 4209827763809, a3 := 852121511526, b3 := 879609302221, a4 := (-687194767361), b4 := (-659706976666) }
noncomputable def TC0 : NSTree := unpackT2 (nat_lit 0x61fff45)
theorem hC0 : Smale6AllMasses.CaseIpB2.NSWV.Q8K.treeCheckK pbox 255 TC0 = (true, []) := kdecide%
theorem hK : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) Q8K.RegK pbox :=
  (Q8K.treeCheckK_sound pbox TC0 hC0)
theorem pilot_B3Q8p5c73s26 : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) (fun (p : NSDFormPoint) => RegUinfQB p \/ Smale6AllMasses.CaseIpB2.NSVUP.QHybrid.PiSide p) pbox :=
  (HQfromT4.q8_of_t4K 549755813888 687194767360 824633720832 962072674304 3885994858900 4317772065449
      Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q0.pilot_T4G001q0 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q1.pilot_T4G001q1 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q2.pilot_T4G001q2 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q3.pilot_T4G001q3 (by decide) (by decide) pbox (by decide) hK)

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s26

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s27

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSVPol
open Smale6AllMasses.CaseIpB2.NSDFormGb

def pbox : Box := { a0 := 618475290624, b0 := 687194767360, a1 := 824633720832, b1 := 962072674304, a2 := 4101883462173, b2 := 4209827763809, a3 := 769658139443, b3 := 824633720832, a4 := (-769658139444), b4 := (-714682558055) }
noncomputable def TC0 : NSTree := unpackT2 (nat_lit 0x61fff45)
theorem hC0 : Smale6AllMasses.CaseIpB2.NSWV.Q8K.treeCheckK pbox 255 TC0 = (true, []) := kdecide%
theorem hK : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) Q8K.RegK pbox :=
  (Q8K.treeCheckK_sound pbox TC0 hC0)
theorem pilot_B3Q8p5c73s27 : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) (fun (p : NSDFormPoint) => RegUinfQB p \/ Smale6AllMasses.CaseIpB2.NSVUP.QHybrid.PiSide p) pbox :=
  (HQfromT4.q8_of_t4K 549755813888 687194767360 824633720832 962072674304 3885994858900 4317772065449
      Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q0.pilot_T4G001q0 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q1.pilot_T4G001q1 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q2.pilot_T4G001q2 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q3.pilot_T4G001q3 (by decide) (by decide) pbox (by decide) hK)

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s27

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s29

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSVPol
open Smale6AllMasses.CaseIpB2.NSDFormGb

def pbox : Box := { a0 := 618475290624, b0 := 687194767360, a1 := 824633720832, b1 := 962072674304, a2 := 4101883462173, b2 := 4209827763809, a3 := 824633720832, b3 := 852121511526, a4 := (-769658139444), b4 := (-714682558055) }
noncomputable def TC0 : NSTree := unpackT2 (nat_lit 0x61fff45)
theorem hC0 : Smale6AllMasses.CaseIpB2.NSWV.Q8K.treeCheckK pbox 255 TC0 = (true, []) := kdecide%
theorem hK : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) Q8K.RegK pbox :=
  (Q8K.treeCheckK_sound pbox TC0 hC0)
theorem pilot_B3Q8p5c73s29 : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) (fun (p : NSDFormPoint) => RegUinfQB p \/ Smale6AllMasses.CaseIpB2.NSVUP.QHybrid.PiSide p) pbox :=
  (HQfromT4.q8_of_t4K 549755813888 687194767360 824633720832 962072674304 3885994858900 4317772065449
      Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q0.pilot_T4G001q0 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q1.pilot_T4G001q1 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q2.pilot_T4G001q2 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q3.pilot_T4G001q3 (by decide) (by decide) pbox (by decide) hK)

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s29

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s31

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSVPol
open Smale6AllMasses.CaseIpB2.NSDFormGb

def pbox : Box := { a0 := 618475290624, b0 := 687194767360, a1 := 824633720832, b1 := 962072674304, a2 := 4101883462173, b2 := 4209827763809, a3 := 824633720832, b3 := 879609302221, a4 := (-714682558055), b4 := (-659706976666) }
noncomputable def TC0 : NSTree := unpackT2 (nat_lit 0x61fff45)
theorem hC0 : Smale6AllMasses.CaseIpB2.NSWV.Q8K.treeCheckK pbox 255 TC0 = (true, []) := kdecide%
theorem hK : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) Q8K.RegK pbox :=
  (Q8K.treeCheckK_sound pbox TC0 hC0)
theorem pilot_B3Q8p5c73s31 : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) (fun (p : NSDFormPoint) => RegUinfQB p \/ Smale6AllMasses.CaseIpB2.NSVUP.QHybrid.PiSide p) pbox :=
  (HQfromT4.q8_of_t4K 549755813888 687194767360 824633720832 962072674304 3885994858900 4317772065449
      Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q0.pilot_T4G001q0 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q1.pilot_T4G001q1 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q2.pilot_T4G001q2 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q3.pilot_T4G001q3 (by decide) (by decide) pbox (by decide) hK)

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s31

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s32

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSVPol
open Smale6AllMasses.CaseIpB2.NSDFormGb

def pbox : Box := { a0 := 549755813888, b0 := 618475290624, a1 := 824633720832, b1 := 962072674304, a2 := 4209827763809, b2 := 4317772065446, a3 := 769658139443, b3 := 797145930137, a4 := (-769658139444), b4 := (-714682558055) }
noncomputable def TC0 : NSTree := unpackT2 (nat_lit 0x61fff4561fff450)
theorem hC0 : Smale6AllMasses.CaseIpB2.NSWV.Q8K.treeCheckK pbox 255 TC0 = (true, []) := kdecide%
theorem hK : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) Q8K.RegK pbox :=
  (Q8K.treeCheckK_sound pbox TC0 hC0)
theorem pilot_B3Q8p5c73s32 : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) (fun (p : NSDFormPoint) => RegUinfQB p \/ Smale6AllMasses.CaseIpB2.NSVUP.QHybrid.PiSide p) pbox :=
  (HQfromT4.q8_of_t4K 549755813888 687194767360 824633720832 962072674304 3885994858900 4317772065449
      Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q0.pilot_T4G001q0 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q1.pilot_T4G001q1 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q2.pilot_T4G001q2 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q3.pilot_T4G001q3 (by decide) (by decide) pbox (by decide) hK)

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s32

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s33

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSVPol
open Smale6AllMasses.CaseIpB2.NSDFormGb

def pbox : Box := { a0 := 549755813888, b0 := 618475290624, a1 := 824633720832, b1 := 962072674304, a2 := 4209827763809, b2 := 4317772065446, a3 := 797145930137, b3 := 824633720832, a4 := (-769658139444), b4 := (-742170348750) }
noncomputable def TC0 : NSTree := unpackT2 (nat_lit 0x61fff45)
theorem hC0 : Smale6AllMasses.CaseIpB2.NSWV.Q8K.treeCheckK pbox 255 TC0 = (true, []) := kdecide%
theorem hK : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) Q8K.RegK pbox :=
  (Q8K.treeCheckK_sound pbox TC0 hC0)
theorem pilot_B3Q8p5c73s33 : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) (fun (p : NSDFormPoint) => RegUinfQB p \/ Smale6AllMasses.CaseIpB2.NSVUP.QHybrid.PiSide p) pbox :=
  (HQfromT4.q8_of_t4K 549755813888 687194767360 824633720832 962072674304 3885994858900 4317772065449
      Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q0.pilot_T4G001q0 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q1.pilot_T4G001q1 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q2.pilot_T4G001q2 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q3.pilot_T4G001q3 (by decide) (by decide) pbox (by decide) hK)

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s33

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s34

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSVPol
open Smale6AllMasses.CaseIpB2.NSDFormGb

def pbox : Box := { a0 := 549755813888, b0 := 618475290624, a1 := 824633720832, b1 := 962072674304, a2 := 4209827763809, b2 := 4317772065446, a3 := 797145930137, b3 := 824633720832, a4 := (-742170348750), b4 := (-714682558055) }
noncomputable def TC0 : NSTree := unpackT2 (nat_lit 0x61fff45)
theorem hC0 : Smale6AllMasses.CaseIpB2.NSWV.Q8K.treeCheckK pbox 255 TC0 = (true, []) := kdecide%
theorem hK : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) Q8K.RegK pbox :=
  (Q8K.treeCheckK_sound pbox TC0 hC0)
theorem pilot_B3Q8p5c73s34 : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) (fun (p : NSDFormPoint) => RegUinfQB p \/ Smale6AllMasses.CaseIpB2.NSVUP.QHybrid.PiSide p) pbox :=
  (HQfromT4.q8_of_t4K 549755813888 687194767360 824633720832 962072674304 3885994858900 4317772065449
      Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q0.pilot_T4G001q0 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q1.pilot_T4G001q1 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q2.pilot_T4G001q2 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q3.pilot_T4G001q3 (by decide) (by decide) pbox (by decide) hK)

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s34

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s36

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSVPol
open Smale6AllMasses.CaseIpB2.NSDFormGb

def pbox : Box := { a0 := 549755813888, b0 := 618475290624, a1 := 824633720832, b1 := 962072674304, a2 := 4209827763809, b2 := 4317772065446, a3 := 797145930137, b3 := 824633720832, a4 := (-714682558055), b4 := (-687194767361) }
noncomputable def TC0 : NSTree := unpackT2 (nat_lit 0x61fff45)
theorem hC0 : Smale6AllMasses.CaseIpB2.NSWV.Q8K.treeCheckK pbox 255 TC0 = (true, []) := kdecide%
theorem hK : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) Q8K.RegK pbox :=
  (Q8K.treeCheckK_sound pbox TC0 hC0)
theorem pilot_B3Q8p5c73s36 : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) (fun (p : NSDFormPoint) => RegUinfQB p \/ Smale6AllMasses.CaseIpB2.NSVUP.QHybrid.PiSide p) pbox :=
  (HQfromT4.q8_of_t4K 549755813888 687194767360 824633720832 962072674304 3885994858900 4317772065449
      Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q0.pilot_T4G001q0 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q1.pilot_T4G001q1 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q2.pilot_T4G001q2 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q3.pilot_T4G001q3 (by decide) (by decide) pbox (by decide) hK)

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s36

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s38

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSVPol
open Smale6AllMasses.CaseIpB2.NSDFormGb

def pbox : Box := { a0 := 549755813888, b0 := 618475290624, a1 := 824633720832, b1 := 893353197568, a2 := 4209827763809, b2 := 4317772065446, a3 := 824633720832, b3 := 852121511526, a4 := (-769658139444), b4 := (-742170348750) }
noncomputable def TC0 : NSTree := unpackT2 (nat_lit 0x61fff45)
theorem hC0 : Smale6AllMasses.CaseIpB2.NSWV.Q8K.treeCheckK pbox 255 TC0 = (true, []) := kdecide%
theorem hK : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) Q8K.RegK pbox :=
  (Q8K.treeCheckK_sound pbox TC0 hC0)
theorem pilot_B3Q8p5c73s38 : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) (fun (p : NSDFormPoint) => RegUinfQB p \/ Smale6AllMasses.CaseIpB2.NSVUP.QHybrid.PiSide p) pbox :=
  (HQfromT4.q8_of_t4K 549755813888 687194767360 824633720832 962072674304 3885994858900 4317772065449
      Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q0.pilot_T4G001q0 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q1.pilot_T4G001q1 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q2.pilot_T4G001q2 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q3.pilot_T4G001q3 (by decide) (by decide) pbox (by decide) hK)

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s38

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s39

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSVPol
open Smale6AllMasses.CaseIpB2.NSDFormGb

def pbox : Box := { a0 := 549755813888, b0 := 618475290624, a1 := 893353197568, b1 := 962072674304, a2 := 4209827763809, b2 := 4317772065446, a3 := 824633720832, b3 := 852121511526, a4 := (-769658139444), b4 := (-742170348750) }
noncomputable def TC0 : NSTree := unpackT2 (nat_lit 0x61fff45)
theorem hC0 : Smale6AllMasses.CaseIpB2.NSWV.Q8K.treeCheckK pbox 255 TC0 = (true, []) := kdecide%
theorem hK : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) Q8K.RegK pbox :=
  (Q8K.treeCheckK_sound pbox TC0 hC0)
theorem pilot_B3Q8p5c73s39 : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) (fun (p : NSDFormPoint) => RegUinfQB p \/ Smale6AllMasses.CaseIpB2.NSVUP.QHybrid.PiSide p) pbox :=
  (HQfromT4.q8_of_t4K 549755813888 687194767360 824633720832 962072674304 3885994858900 4317772065449
      Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q0.pilot_T4G001q0 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q1.pilot_T4G001q1 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q2.pilot_T4G001q2 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q3.pilot_T4G001q3 (by decide) (by decide) pbox (by decide) hK)

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s39

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s4

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSVPol
open Smale6AllMasses.CaseIpB2.NSDFormGb

def pbox : Box := { a0 := 549755813888, b0 := 618475290624, a1 := 824633720832, b1 := 962072674304, a2 := 3885994858901, b2 := 3993939160537, a3 := 769658139443, b3 := 879609302221, a4 := (-769658139444), b4 := (-659706976666) }
noncomputable def TC0 : NSTree := unpackT2 (nat_lit 0x61fff4561fff4561fff4500)
theorem hC0 : Smale6AllMasses.CaseIpB2.NSWV.Q8K.treeCheckK pbox 255 TC0 = (true, []) := kdecide%
theorem hK : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) Q8K.RegK pbox :=
  (Q8K.treeCheckK_sound pbox TC0 hC0)
theorem pilot_B3Q8p5c73s4 : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) (fun (p : NSDFormPoint) => RegUinfQB p \/ Smale6AllMasses.CaseIpB2.NSVUP.QHybrid.PiSide p) pbox :=
  (HQfromT4.q8_of_t4K 549755813888 687194767360 824633720832 962072674304 3885994858900 4317772065449
      Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q0.pilot_T4G001q0 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q1.pilot_T4G001q1 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q2.pilot_T4G001q2 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q3.pilot_T4G001q3 (by decide) (by decide) pbox (by decide) hK)

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s4

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s41

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSVPol
open Smale6AllMasses.CaseIpB2.NSDFormGb

def pbox : Box := { a0 := 549755813888, b0 := 618475290624, a1 := 893353197568, b1 := 962072674304, a2 := 4209827763809, b2 := 4317772065446, a3 := 824633720832, b3 := 852121511526, a4 := (-742170348750), b4 := (-714682558055) }
noncomputable def TC0 : NSTree := unpackT2 (nat_lit 0x61fff45)
theorem hC0 : Smale6AllMasses.CaseIpB2.NSWV.Q8K.treeCheckK pbox 255 TC0 = (true, []) := kdecide%
theorem hK : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) Q8K.RegK pbox :=
  (Q8K.treeCheckK_sound pbox TC0 hC0)
theorem pilot_B3Q8p5c73s41 : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) (fun (p : NSDFormPoint) => RegUinfQB p \/ Smale6AllMasses.CaseIpB2.NSVUP.QHybrid.PiSide p) pbox :=
  (HQfromT4.q8_of_t4K 549755813888 687194767360 824633720832 962072674304 3885994858900 4317772065449
      Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q0.pilot_T4G001q0 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q1.pilot_T4G001q1 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q2.pilot_T4G001q2 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q3.pilot_T4G001q3 (by decide) (by decide) pbox (by decide) hK)

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s41

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s43

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSVPol
open Smale6AllMasses.CaseIpB2.NSDFormGb

def pbox : Box := { a0 := 549755813888, b0 := 618475290624, a1 := 824633720832, b1 := 962072674304, a2 := 4209827763809, b2 := 4317772065446, a3 := 852121511526, b3 := 879609302221, a4 := (-742170348750), b4 := (-714682558055) }
noncomputable def TC0 : NSTree := unpackT2 (nat_lit 0x61fff4561fff450)
theorem hC0 : Smale6AllMasses.CaseIpB2.NSWV.Q8K.treeCheckK pbox 255 TC0 = (true, []) := kdecide%
theorem hK : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) Q8K.RegK pbox :=
  (Q8K.treeCheckK_sound pbox TC0 hC0)
theorem pilot_B3Q8p5c73s43 : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) (fun (p : NSDFormPoint) => RegUinfQB p \/ Smale6AllMasses.CaseIpB2.NSVUP.QHybrid.PiSide p) pbox :=
  (HQfromT4.q8_of_t4K 549755813888 687194767360 824633720832 962072674304 3885994858900 4317772065449
      Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q0.pilot_T4G001q0 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q1.pilot_T4G001q1 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q2.pilot_T4G001q2 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q3.pilot_T4G001q3 (by decide) (by decide) pbox (by decide) hK)

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s43

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s44

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSVPol
open Smale6AllMasses.CaseIpB2.NSDFormGb

def pbox : Box := { a0 := 549755813888, b0 := 618475290624, a1 := 824633720832, b1 := 962072674304, a2 := 4209827763809, b2 := 4317772065446, a3 := 824633720832, b3 := 852121511526, a4 := (-714682558055), b4 := (-687194767361) }
noncomputable def TC0 : NSTree := unpackT2 (nat_lit 0x61fff45)
theorem hC0 : Smale6AllMasses.CaseIpB2.NSWV.Q8K.treeCheckK pbox 255 TC0 = (true, []) := kdecide%
theorem hK : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) Q8K.RegK pbox :=
  (Q8K.treeCheckK_sound pbox TC0 hC0)
theorem pilot_B3Q8p5c73s44 : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) (fun (p : NSDFormPoint) => RegUinfQB p \/ Smale6AllMasses.CaseIpB2.NSVUP.QHybrid.PiSide p) pbox :=
  (HQfromT4.q8_of_t4K 549755813888 687194767360 824633720832 962072674304 3885994858900 4317772065449
      Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q0.pilot_T4G001q0 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q1.pilot_T4G001q1 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q2.pilot_T4G001q2 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q3.pilot_T4G001q3 (by decide) (by decide) pbox (by decide) hK)

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s44

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s46

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSVPol
open Smale6AllMasses.CaseIpB2.NSDFormGb

def pbox : Box := { a0 := 549755813888, b0 := 618475290624, a1 := 824633720832, b1 := 962072674304, a2 := 4209827763809, b2 := 4317772065446, a3 := 852121511526, b3 := 879609302221, a4 := (-714682558055), b4 := (-659706976666) }
noncomputable def TC0 : NSTree := unpackT2 (nat_lit 0x61fff4561fff450)
theorem hC0 : Smale6AllMasses.CaseIpB2.NSWV.Q8K.treeCheckK pbox 255 TC0 = (true, []) := kdecide%
theorem hK : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) Q8K.RegK pbox :=
  (Q8K.treeCheckK_sound pbox TC0 hC0)
theorem pilot_B3Q8p5c73s46 : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) (fun (p : NSDFormPoint) => RegUinfQB p \/ Smale6AllMasses.CaseIpB2.NSVUP.QHybrid.PiSide p) pbox :=
  (HQfromT4.q8_of_t4K 549755813888 687194767360 824633720832 962072674304 3885994858900 4317772065449
      Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q0.pilot_T4G001q0 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q1.pilot_T4G001q1 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q2.pilot_T4G001q2 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q3.pilot_T4G001q3 (by decide) (by decide) pbox (by decide) hK)

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s46

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s47

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSVPol
open Smale6AllMasses.CaseIpB2.NSDFormGb

def pbox : Box := { a0 := 618475290624, b0 := 687194767360, a1 := 824633720832, b1 := 962072674304, a2 := 4209827763809, b2 := 4317772065446, a3 := 769658139443, b3 := 797145930137, a4 := (-769658139444), b4 := (-714682558055) }
noncomputable def TC0 : NSTree := unpackT2 (nat_lit 0x61fff45)
theorem hC0 : Smale6AllMasses.CaseIpB2.NSWV.Q8K.treeCheckK pbox 255 TC0 = (true, []) := kdecide%
theorem hK : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) Q8K.RegK pbox :=
  (Q8K.treeCheckK_sound pbox TC0 hC0)
theorem pilot_B3Q8p5c73s47 : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) (fun (p : NSDFormPoint) => RegUinfQB p \/ Smale6AllMasses.CaseIpB2.NSVUP.QHybrid.PiSide p) pbox :=
  (HQfromT4.q8_of_t4K 549755813888 687194767360 824633720832 962072674304 3885994858900 4317772065449
      Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q0.pilot_T4G001q0 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q1.pilot_T4G001q1 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q2.pilot_T4G001q2 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q3.pilot_T4G001q3 (by decide) (by decide) pbox (by decide) hK)

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s47

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s48

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSVPol
open Smale6AllMasses.CaseIpB2.NSDFormGb

def pbox : Box := { a0 := 618475290624, b0 := 687194767360, a1 := 824633720832, b1 := 962072674304, a2 := 4209827763809, b2 := 4317772065446, a3 := 797145930137, b3 := 824633720832, a4 := (-769658139444), b4 := (-714682558055) }
noncomputable def TC0 : NSTree := unpackT2 (nat_lit 0x61fff45)
theorem hC0 : Smale6AllMasses.CaseIpB2.NSWV.Q8K.treeCheckK pbox 255 TC0 = (true, []) := kdecide%
theorem hK : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) Q8K.RegK pbox :=
  (Q8K.treeCheckK_sound pbox TC0 hC0)
theorem pilot_B3Q8p5c73s48 : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) (fun (p : NSDFormPoint) => RegUinfQB p \/ Smale6AllMasses.CaseIpB2.NSVUP.QHybrid.PiSide p) pbox :=
  (HQfromT4.q8_of_t4K 549755813888 687194767360 824633720832 962072674304 3885994858900 4317772065449
      Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q0.pilot_T4G001q0 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q1.pilot_T4G001q1 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q2.pilot_T4G001q2 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q3.pilot_T4G001q3 (by decide) (by decide) pbox (by decide) hK)

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s48

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s5

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSVPol
open Smale6AllMasses.CaseIpB2.NSDFormGb

def pbox : Box := { a0 := 618475290624, b0 := 687194767360, a1 := 824633720832, b1 := 962072674304, a2 := 3885994858901, b2 := 3993939160537, a3 := 769658139443, b3 := 879609302221, a4 := (-769658139444), b4 := (-659706976666) }
noncomputable def TC0 : NSTree := unpackT2 (nat_lit 0x61fff45)
theorem hC0 : Smale6AllMasses.CaseIpB2.NSWV.Q8K.treeCheckK pbox 255 TC0 = (true, []) := kdecide%
theorem hK : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) Q8K.RegK pbox :=
  (Q8K.treeCheckK_sound pbox TC0 hC0)
theorem pilot_B3Q8p5c73s5 : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) (fun (p : NSDFormPoint) => RegUinfQB p \/ Smale6AllMasses.CaseIpB2.NSVUP.QHybrid.PiSide p) pbox :=
  (HQfromT4.q8_of_t4K 549755813888 687194767360 824633720832 962072674304 3885994858900 4317772065449
      Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q0.pilot_T4G001q0 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q1.pilot_T4G001q1 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q2.pilot_T4G001q2 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q3.pilot_T4G001q3 (by decide) (by decide) pbox (by decide) hK)

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s5

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s50

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSVPol
open Smale6AllMasses.CaseIpB2.NSDFormGb

def pbox : Box := { a0 := 618475290624, b0 := 687194767360, a1 := 824633720832, b1 := 962072674304, a2 := 4209827763809, b2 := 4317772065446, a3 := 824633720832, b3 := 852121511526, a4 := (-769658139444), b4 := (-714682558055) }
noncomputable def TC0 : NSTree := unpackT2 (nat_lit 0x61fff45)
theorem hC0 : Smale6AllMasses.CaseIpB2.NSWV.Q8K.treeCheckK pbox 255 TC0 = (true, []) := kdecide%
theorem hK : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) Q8K.RegK pbox :=
  (Q8K.treeCheckK_sound pbox TC0 hC0)
theorem pilot_B3Q8p5c73s50 : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) (fun (p : NSDFormPoint) => RegUinfQB p \/ Smale6AllMasses.CaseIpB2.NSVUP.QHybrid.PiSide p) pbox :=
  (HQfromT4.q8_of_t4K 549755813888 687194767360 824633720832 962072674304 3885994858900 4317772065449
      Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q0.pilot_T4G001q0 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q1.pilot_T4G001q1 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q2.pilot_T4G001q2 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q3.pilot_T4G001q3 (by decide) (by decide) pbox (by decide) hK)

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s50

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s54

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSVPol
open Smale6AllMasses.CaseIpB2.NSDFormGb

def pbox : Box := { a0 := 549755813888, b0 := 618475290624, a1 := 824633720832, b1 := 962072674304, a2 := 3885994858901, b2 := 3993939160537, a3 := 769658139443, b3 := 879609302221, a4 := (-659706976666), b4 := (-549755813889) }
noncomputable def TC0 : NSTree := unpackT2 (nat_lit 0x61fff4561fff450)
theorem hC0 : Smale6AllMasses.CaseIpB2.NSWV.Q8K.treeCheckK pbox 255 TC0 = (true, []) := kdecide%
theorem hK : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) Q8K.RegK pbox :=
  (Q8K.treeCheckK_sound pbox TC0 hC0)
theorem pilot_B3Q8p5c73s54 : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) (fun (p : NSDFormPoint) => RegUinfQB p \/ Smale6AllMasses.CaseIpB2.NSVUP.QHybrid.PiSide p) pbox :=
  (HQfromT4.q8_of_t4K 549755813888 687194767360 824633720832 962072674304 3885994858900 4317772065449
      Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q0.pilot_T4G001q0 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q1.pilot_T4G001q1 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q2.pilot_T4G001q2 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q3.pilot_T4G001q3 (by decide) (by decide) pbox (by decide) hK)

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s54

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s56

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSVPol
open Smale6AllMasses.CaseIpB2.NSDFormGb

def pbox : Box := { a0 := 549755813888, b0 := 618475290624, a1 := 824633720832, b1 := 962072674304, a2 := 3993939160537, b2 := 4101883462173, a3 := 769658139443, b3 := 879609302221, a4 := (-659706976666), b4 := (-549755813889) }
noncomputable def TC0 : NSTree := unpackT2 (nat_lit 0x61fff4561fff450)
theorem hC0 : Smale6AllMasses.CaseIpB2.NSWV.Q8K.treeCheckK pbox 255 TC0 = (true, []) := kdecide%
theorem hK : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) Q8K.RegK pbox :=
  (Q8K.treeCheckK_sound pbox TC0 hC0)
theorem pilot_B3Q8p5c73s56 : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) (fun (p : NSDFormPoint) => RegUinfQB p \/ Smale6AllMasses.CaseIpB2.NSVUP.QHybrid.PiSide p) pbox :=
  (HQfromT4.q8_of_t4K 549755813888 687194767360 824633720832 962072674304 3885994858900 4317772065449
      Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q0.pilot_T4G001q0 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q1.pilot_T4G001q1 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q2.pilot_T4G001q2 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q3.pilot_T4G001q3 (by decide) (by decide) pbox (by decide) hK)

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s56

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s59

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSVPol
open Smale6AllMasses.CaseIpB2.NSDFormGb

def pbox : Box := { a0 := 549755813888, b0 := 687194767360, a1 := 824633720832, b1 := 962072674304, a2 := 4101883462173, b2 := 4317772065446, a3 := 659706976665, b3 := 879609302221, a4 := (-659706976666), b4 := (-439804651111) }
noncomputable def TC0 : NSTree := unpackT2 (nat_lit 0x66b5ad6b5ad6b5ad6b5ad6b5ad6b5adff20966b5ad6b5ad6b5ad6b5ad6b5ad6b5adff209266b5ad6b5ad6b5ad6b5ad6b5ad6b5adff20966b5ad6b5ad6b5ad6b5ad6b5ad6b5adff2092161fff4561fff4561fff451361fff4561fff4514466b5ad6b5ad6b5ad6b5ad6b5ad6b5adff20966b5ad6b5ad6b5ad6b5ad6b5ad6b5adff209066b5ad6b5ad6b5ad6b5ad6b5ad6b5adff20966b5ad6b5ad6b5ad6b5ad6b5ad6b5adff2090266b5ad6b5ad6b5ad6b5ad6b5ad6b5adff20966b5ad6b5ad6b5ad6b5ad6b5ad6b5adff2092161fff4561fff45261fff4561fff450461fff4561fff452140)
theorem hC0 : Smale6AllMasses.CaseIpB2.NSWV.Q8K.treeCheckK (Box.mk 549755813888 618475290624 824633720832 962072674304 4101883462173 4317772065446 659706976665 769658139443 (-659706976666) (-439804651111)) 255 TC0 = (true, []) := kdecide%
noncomputable def TC1 : NSTree := unpackT2 (nat_lit 0x66b5ad6b5ad6b5ad6b5ad6b5ad6b5adff20966b5ad6b5ad6b5ad6b5ad6b5ad6b5adff209261fff4561fff45361fff452466b5ad6b5ad6b5ad6b5ad6b5ad6b5adff20966b5ad6b5ad6b5ad6b5ad6b5ad6b5adff20966b5ad6b5ad6b5ad6b5ad6b5ad6b5adff20922166b5ad6b5ad6b5ad6b5ad6b5ad6b5adff20966b5ad6b5ad6b5ad6b5ad6b5ad6b5adff209066b5ad6b5ad6b5ad6b5ad6b5ad6b5adff20966b5ad6b5ad6b5ad6b5ad6b5ad6b5adff2090261fff4561fff45361fff452466b5ad6b5ad6b5ad6b5ad6b5ad6b5adff20966b5ad6b5ad6b5ad6b5ad6b5ad6b5adff209266b5ad6b5ad6b5ad6b5ad6b5ad6b5adff20961fff4561fff450421061fff4561fff45061fff4561fff450061fff4561fff4561fff450014)
theorem hC1 : Smale6AllMasses.CaseIpB2.NSWV.Q8K.treeCheckK (Box.mk 549755813888 618475290624 824633720832 962072674304 4101883462173 4317772065446 769658139443 879609302221 (-659706976666) (-439804651111)) 255 TC1 = (true, []) := kdecide%
noncomputable def TC2 : NSTree := unpackT2 (nat_lit 0x66b5ad6b5ad6b5ad6b5ad6b5ad6b5adff20966b5ad6b5ad6b5ad6b5ad6b5ad6b5adff20966b5ad6b5ad6b5ad6b5ad6b5ad6b5adff2091066b5ad6b5ad6b5ad6b5ad6b5ad6b5adff20966b5ad6b5ad6b5ad6b5ad6b5ad6b5adff20961fff454066b5ad6b5ad6b5ad6b5ad6b5ad6b5adff20966b5ad6b5ad6b5ad6b5ad6b5ad6b5adff20901261fff4561fff45161fff4561fff4510466b5ad6b5ad6b5ad6b5ad6b5ad6b5adff20966b5ad6b5ad6b5ad6b5ad6b5ad6b5adff20966b5ad6b5ad6b5ad6b5ad6b5ad6b5adff2092066b5ad6b5ad6b5ad6b5ad6b5ad6b5adff20966b5ad6b5ad6b5ad6b5ad6b5ad6b5adff2090161fff4561fff45061fff45461fff4561fff450243)
theorem hC2 : Smale6AllMasses.CaseIpB2.NSWV.Q8K.treeCheckK (Box.mk 618475290624 687194767360 824633720832 962072674304 4101883462173 4317772065446 659706976665 879609302221 (-659706976666) (-439804651111)) 255 TC2 = (true, []) := kdecide%
theorem hK : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) Q8K.RegK pbox :=
  (HQfromT4.cut0 549755813888 687194767360 824633720832 962072674304 4101883462173 4317772065446 659706976665 879609302221 (-659706976666) (-439804651111) 618475290624
    (HQfromT4.cut3 549755813888 618475290624 824633720832 962072674304 4101883462173 4317772065446 659706976665 879609302221 (-659706976666) (-439804651111) 769658139443
    (Q8K.treeCheckK_sound (Box.mk 549755813888 618475290624 824633720832 962072674304 4101883462173 4317772065446 659706976665 769658139443 (-659706976666) (-439804651111)) TC0 hC0)
    (Q8K.treeCheckK_sound (Box.mk 549755813888 618475290624 824633720832 962072674304 4101883462173 4317772065446 769658139443 879609302221 (-659706976666) (-439804651111)) TC1 hC1))
    (Q8K.treeCheckK_sound (Box.mk 618475290624 687194767360 824633720832 962072674304 4101883462173 4317772065446 659706976665 879609302221 (-659706976666) (-439804651111)) TC2 hC2))
theorem pilot_B3Q8p5c73s59 : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) (fun (p : NSDFormPoint) => RegUinfQB p \/ Smale6AllMasses.CaseIpB2.NSVUP.QHybrid.PiSide p) pbox :=
  (HQfromT4.q8_of_t4K 549755813888 687194767360 824633720832 962072674304 3885994858900 4317772065449
      Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q0.pilot_T4G001q0 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q1.pilot_T4G001q1 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q2.pilot_T4G001q2 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q3.pilot_T4G001q3 (by decide) (by decide) pbox (by decide) hK)

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s59

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s8

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSVPol
open Smale6AllMasses.CaseIpB2.NSDFormGb

def pbox : Box := { a0 := 549755813888, b0 := 618475290624, a1 := 824633720832, b1 := 962072674304, a2 := 3993939160537, b2 := 4101883462173, a3 := 824633720832, b3 := 852121511526, a4 := (-714682558055), b4 := (-659706976666) }
noncomputable def TC0 : NSTree := unpackT2 (nat_lit 0x61fff45)
theorem hC0 : Smale6AllMasses.CaseIpB2.NSWV.Q8K.treeCheckK pbox 255 TC0 = (true, []) := kdecide%
theorem hK : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) Q8K.RegK pbox :=
  (Q8K.treeCheckK_sound pbox TC0 hC0)
theorem pilot_B3Q8p5c73s8 : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) (fun (p : NSDFormPoint) => RegUinfQB p \/ Smale6AllMasses.CaseIpB2.NSVUP.QHybrid.PiSide p) pbox :=
  (HQfromT4.q8_of_t4K 549755813888 687194767360 824633720832 962072674304 3885994858900 4317772065449
      Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q0.pilot_T4G001q0 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q1.pilot_T4G001q1 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q2.pilot_T4G001q2 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q3.pilot_T4G001q3 (by decide) (by decide) pbox (by decide) hK)

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s8

namespace Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s9

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSVPol
open Smale6AllMasses.CaseIpB2.NSDFormGb

def pbox : Box := { a0 := 549755813888, b0 := 618475290624, a1 := 824633720832, b1 := 962072674304, a2 := 3993939160537, b2 := 4101883462173, a3 := 852121511526, b3 := 879609302221, a4 := (-714682558055), b4 := (-687194767361) }
noncomputable def TC0 : NSTree := unpackT2 (nat_lit 0x61fff45)
theorem hC0 : Smale6AllMasses.CaseIpB2.NSWV.Q8K.treeCheckK pbox 255 TC0 = (true, []) := kdecide%
theorem hK : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) Q8K.RegK pbox :=
  (Q8K.treeCheckK_sound pbox TC0 hC0)
theorem pilot_B3Q8p5c73s9 : KillOKPol Smale6AllMasses.CaseIpB2.NSVPol.UinfAt (fun (p : NSDFormPoint) (_t : Real) (Y : Complex) => Y = p.Q / p.P /\ norm Y <= 8 / 5) (fun (p : NSDFormPoint) => RegUinfQB p \/ Smale6AllMasses.CaseIpB2.NSVUP.QHybrid.PiSide p) pbox :=
  (HQfromT4.q8_of_t4K 549755813888 687194767360 824633720832 962072674304 3885994858900 4317772065449
      Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q0.pilot_T4G001q0 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q1.pilot_T4G001q1 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q2.pilot_T4G001q2 Smale6AllMasses.CaseIpB2.NSO2.SlabCert.T4G001q3.pilot_T4G001q3 (by decide) (by decide) pbox (by decide) hK)

end Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s9

#print axioms Smale6AllMasses.CaseIpB2.NSO2.SlabCert.B3Q8p5c73s9.pilot_B3Q8p5c73s9
