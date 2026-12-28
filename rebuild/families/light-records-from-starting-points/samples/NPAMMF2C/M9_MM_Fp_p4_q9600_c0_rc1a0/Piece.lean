import NPAMMF2.KeyC0FMMXLV1
import NPAMMF2.PieceC0FMMXK45V1
import NPAMMF2.LightFE45HV1
import NPAMMF2C.M9_MM_Fp_p4_q9600_c0_rc1a0.UD
import NPAMMF2C.M9_MM_Fp_p4_q9600_c0_rc1a0.L0
import NPAMMF2C.M9_MM_Fp_p4_q9600_c0_rc1a0.L1
import NPAMMF2C.M9_MM_Fp_p4_q9600_c0_rc1a0.L2
import NPAMMF2C.M9_MM_Fp_p4_q9600_c0_rc1a0.L3
import NPAMMF2C.M9_MM_Fp_p4_q9600_c0_rc1a0.L4

set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! # NPAMMF2C.M9_MM_Fp_p4_q9600_c0_rc1a0.Piece (npaMMF2 npa_kt4_emit_fconemm_v2): the MM C0F order-4 F cone piece from light records over p [3/4, 13/16], q [24/25, 1], q_c [1/8, 1/4] -/

namespace NPAMMF2C.M9_MM_Fp_p4_q9600_c0_rc1a0

open HA1.GK CHTail.GK L8B.F1.Iv HA1.GK.TM2 HRA1.RA NPAL1.RAG NPAL1.FNR
open KT4B (toCE toD)
open NPASUB NPASUB.SC

noncomputable section

noncomputable def RcL : List KT4X.CRec := [r000, r001, r002, r003, r004, r005, r006, r007, r008, r009, r010, r011, r012, r013, r014, r015, r016, r017, r018, r019, r020, r021, r022, r023, r024, r025, r026, r027, r028, r029, r030, r031, r032, r033, r034, r035, r036, r037, r038, r039, r040, r041, r042, r043, r044, r045, r046, r047, r048, r049, r050, r051, r052, r053, r054, r055, r056, r057, r058, r059, r060, r061, r062, r063, r064, r065, r066, r067, r068, r069, r070, r071, r072, r073, r074, r075, r076, r077, r078, r079, r080, r081, r082, r083, r084, r085, r086, r087, r088, r089, r090, r091, r092, r093, r094, r095, r096, r097, r098, r099, r100, r101, r102, r103, r104, r105, r106, r107, r108, r109, r110, r111, r112, r113, r114, r115, r116, r117, r118, r119]
noncomputable def tagL : List (Fin 10) := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9]
noncomputable def kcL : List Nat := [10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 10, 10, 10, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 10, 10, 10, 11, 11, 12, 12, 12, 12, 12, 12, 2, 3, 3, 2, 2, 3, 2, 3, 3, 2, 2, 3, 3, 2, 2, 3, 3, 2, 3, 2, 2, 3, 3, 2, 3, 2, 2, 3, 3, 2, 4, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def rec (i : Fin 120) : KT4L.Rec := KT4X.ofC (RcL.getD i.val r000)
noncomputable def rcF (i : Fin 120) : Nat := KT4X.rcC (RcL.getD i.val r000)
noncomputable def tag (i : Fin 120) : Fin 10 := tagL.getD i.val 0
noncomputable def kcN (i : Fin 120) : Nat := kcL.getD i.val 0
noncomputable def phL (a : Fin 10) : KT4L.LE := match a with
  | ⟨0, _⟩ => phA
  | ⟨1, _⟩ => phA
  | ⟨2, _⟩ => phA
  | ⟨3, _⟩ => phC
  | ⟨4, _⟩ => phC
  | ⟨5, _⟩ => phB
  | ⟨6, _⟩ => phB
  | ⟨7, _⟩ => phD
  | ⟨8, _⟩ => phD
  | ⟨9, _⟩ => phA
  | ⟨n + 10, h⟩ => absurd h (by omega)
noncomputable def esL : List (List KT4L.LE) := [[KT4X.kill NPAMMF2L.KeyC0FMMX.k0 10, phA], [KT4X.kill NPAMMF2L.KeyC0FMMX.k0 10, phA], [KT4X.kill NPAMMF2L.KeyC0FMMX.k0 10, phA], [KT4X.kill NPAMMF2L.KeyC0FMMX.k0 10, phA], [KT4X.kill NPAMMF2L.KeyC0FMMX.k0 10, phA], [KT4X.kill NPAMMF2L.KeyC0FMMX.k0 10, phA], [KT4X.kill NPAMMF2L.KeyC0FMMX.k0 10, phA], [KT4X.kill NPAMMF2L.KeyC0FMMX.k0 10, phA], [KT4X.kill NPAMMF2L.KeyC0FMMX.k0 11, phA], [KT4X.kill NPAMMF2L.KeyC0FMMX.k0 11, phA], [KT4X.kill NPAMMF2L.KeyC0FMMX.k0 11, phA], [KT4X.kill NPAMMF2L.KeyC0FMMX.k0 11, phA], [KT4X.kill NPAMMF2L.KeyC0FMMX.k1 11, phA], [KT4X.kill NPAMMF2L.KeyC0FMMX.k1 11, phA], [KT4X.kill NPAMMF2L.KeyC0FMMX.k1 11, phA], [KT4X.kill NPAMMF2L.KeyC0FMMX.k1 11, phA], [KT4X.kill NPAMMF2L.KeyC0FMMX.k1 11, phA], [KT4X.kill NPAMMF2L.KeyC0FMMX.k1 11, phA], [KT4X.kill NPAMMF2L.KeyC0FMMX.k1 11, phA], [KT4X.kill NPAMMF2L.KeyC0FMMX.k1 11, phA], [KT4X.kill NPAMMF2L.KeyC0FMMX.k1 10, phA], [KT4X.kill NPAMMF2L.KeyC0FMMX.k1 10, phA], [KT4X.kill NPAMMF2L.KeyC0FMMX.k1 10, phA], [KT4X.kill NPAMMF2L.KeyC0FMMX.k1 10, phA], [hs2_0, phA], [hs2_0, phA], [hs2_0, phA], [hs2_0, phA], [hs2_0, phA], [hs2_0, phA], [hs2_0, phA], [hs2_0, phA], [hs2_0, phA], [hs2_0, phA], [hs2_0, phA], [hs2_0, phA], [KT4X.kill NPAMMF2L.KeyC0FMMX.k3 10, phC], [KT4X.kill NPAMMF2L.KeyC0FMMX.k3 10, phC], [KT4X.kill NPAMMF2L.KeyC0FMMX.k3 10, phC], [KT4X.kill NPAMMF2L.KeyC0FMMX.k3 10, phC], [KT4X.kill NPAMMF2L.KeyC0FMMX.k3 11, phC], [KT4X.kill NPAMMF2L.KeyC0FMMX.k3 11, phC], [KT4X.kill NPAMMF2L.KeyC0FMMX.k4 12, phC], [KT4X.kill NPAMMF2L.KeyC0FMMX.k4 12, phC], [KT4X.kill NPAMMF2L.KeyC0FMMX.k4 12, phC], [KT4X.kill NPAMMF2L.KeyC0FMMX.k4 12, phC], [KT4X.kill NPAMMF2L.KeyC0FMMX.k4 12, phC], [KT4X.kill NPAMMF2L.KeyC0FMMX.k4 12, phC], [KT4X.kill NPAMMF2L.KeyC0FMMX.k5 2, phB], [KT4X.kill NPAMMF2L.KeyC0FMMX.k5 3, phB], [KT4X.kill NPAMMF2L.KeyC0FMMX.k5 3, phB], [KT4X.kill NPAMMF2L.KeyC0FMMX.k5 2, phB], [KT4X.kill NPAMMF2L.KeyC0FMMX.k5 2, phB], [KT4X.kill NPAMMF2L.KeyC0FMMX.k5 3, phB], [KT4X.kill NPAMMF2L.KeyC0FMMX.k5 2, phB], [KT4X.kill NPAMMF2L.KeyC0FMMX.k5 3, phB], [KT4X.kill NPAMMF2L.KeyC0FMMX.k5 3, phB], [KT4X.kill NPAMMF2L.KeyC0FMMX.k5 2, phB], [KT4X.kill NPAMMF2L.KeyC0FMMX.k5 2, phB], [KT4X.kill NPAMMF2L.KeyC0FMMX.k5 3, phB], [KT4X.kill NPAMMF2L.KeyC0FMMX.k6 3, phB], [KT4X.kill NPAMMF2L.KeyC0FMMX.k6 2, phB], [KT4X.kill NPAMMF2L.KeyC0FMMX.k6 2, phB], [KT4X.kill NPAMMF2L.KeyC0FMMX.k6 3, phB], [KT4X.kill NPAMMF2L.KeyC0FMMX.k6 3, phB], [KT4X.kill NPAMMF2L.KeyC0FMMX.k6 2, phB], [KT4X.kill NPAMMF2L.KeyC0FMMX.k6 3, phB], [KT4X.kill NPAMMF2L.KeyC0FMMX.k6 2, phB], [KT4X.kill NPAMMF2L.KeyC0FMMX.k6 2, phB], [KT4X.kill NPAMMF2L.KeyC0FMMX.k6 3, phB], [KT4X.kill NPAMMF2L.KeyC0FMMX.k6 3, phB], [KT4X.kill NPAMMF2L.KeyC0FMMX.k6 2, phB], [KT4X.kill NPAMMF2L.KeyC0FMMX.k7 3, phD], [KT4X.kill NPAMMF2L.KeyC0FMMX.k7 2, phD], [KT4X.kill NPAMMF2L.KeyC0FMMX.k7 2, phD], [KT4X.kill NPAMMF2L.KeyC0FMMX.k7 3, phD], [KT4X.kill NPAMMF2L.KeyC0FMMX.k7 3, phD], [KT4X.kill NPAMMF2L.KeyC0FMMX.k7 2, phD], [KT4X.kill NPAMMF2L.KeyC0FMMX.k8 4, phD], [KT4X.kill NPAMMF2L.KeyC0FMMX.k8 4, phD], [KT4X.kill NPAMMF2L.KeyC0FMMX.k8 4, phD], [KT4X.kill NPAMMF2L.KeyC0FMMX.k8 4, phD], [KT4X.kill NPAMMF2L.KeyC0FMMX.k8 4, phD], [KT4X.kill NPAMMF2L.KeyC0FMMX.k8 4, phD], [hs9_0, phA], [hs9_0, phA], [hs9_0, phA], [hs9_0, phA], [hs9_0, phA], [hs9_0, phA], [hs9_0, phA], [hs9_0, phA], [hs9_0, phA], [hs9_0, phA], [hs9_0, phA], [hs9_0, phA], [hs9_0, phA], [hs9_0, phA], [hs9_0, phA], [hs9_0, phA], [hs9_0, phA], [hs9_0, phA], [hs9_0, phA], [hs9_0, phA], [hs9_0, phA], [hs9_0, phA], [hs9_0, phA], [hs9_0, phA], [hs9_0, phA], [hs9_0, phA], [hs9_0, phA], [hs9_0, phA], [hs9_0, phA], [hs9_0, phA], [hs9_0, phA], [hs9_0, phA], [hs9_0, phA], [hs9_0, phA], [hs9_0, phA], [hs9_0, phA]]
noncomputable def es (i : Fin 120) : List KT4L.LE := esL.getD i.val []
noncomputable def ktL : List NPRLC3.EK43.KT := [.leaf 10, .leaf 10, .leaf 10, .leaf 10, .leaf 10, .leaf 10, .leaf 10, .leaf 10, .leaf 11, .leaf 11, .leaf 11, .leaf 11, .leaf 11, .leaf 11, .leaf 11, .leaf 11, .leaf 11, .leaf 11, .leaf 11, .leaf 11, .leaf 10, .leaf 10, .leaf 10, .leaf 10, .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0), .leaf 10, .leaf 10, .leaf 10, .leaf 10, .leaf 11, .leaf 11, .leaf 12, .leaf 12, .leaf 12, .leaf 12, .leaf 12, .leaf 12, .leaf 2, .leaf 3, .leaf 3, .leaf 2, .leaf 2, .leaf 3, .leaf 2, .leaf 3, .leaf 3, .leaf 2, .leaf 2, .leaf 3, .leaf 3, .leaf 2, .leaf 2, .leaf 3, .leaf 3, .leaf 2, .leaf 3, .leaf 2, .leaf 2, .leaf 3, .leaf 3, .leaf 2, .leaf 3, .leaf 2, .leaf 2, .leaf 3, .leaf 3, .leaf 2, .leaf 4, .leaf 4, .leaf 4, .leaf 4, .leaf 4, .leaf 4, .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0), .hs (0, 0, 0, 0, 0, 0)]
noncomputable def on (_ : Fin 10) : Nat → Bool := fun _ => true
noncomputable def T (i : Fin 120) : KDataT := twin (toD (NPAMMF2.KeyC0FMMXLV1.KL (tag i)) (rec i))
noncomputable def Qs (i : Fin 120) : Nat → CE := QsC (toD (NPAMMF2.KeyC0FMMXLV1.KL (tag i)) (rec i))
noncomputable def R (i : Fin 120) : NPTL1.PT2.RectZ := NPRL1.LGT.rectOf (on (tag i)) (rcF i)
noncomputable def kt (i : Fin 120) : NPRLC3.EK43.KT := ktL.getD i.val (.leaf 0)
noncomputable def cenK (a : Fin 10) : Nat → Int := match a with
  | ⟨0, _⟩ => (toD (NPAMMF2.KeyC0FMMXLV1.KL ⟨0, by decide⟩) (KT4X.ofC r000)).pc
  | ⟨1, _⟩ => (toD (NPAMMF2.KeyC0FMMXLV1.KL ⟨1, by decide⟩) (KT4X.ofC r012)).pc
  | ⟨2, _⟩ => (toD (NPAMMF2.KeyC0FMMXLV1.KL ⟨2, by decide⟩) (KT4X.ofC r024)).pc
  | ⟨3, _⟩ => (toD (NPAMMF2.KeyC0FMMXLV1.KL ⟨3, by decide⟩) (KT4X.ofC r036)).pc
  | ⟨4, _⟩ => (toD (NPAMMF2.KeyC0FMMXLV1.KL ⟨4, by decide⟩) (KT4X.ofC r042)).pc
  | ⟨5, _⟩ => (toD (NPAMMF2.KeyC0FMMXLV1.KL ⟨5, by decide⟩) (KT4X.ofC r048)).pc
  | ⟨6, _⟩ => (toD (NPAMMF2.KeyC0FMMXLV1.KL ⟨6, by decide⟩) (KT4X.ofC r060)).pc
  | ⟨7, _⟩ => (toD (NPAMMF2.KeyC0FMMXLV1.KL ⟨7, by decide⟩) (KT4X.ofC r072)).pc
  | ⟨8, _⟩ => (toD (NPAMMF2.KeyC0FMMXLV1.KL ⟨8, by decide⟩) (KT4X.ofC r078)).pc
  | ⟨9, _⟩ => (toD (NPAMMF2.KeyC0FMMXLV1.KL ⟨9, by decide⟩) (KT4X.ofC r084)).pc
  | ⟨n + 10, h⟩ => absurd h (by omega)
noncomputable def widK (a : Fin 10) : Nat → Int := match a with
  | ⟨0, _⟩ => (toD (NPAMMF2.KeyC0FMMXLV1.KL ⟨0, by decide⟩) (KT4X.ofC r000)).h
  | ⟨1, _⟩ => (toD (NPAMMF2.KeyC0FMMXLV1.KL ⟨1, by decide⟩) (KT4X.ofC r012)).h
  | ⟨2, _⟩ => (toD (NPAMMF2.KeyC0FMMXLV1.KL ⟨2, by decide⟩) (KT4X.ofC r024)).h
  | ⟨3, _⟩ => (toD (NPAMMF2.KeyC0FMMXLV1.KL ⟨3, by decide⟩) (KT4X.ofC r036)).h
  | ⟨4, _⟩ => (toD (NPAMMF2.KeyC0FMMXLV1.KL ⟨4, by decide⟩) (KT4X.ofC r042)).h
  | ⟨5, _⟩ => (toD (NPAMMF2.KeyC0FMMXLV1.KL ⟨5, by decide⟩) (KT4X.ofC r048)).h
  | ⟨6, _⟩ => (toD (NPAMMF2.KeyC0FMMXLV1.KL ⟨6, by decide⟩) (KT4X.ofC r060)).h
  | ⟨7, _⟩ => (toD (NPAMMF2.KeyC0FMMXLV1.KL ⟨7, by decide⟩) (KT4X.ofC r072)).h
  | ⟨8, _⟩ => (toD (NPAMMF2.KeyC0FMMXLV1.KL ⟨8, by decide⟩) (KT4X.ofC r078)).h
  | ⟨9, _⟩ => (toD (NPAMMF2.KeyC0FMMXLV1.KL ⟨9, by decide⟩) (KT4X.ofC r084)).h
  | ⟨n + 10, h⟩ => absurd h (by omega)

theorem facts : ∀ i : Fin 120, KT4Y.FactsA (NPAMMF2.KeyC0FMMXLV1.KL (tag i)) (rec i) (es i) (rcF i) := fun i => match i with
  | ⟨0, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok0 ok000
  | ⟨1, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok0 ok001
  | ⟨2, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok0 ok002
  | ⟨3, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok0 ok003
  | ⟨4, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok0 ok004
  | ⟨5, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok0 ok005
  | ⟨6, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok0 ok006
  | ⟨7, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok0 ok007
  | ⟨8, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok0 ok008
  | ⟨9, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok0 ok009
  | ⟨10, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok0 ok010
  | ⟨11, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok0 ok011
  | ⟨12, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok1 ok012
  | ⟨13, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok1 ok013
  | ⟨14, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok1 ok014
  | ⟨15, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok1 ok015
  | ⟨16, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok1 ok016
  | ⟨17, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok1 ok017
  | ⟨18, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok1 ok018
  | ⟨19, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok1 ok019
  | ⟨20, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok1 ok020
  | ⟨21, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok1 ok021
  | ⟨22, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok1 ok022
  | ⟨23, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok1 ok023
  | ⟨24, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok2 ok024
  | ⟨25, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok2 ok025
  | ⟨26, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok2 ok026
  | ⟨27, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok2 ok027
  | ⟨28, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok2 ok028
  | ⟨29, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok2 ok029
  | ⟨30, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok2 ok030
  | ⟨31, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok2 ok031
  | ⟨32, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok2 ok032
  | ⟨33, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok2 ok033
  | ⟨34, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok2 ok034
  | ⟨35, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok2 ok035
  | ⟨36, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok3 ok036
  | ⟨37, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok3 ok037
  | ⟨38, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok3 ok038
  | ⟨39, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok3 ok039
  | ⟨40, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok3 ok040
  | ⟨41, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok3 ok041
  | ⟨42, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok4 ok042
  | ⟨43, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok4 ok043
  | ⟨44, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok4 ok044
  | ⟨45, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok4 ok045
  | ⟨46, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok4 ok046
  | ⟨47, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok4 ok047
  | ⟨48, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok5 ok048
  | ⟨49, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok5 ok049
  | ⟨50, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok5 ok050
  | ⟨51, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok5 ok051
  | ⟨52, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok5 ok052
  | ⟨53, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok5 ok053
  | ⟨54, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok5 ok054
  | ⟨55, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok5 ok055
  | ⟨56, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok5 ok056
  | ⟨57, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok5 ok057
  | ⟨58, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok5 ok058
  | ⟨59, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok5 ok059
  | ⟨60, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok6 ok060
  | ⟨61, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok6 ok061
  | ⟨62, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok6 ok062
  | ⟨63, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok6 ok063
  | ⟨64, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok6 ok064
  | ⟨65, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok6 ok065
  | ⟨66, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok6 ok066
  | ⟨67, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok6 ok067
  | ⟨68, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok6 ok068
  | ⟨69, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok6 ok069
  | ⟨70, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok6 ok070
  | ⟨71, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok6 ok071
  | ⟨72, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok7 ok072
  | ⟨73, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok7 ok073
  | ⟨74, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok7 ok074
  | ⟨75, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok7 ok075
  | ⟨76, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok7 ok076
  | ⟨77, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok7 ok077
  | ⟨78, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok8 ok078
  | ⟨79, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok8 ok079
  | ⟨80, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok8 ok080
  | ⟨81, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok8 ok081
  | ⟨82, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok8 ok082
  | ⟨83, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok8 ok083
  | ⟨84, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok9 ok084
  | ⟨85, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok9 ok085
  | ⟨86, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok9 ok086
  | ⟨87, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok9 ok087
  | ⟨88, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok9 ok088
  | ⟨89, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok9 ok089
  | ⟨90, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok9 ok090
  | ⟨91, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok9 ok091
  | ⟨92, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok9 ok092
  | ⟨93, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok9 ok093
  | ⟨94, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok9 ok094
  | ⟨95, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok9 ok095
  | ⟨96, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok9 ok096
  | ⟨97, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok9 ok097
  | ⟨98, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok9 ok098
  | ⟨99, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok9 ok099
  | ⟨100, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok9 ok100
  | ⟨101, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok9 ok101
  | ⟨102, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok9 ok102
  | ⟨103, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok9 ok103
  | ⟨104, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok9 ok104
  | ⟨105, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok9 ok105
  | ⟨106, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok9 ok106
  | ⟨107, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok9 ok107
  | ⟨108, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok9 ok108
  | ⟨109, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok9 ok109
  | ⟨110, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok9 ok110
  | ⟨111, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok9 ok111
  | ⟨112, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok9 ok112
  | ⟨113, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok9 ok113
  | ⟨114, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok9 ok114
  | ⟨115, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok9 ok115
  | ⟨116, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok9 ok116
  | ⟨117, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok9 ok117
  | ⟨118, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok9 ok118
  | ⟨119, _⟩ => KT4Y.cA2_facts NPAMMF2L.KeyC0FMMX.ok9 ok119
  | ⟨n + 120, h⟩ => absurd h (by omega)

theorem hcen : ∀ i : Fin 120, (toD (NPAMMF2.KeyC0FMMXLV1.KL (tag i)) (rec i)).pc = cenK (tag i) := fun i => match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl
  | ⟨5, _⟩ => rfl
  | ⟨6, _⟩ => rfl
  | ⟨7, _⟩ => rfl
  | ⟨8, _⟩ => rfl
  | ⟨9, _⟩ => rfl
  | ⟨10, _⟩ => rfl
  | ⟨11, _⟩ => rfl
  | ⟨12, _⟩ => rfl
  | ⟨13, _⟩ => rfl
  | ⟨14, _⟩ => rfl
  | ⟨15, _⟩ => rfl
  | ⟨16, _⟩ => rfl
  | ⟨17, _⟩ => rfl
  | ⟨18, _⟩ => rfl
  | ⟨19, _⟩ => rfl
  | ⟨20, _⟩ => rfl
  | ⟨21, _⟩ => rfl
  | ⟨22, _⟩ => rfl
  | ⟨23, _⟩ => rfl
  | ⟨24, _⟩ => rfl
  | ⟨25, _⟩ => rfl
  | ⟨26, _⟩ => rfl
  | ⟨27, _⟩ => rfl
  | ⟨28, _⟩ => rfl
  | ⟨29, _⟩ => rfl
  | ⟨30, _⟩ => rfl
  | ⟨31, _⟩ => rfl
  | ⟨32, _⟩ => rfl
  | ⟨33, _⟩ => rfl
  | ⟨34, _⟩ => rfl
  | ⟨35, _⟩ => rfl
  | ⟨36, _⟩ => rfl
  | ⟨37, _⟩ => rfl
  | ⟨38, _⟩ => rfl
  | ⟨39, _⟩ => rfl
  | ⟨40, _⟩ => rfl
  | ⟨41, _⟩ => rfl
  | ⟨42, _⟩ => rfl
  | ⟨43, _⟩ => rfl
  | ⟨44, _⟩ => rfl
  | ⟨45, _⟩ => rfl
  | ⟨46, _⟩ => rfl
  | ⟨47, _⟩ => rfl
  | ⟨48, _⟩ => rfl
  | ⟨49, _⟩ => rfl
  | ⟨50, _⟩ => rfl
  | ⟨51, _⟩ => rfl
  | ⟨52, _⟩ => rfl
  | ⟨53, _⟩ => rfl
  | ⟨54, _⟩ => rfl
  | ⟨55, _⟩ => rfl
  | ⟨56, _⟩ => rfl
  | ⟨57, _⟩ => rfl
  | ⟨58, _⟩ => rfl
  | ⟨59, _⟩ => rfl
  | ⟨60, _⟩ => rfl
  | ⟨61, _⟩ => rfl
  | ⟨62, _⟩ => rfl
  | ⟨63, _⟩ => rfl
  | ⟨64, _⟩ => rfl
  | ⟨65, _⟩ => rfl
  | ⟨66, _⟩ => rfl
  | ⟨67, _⟩ => rfl
  | ⟨68, _⟩ => rfl
  | ⟨69, _⟩ => rfl
  | ⟨70, _⟩ => rfl
  | ⟨71, _⟩ => rfl
  | ⟨72, _⟩ => rfl
  | ⟨73, _⟩ => rfl
  | ⟨74, _⟩ => rfl
  | ⟨75, _⟩ => rfl
  | ⟨76, _⟩ => rfl
  | ⟨77, _⟩ => rfl
  | ⟨78, _⟩ => rfl
  | ⟨79, _⟩ => rfl
  | ⟨80, _⟩ => rfl
  | ⟨81, _⟩ => rfl
  | ⟨82, _⟩ => rfl
  | ⟨83, _⟩ => rfl
  | ⟨84, _⟩ => rfl
  | ⟨85, _⟩ => rfl
  | ⟨86, _⟩ => rfl
  | ⟨87, _⟩ => rfl
  | ⟨88, _⟩ => rfl
  | ⟨89, _⟩ => rfl
  | ⟨90, _⟩ => rfl
  | ⟨91, _⟩ => rfl
  | ⟨92, _⟩ => rfl
  | ⟨93, _⟩ => rfl
  | ⟨94, _⟩ => rfl
  | ⟨95, _⟩ => rfl
  | ⟨96, _⟩ => rfl
  | ⟨97, _⟩ => rfl
  | ⟨98, _⟩ => rfl
  | ⟨99, _⟩ => rfl
  | ⟨100, _⟩ => rfl
  | ⟨101, _⟩ => rfl
  | ⟨102, _⟩ => rfl
  | ⟨103, _⟩ => rfl
  | ⟨104, _⟩ => rfl
  | ⟨105, _⟩ => rfl
  | ⟨106, _⟩ => rfl
  | ⟨107, _⟩ => rfl
  | ⟨108, _⟩ => rfl
  | ⟨109, _⟩ => rfl
  | ⟨110, _⟩ => rfl
  | ⟨111, _⟩ => rfl
  | ⟨112, _⟩ => rfl
  | ⟨113, _⟩ => rfl
  | ⟨114, _⟩ => rfl
  | ⟨115, _⟩ => rfl
  | ⟨116, _⟩ => rfl
  | ⟨117, _⟩ => rfl
  | ⟨118, _⟩ => rfl
  | ⟨119, _⟩ => rfl
  | ⟨n + 120, h⟩ => absurd h (by omega)

theorem hwid : ∀ i : Fin 120, (toD (NPAMMF2.KeyC0FMMXLV1.KL (tag i)) (rec i)).h = widK (tag i) := fun i => match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl
  | ⟨5, _⟩ => rfl
  | ⟨6, _⟩ => rfl
  | ⟨7, _⟩ => rfl
  | ⟨8, _⟩ => rfl
  | ⟨9, _⟩ => rfl
  | ⟨10, _⟩ => rfl
  | ⟨11, _⟩ => rfl
  | ⟨12, _⟩ => rfl
  | ⟨13, _⟩ => rfl
  | ⟨14, _⟩ => rfl
  | ⟨15, _⟩ => rfl
  | ⟨16, _⟩ => rfl
  | ⟨17, _⟩ => rfl
  | ⟨18, _⟩ => rfl
  | ⟨19, _⟩ => rfl
  | ⟨20, _⟩ => rfl
  | ⟨21, _⟩ => rfl
  | ⟨22, _⟩ => rfl
  | ⟨23, _⟩ => rfl
  | ⟨24, _⟩ => rfl
  | ⟨25, _⟩ => rfl
  | ⟨26, _⟩ => rfl
  | ⟨27, _⟩ => rfl
  | ⟨28, _⟩ => rfl
  | ⟨29, _⟩ => rfl
  | ⟨30, _⟩ => rfl
  | ⟨31, _⟩ => rfl
  | ⟨32, _⟩ => rfl
  | ⟨33, _⟩ => rfl
  | ⟨34, _⟩ => rfl
  | ⟨35, _⟩ => rfl
  | ⟨36, _⟩ => rfl
  | ⟨37, _⟩ => rfl
  | ⟨38, _⟩ => rfl
  | ⟨39, _⟩ => rfl
  | ⟨40, _⟩ => rfl
  | ⟨41, _⟩ => rfl
  | ⟨42, _⟩ => rfl
  | ⟨43, _⟩ => rfl
  | ⟨44, _⟩ => rfl
  | ⟨45, _⟩ => rfl
  | ⟨46, _⟩ => rfl
  | ⟨47, _⟩ => rfl
  | ⟨48, _⟩ => rfl
  | ⟨49, _⟩ => rfl
  | ⟨50, _⟩ => rfl
  | ⟨51, _⟩ => rfl
  | ⟨52, _⟩ => rfl
  | ⟨53, _⟩ => rfl
  | ⟨54, _⟩ => rfl
  | ⟨55, _⟩ => rfl
  | ⟨56, _⟩ => rfl
  | ⟨57, _⟩ => rfl
  | ⟨58, _⟩ => rfl
  | ⟨59, _⟩ => rfl
  | ⟨60, _⟩ => rfl
  | ⟨61, _⟩ => rfl
  | ⟨62, _⟩ => rfl
  | ⟨63, _⟩ => rfl
  | ⟨64, _⟩ => rfl
  | ⟨65, _⟩ => rfl
  | ⟨66, _⟩ => rfl
  | ⟨67, _⟩ => rfl
  | ⟨68, _⟩ => rfl
  | ⟨69, _⟩ => rfl
  | ⟨70, _⟩ => rfl
  | ⟨71, _⟩ => rfl
  | ⟨72, _⟩ => rfl
  | ⟨73, _⟩ => rfl
  | ⟨74, _⟩ => rfl
  | ⟨75, _⟩ => rfl
  | ⟨76, _⟩ => rfl
  | ⟨77, _⟩ => rfl
  | ⟨78, _⟩ => rfl
  | ⟨79, _⟩ => rfl
  | ⟨80, _⟩ => rfl
  | ⟨81, _⟩ => rfl
  | ⟨82, _⟩ => rfl
  | ⟨83, _⟩ => rfl
  | ⟨84, _⟩ => rfl
  | ⟨85, _⟩ => rfl
  | ⟨86, _⟩ => rfl
  | ⟨87, _⟩ => rfl
  | ⟨88, _⟩ => rfl
  | ⟨89, _⟩ => rfl
  | ⟨90, _⟩ => rfl
  | ⟨91, _⟩ => rfl
  | ⟨92, _⟩ => rfl
  | ⟨93, _⟩ => rfl
  | ⟨94, _⟩ => rfl
  | ⟨95, _⟩ => rfl
  | ⟨96, _⟩ => rfl
  | ⟨97, _⟩ => rfl
  | ⟨98, _⟩ => rfl
  | ⟨99, _⟩ => rfl
  | ⟨100, _⟩ => rfl
  | ⟨101, _⟩ => rfl
  | ⟨102, _⟩ => rfl
  | ⟨103, _⟩ => rfl
  | ⟨104, _⟩ => rfl
  | ⟨105, _⟩ => rfl
  | ⟨106, _⟩ => rfl
  | ⟨107, _⟩ => rfl
  | ⟨108, _⟩ => rfl
  | ⟨109, _⟩ => rfl
  | ⟨110, _⟩ => rfl
  | ⟨111, _⟩ => rfl
  | ⟨112, _⟩ => rfl
  | ⟨113, _⟩ => rfl
  | ⟨114, _⟩ => rfl
  | ⟨115, _⟩ => rfl
  | ⟨116, _⟩ => rfl
  | ⟨117, _⟩ => rfl
  | ⟨118, _⟩ => rfl
  | ⟨119, _⟩ => rfl
  | ⟨n + 120, h⟩ => absurd h (by omega)


theorem phEq0 : toCE (phL ⟨0, by decide⟩) = NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU ⟨0, by decide⟩ :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)
theorem phEq1 : toCE (phL ⟨1, by decide⟩) = NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU ⟨1, by decide⟩ :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)
theorem phEq2 : toCE (phL ⟨2, by decide⟩) = NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU ⟨2, by decide⟩ :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)
theorem phEq3 : toCE (phL ⟨3, by decide⟩) = NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU ⟨3, by decide⟩ :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)
theorem phEq4 : toCE (phL ⟨4, by decide⟩) = NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU ⟨4, by decide⟩ :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)
theorem phEq5 : toCE (phL ⟨5, by decide⟩) = NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU ⟨5, by decide⟩ :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)
theorem phEq6 : toCE (phL ⟨6, by decide⟩) = NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU ⟨6, by decide⟩ :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)
theorem phEq7 : toCE (phL ⟨7, by decide⟩) = NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU ⟨7, by decide⟩ :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)
theorem phEq8 : toCE (phL ⟨8, by decide⟩) = NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU ⟨8, by decide⟩ :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)
theorem phEq9 : toCE (phL ⟨9, by decide⟩) = NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU ⟨9, by decide⟩ :=
  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)

theorem phEq : ∀ a : Fin 10, toCE (phL a) = NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU a := fun a => match a with
  | ⟨0, _⟩ => phEq0
  | ⟨1, _⟩ => phEq1
  | ⟨2, _⟩ => phEq2
  | ⟨3, _⟩ => phEq3
  | ⟨4, _⟩ => phEq4
  | ⟨5, _⟩ => phEq5
  | ⟨6, _⟩ => phEq6
  | ⟨7, _⟩ => phEq7
  | ⟨8, _⟩ => phEq8
  | ⟨9, _⟩ => phEq9
  | ⟨n + 10, h⟩ => absurd h (by omega)

theorem hsCE2_0 : toCE hs2_0 = GBC146C1.NPAKC0F.CE.PFf_TKpD := NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)
theorem hsEq2_0 : NPAMMF2.KC0FMMX.HSMM.HT ⟨2, by decide⟩ (0, 0, 0, 0, 0, 0) = [toCE hs2_0] := by
  rw [hsCE2_0]
  rfl

theorem hsCE9_0 : toCE hs9_0 = GBC146C1.NPAKC0F.CE.PFe_TKpD := NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)
theorem hsEq9_0 : NPAMMF2.KC0FMMX.HSMM.HT ⟨9, by decide⟩ (0, 0, 0, 0, 0, 0) = [toCE hs9_0] := by
  rw [hsCE9_0]
  rfl

theorem okR000 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨0, by decide⟩) (kt ⟨0, by decide⟩) (Qs ⟨0, by decide⟩) (R ⟨0, by decide⟩) (T ⟨0, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨0, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨0, by decide⟩)) (facts ⟨0, by decide⟩) 10 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨0, by decide⟩) 10 (by decide +kernel))
    (phL (tag ⟨0, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨0, by decide⟩)) (hcen ⟨0, by decide⟩) (hwid ⟨0, by decide⟩) (on (tag ⟨0, by decide⟩))

theorem okR001 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨1, by decide⟩) (kt ⟨1, by decide⟩) (Qs ⟨1, by decide⟩) (R ⟨1, by decide⟩) (T ⟨1, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨1, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨1, by decide⟩)) (facts ⟨1, by decide⟩) 10 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨1, by decide⟩) 10 (by decide +kernel))
    (phL (tag ⟨1, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨1, by decide⟩)) (hcen ⟨1, by decide⟩) (hwid ⟨1, by decide⟩) (on (tag ⟨1, by decide⟩))

theorem okR002 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨2, by decide⟩) (kt ⟨2, by decide⟩) (Qs ⟨2, by decide⟩) (R ⟨2, by decide⟩) (T ⟨2, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨2, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨2, by decide⟩)) (facts ⟨2, by decide⟩) 10 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨2, by decide⟩) 10 (by decide +kernel))
    (phL (tag ⟨2, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨2, by decide⟩)) (hcen ⟨2, by decide⟩) (hwid ⟨2, by decide⟩) (on (tag ⟨2, by decide⟩))

theorem okR003 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨3, by decide⟩) (kt ⟨3, by decide⟩) (Qs ⟨3, by decide⟩) (R ⟨3, by decide⟩) (T ⟨3, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨3, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨3, by decide⟩)) (facts ⟨3, by decide⟩) 10 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨3, by decide⟩) 10 (by decide +kernel))
    (phL (tag ⟨3, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨3, by decide⟩)) (hcen ⟨3, by decide⟩) (hwid ⟨3, by decide⟩) (on (tag ⟨3, by decide⟩))

theorem okR004 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨4, by decide⟩) (kt ⟨4, by decide⟩) (Qs ⟨4, by decide⟩) (R ⟨4, by decide⟩) (T ⟨4, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨4, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨4, by decide⟩)) (facts ⟨4, by decide⟩) 10 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨4, by decide⟩) 10 (by decide +kernel))
    (phL (tag ⟨4, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨4, by decide⟩)) (hcen ⟨4, by decide⟩) (hwid ⟨4, by decide⟩) (on (tag ⟨4, by decide⟩))

theorem okR005 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨5, by decide⟩) (kt ⟨5, by decide⟩) (Qs ⟨5, by decide⟩) (R ⟨5, by decide⟩) (T ⟨5, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨5, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨5, by decide⟩)) (facts ⟨5, by decide⟩) 10 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨5, by decide⟩) 10 (by decide +kernel))
    (phL (tag ⟨5, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨5, by decide⟩)) (hcen ⟨5, by decide⟩) (hwid ⟨5, by decide⟩) (on (tag ⟨5, by decide⟩))

theorem okR006 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨6, by decide⟩) (kt ⟨6, by decide⟩) (Qs ⟨6, by decide⟩) (R ⟨6, by decide⟩) (T ⟨6, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨6, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨6, by decide⟩)) (facts ⟨6, by decide⟩) 10 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨6, by decide⟩) 10 (by decide +kernel))
    (phL (tag ⟨6, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨6, by decide⟩)) (hcen ⟨6, by decide⟩) (hwid ⟨6, by decide⟩) (on (tag ⟨6, by decide⟩))

theorem okR007 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨7, by decide⟩) (kt ⟨7, by decide⟩) (Qs ⟨7, by decide⟩) (R ⟨7, by decide⟩) (T ⟨7, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨7, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨7, by decide⟩)) (facts ⟨7, by decide⟩) 10 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨7, by decide⟩) 10 (by decide +kernel))
    (phL (tag ⟨7, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨7, by decide⟩)) (hcen ⟨7, by decide⟩) (hwid ⟨7, by decide⟩) (on (tag ⟨7, by decide⟩))

theorem okR008 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨8, by decide⟩) (kt ⟨8, by decide⟩) (Qs ⟨8, by decide⟩) (R ⟨8, by decide⟩) (T ⟨8, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨8, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨8, by decide⟩)) (facts ⟨8, by decide⟩) 11 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨8, by decide⟩) 11 (by decide +kernel))
    (phL (tag ⟨8, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨8, by decide⟩)) (hcen ⟨8, by decide⟩) (hwid ⟨8, by decide⟩) (on (tag ⟨8, by decide⟩))

theorem okR009 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨9, by decide⟩) (kt ⟨9, by decide⟩) (Qs ⟨9, by decide⟩) (R ⟨9, by decide⟩) (T ⟨9, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨9, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨9, by decide⟩)) (facts ⟨9, by decide⟩) 11 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨9, by decide⟩) 11 (by decide +kernel))
    (phL (tag ⟨9, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨9, by decide⟩)) (hcen ⟨9, by decide⟩) (hwid ⟨9, by decide⟩) (on (tag ⟨9, by decide⟩))

theorem okR010 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨10, by decide⟩) (kt ⟨10, by decide⟩) (Qs ⟨10, by decide⟩) (R ⟨10, by decide⟩) (T ⟨10, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨10, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨10, by decide⟩)) (facts ⟨10, by decide⟩) 11 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨10, by decide⟩) 11 (by decide +kernel))
    (phL (tag ⟨10, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨10, by decide⟩)) (hcen ⟨10, by decide⟩) (hwid ⟨10, by decide⟩) (on (tag ⟨10, by decide⟩))

theorem okR011 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨11, by decide⟩) (kt ⟨11, by decide⟩) (Qs ⟨11, by decide⟩) (R ⟨11, by decide⟩) (T ⟨11, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨11, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨11, by decide⟩)) (facts ⟨11, by decide⟩) 11 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨11, by decide⟩) 11 (by decide +kernel))
    (phL (tag ⟨11, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨11, by decide⟩)) (hcen ⟨11, by decide⟩) (hwid ⟨11, by decide⟩) (on (tag ⟨11, by decide⟩))

theorem okR012 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨12, by decide⟩) (kt ⟨12, by decide⟩) (Qs ⟨12, by decide⟩) (R ⟨12, by decide⟩) (T ⟨12, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨12, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨12, by decide⟩)) (facts ⟨12, by decide⟩) 11 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨12, by decide⟩) 11 (by decide +kernel))
    (phL (tag ⟨12, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨12, by decide⟩)) (hcen ⟨12, by decide⟩) (hwid ⟨12, by decide⟩) (on (tag ⟨12, by decide⟩))

theorem okR013 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨13, by decide⟩) (kt ⟨13, by decide⟩) (Qs ⟨13, by decide⟩) (R ⟨13, by decide⟩) (T ⟨13, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨13, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨13, by decide⟩)) (facts ⟨13, by decide⟩) 11 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨13, by decide⟩) 11 (by decide +kernel))
    (phL (tag ⟨13, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨13, by decide⟩)) (hcen ⟨13, by decide⟩) (hwid ⟨13, by decide⟩) (on (tag ⟨13, by decide⟩))

theorem okR014 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨14, by decide⟩) (kt ⟨14, by decide⟩) (Qs ⟨14, by decide⟩) (R ⟨14, by decide⟩) (T ⟨14, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨14, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨14, by decide⟩)) (facts ⟨14, by decide⟩) 11 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨14, by decide⟩) 11 (by decide +kernel))
    (phL (tag ⟨14, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨14, by decide⟩)) (hcen ⟨14, by decide⟩) (hwid ⟨14, by decide⟩) (on (tag ⟨14, by decide⟩))

theorem okR015 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨15, by decide⟩) (kt ⟨15, by decide⟩) (Qs ⟨15, by decide⟩) (R ⟨15, by decide⟩) (T ⟨15, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨15, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨15, by decide⟩)) (facts ⟨15, by decide⟩) 11 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨15, by decide⟩) 11 (by decide +kernel))
    (phL (tag ⟨15, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨15, by decide⟩)) (hcen ⟨15, by decide⟩) (hwid ⟨15, by decide⟩) (on (tag ⟨15, by decide⟩))

theorem okR016 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨16, by decide⟩) (kt ⟨16, by decide⟩) (Qs ⟨16, by decide⟩) (R ⟨16, by decide⟩) (T ⟨16, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨16, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨16, by decide⟩)) (facts ⟨16, by decide⟩) 11 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨16, by decide⟩) 11 (by decide +kernel))
    (phL (tag ⟨16, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨16, by decide⟩)) (hcen ⟨16, by decide⟩) (hwid ⟨16, by decide⟩) (on (tag ⟨16, by decide⟩))

theorem okR017 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨17, by decide⟩) (kt ⟨17, by decide⟩) (Qs ⟨17, by decide⟩) (R ⟨17, by decide⟩) (T ⟨17, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨17, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨17, by decide⟩)) (facts ⟨17, by decide⟩) 11 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨17, by decide⟩) 11 (by decide +kernel))
    (phL (tag ⟨17, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨17, by decide⟩)) (hcen ⟨17, by decide⟩) (hwid ⟨17, by decide⟩) (on (tag ⟨17, by decide⟩))

theorem okR018 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨18, by decide⟩) (kt ⟨18, by decide⟩) (Qs ⟨18, by decide⟩) (R ⟨18, by decide⟩) (T ⟨18, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨18, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨18, by decide⟩)) (facts ⟨18, by decide⟩) 11 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨18, by decide⟩) 11 (by decide +kernel))
    (phL (tag ⟨18, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨18, by decide⟩)) (hcen ⟨18, by decide⟩) (hwid ⟨18, by decide⟩) (on (tag ⟨18, by decide⟩))

theorem okR019 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨19, by decide⟩) (kt ⟨19, by decide⟩) (Qs ⟨19, by decide⟩) (R ⟨19, by decide⟩) (T ⟨19, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨19, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨19, by decide⟩)) (facts ⟨19, by decide⟩) 11 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨19, by decide⟩) 11 (by decide +kernel))
    (phL (tag ⟨19, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨19, by decide⟩)) (hcen ⟨19, by decide⟩) (hwid ⟨19, by decide⟩) (on (tag ⟨19, by decide⟩))

theorem okR020 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨20, by decide⟩) (kt ⟨20, by decide⟩) (Qs ⟨20, by decide⟩) (R ⟨20, by decide⟩) (T ⟨20, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨20, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨20, by decide⟩)) (facts ⟨20, by decide⟩) 10 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨20, by decide⟩) 10 (by decide +kernel))
    (phL (tag ⟨20, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨20, by decide⟩)) (hcen ⟨20, by decide⟩) (hwid ⟨20, by decide⟩) (on (tag ⟨20, by decide⟩))

theorem okR021 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨21, by decide⟩) (kt ⟨21, by decide⟩) (Qs ⟨21, by decide⟩) (R ⟨21, by decide⟩) (T ⟨21, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨21, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨21, by decide⟩)) (facts ⟨21, by decide⟩) 10 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨21, by decide⟩) 10 (by decide +kernel))
    (phL (tag ⟨21, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨21, by decide⟩)) (hcen ⟨21, by decide⟩) (hwid ⟨21, by decide⟩) (on (tag ⟨21, by decide⟩))

theorem okR022 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨22, by decide⟩) (kt ⟨22, by decide⟩) (Qs ⟨22, by decide⟩) (R ⟨22, by decide⟩) (T ⟨22, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨22, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨22, by decide⟩)) (facts ⟨22, by decide⟩) 10 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨22, by decide⟩) 10 (by decide +kernel))
    (phL (tag ⟨22, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨22, by decide⟩)) (hcen ⟨22, by decide⟩) (hwid ⟨22, by decide⟩) (on (tag ⟨22, by decide⟩))

theorem okR023 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨23, by decide⟩) (kt ⟨23, by decide⟩) (Qs ⟨23, by decide⟩) (R ⟨23, by decide⟩) (T ⟨23, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨23, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨23, by decide⟩)) (facts ⟨23, by decide⟩) 10 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨23, by decide⟩) 10 (by decide +kernel))
    (phL (tag ⟨23, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨23, by decide⟩)) (hcen ⟨23, by decide⟩) (hwid ⟨23, by decide⟩) (on (tag ⟨23, by decide⟩))

theorem okR024 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨24, by decide⟩) (kt ⟨24, by decide⟩) (Qs ⟨24, by decide⟩) (R ⟨24, by decide⟩) (T ⟨24, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨24, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨24, by decide⟩)) (facts ⟨24, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq2_0
    (phL (tag ⟨24, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨24, by decide⟩)) (hcen ⟨24, by decide⟩) (hwid ⟨24, by decide⟩) (on (tag ⟨24, by decide⟩))

theorem okR025 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨25, by decide⟩) (kt ⟨25, by decide⟩) (Qs ⟨25, by decide⟩) (R ⟨25, by decide⟩) (T ⟨25, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨25, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨25, by decide⟩)) (facts ⟨25, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq2_0
    (phL (tag ⟨25, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨25, by decide⟩)) (hcen ⟨25, by decide⟩) (hwid ⟨25, by decide⟩) (on (tag ⟨25, by decide⟩))

theorem okR026 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨26, by decide⟩) (kt ⟨26, by decide⟩) (Qs ⟨26, by decide⟩) (R ⟨26, by decide⟩) (T ⟨26, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨26, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨26, by decide⟩)) (facts ⟨26, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq2_0
    (phL (tag ⟨26, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨26, by decide⟩)) (hcen ⟨26, by decide⟩) (hwid ⟨26, by decide⟩) (on (tag ⟨26, by decide⟩))

theorem okR027 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨27, by decide⟩) (kt ⟨27, by decide⟩) (Qs ⟨27, by decide⟩) (R ⟨27, by decide⟩) (T ⟨27, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨27, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨27, by decide⟩)) (facts ⟨27, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq2_0
    (phL (tag ⟨27, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨27, by decide⟩)) (hcen ⟨27, by decide⟩) (hwid ⟨27, by decide⟩) (on (tag ⟨27, by decide⟩))

theorem okR028 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨28, by decide⟩) (kt ⟨28, by decide⟩) (Qs ⟨28, by decide⟩) (R ⟨28, by decide⟩) (T ⟨28, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨28, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨28, by decide⟩)) (facts ⟨28, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq2_0
    (phL (tag ⟨28, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨28, by decide⟩)) (hcen ⟨28, by decide⟩) (hwid ⟨28, by decide⟩) (on (tag ⟨28, by decide⟩))

theorem okR029 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨29, by decide⟩) (kt ⟨29, by decide⟩) (Qs ⟨29, by decide⟩) (R ⟨29, by decide⟩) (T ⟨29, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨29, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨29, by decide⟩)) (facts ⟨29, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq2_0
    (phL (tag ⟨29, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨29, by decide⟩)) (hcen ⟨29, by decide⟩) (hwid ⟨29, by decide⟩) (on (tag ⟨29, by decide⟩))

theorem okR030 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨30, by decide⟩) (kt ⟨30, by decide⟩) (Qs ⟨30, by decide⟩) (R ⟨30, by decide⟩) (T ⟨30, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨30, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨30, by decide⟩)) (facts ⟨30, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq2_0
    (phL (tag ⟨30, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨30, by decide⟩)) (hcen ⟨30, by decide⟩) (hwid ⟨30, by decide⟩) (on (tag ⟨30, by decide⟩))

theorem okR031 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨31, by decide⟩) (kt ⟨31, by decide⟩) (Qs ⟨31, by decide⟩) (R ⟨31, by decide⟩) (T ⟨31, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨31, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨31, by decide⟩)) (facts ⟨31, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq2_0
    (phL (tag ⟨31, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨31, by decide⟩)) (hcen ⟨31, by decide⟩) (hwid ⟨31, by decide⟩) (on (tag ⟨31, by decide⟩))

theorem okR032 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨32, by decide⟩) (kt ⟨32, by decide⟩) (Qs ⟨32, by decide⟩) (R ⟨32, by decide⟩) (T ⟨32, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨32, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨32, by decide⟩)) (facts ⟨32, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq2_0
    (phL (tag ⟨32, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨32, by decide⟩)) (hcen ⟨32, by decide⟩) (hwid ⟨32, by decide⟩) (on (tag ⟨32, by decide⟩))

theorem okR033 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨33, by decide⟩) (kt ⟨33, by decide⟩) (Qs ⟨33, by decide⟩) (R ⟨33, by decide⟩) (T ⟨33, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨33, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨33, by decide⟩)) (facts ⟨33, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq2_0
    (phL (tag ⟨33, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨33, by decide⟩)) (hcen ⟨33, by decide⟩) (hwid ⟨33, by decide⟩) (on (tag ⟨33, by decide⟩))

theorem okR034 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨34, by decide⟩) (kt ⟨34, by decide⟩) (Qs ⟨34, by decide⟩) (R ⟨34, by decide⟩) (T ⟨34, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨34, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨34, by decide⟩)) (facts ⟨34, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq2_0
    (phL (tag ⟨34, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨34, by decide⟩)) (hcen ⟨34, by decide⟩) (hwid ⟨34, by decide⟩) (on (tag ⟨34, by decide⟩))

theorem okR035 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨35, by decide⟩) (kt ⟨35, by decide⟩) (Qs ⟨35, by decide⟩) (R ⟨35, by decide⟩) (T ⟨35, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨35, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨35, by decide⟩)) (facts ⟨35, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq2_0
    (phL (tag ⟨35, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨35, by decide⟩)) (hcen ⟨35, by decide⟩) (hwid ⟨35, by decide⟩) (on (tag ⟨35, by decide⟩))

theorem okR036 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨36, by decide⟩) (kt ⟨36, by decide⟩) (Qs ⟨36, by decide⟩) (R ⟨36, by decide⟩) (T ⟨36, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨36, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨36, by decide⟩)) (facts ⟨36, by decide⟩) 10 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨36, by decide⟩) 10 (by decide +kernel))
    (phL (tag ⟨36, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨36, by decide⟩)) (hcen ⟨36, by decide⟩) (hwid ⟨36, by decide⟩) (on (tag ⟨36, by decide⟩))

theorem okR037 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨37, by decide⟩) (kt ⟨37, by decide⟩) (Qs ⟨37, by decide⟩) (R ⟨37, by decide⟩) (T ⟨37, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨37, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨37, by decide⟩)) (facts ⟨37, by decide⟩) 10 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨37, by decide⟩) 10 (by decide +kernel))
    (phL (tag ⟨37, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨37, by decide⟩)) (hcen ⟨37, by decide⟩) (hwid ⟨37, by decide⟩) (on (tag ⟨37, by decide⟩))

theorem okR038 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨38, by decide⟩) (kt ⟨38, by decide⟩) (Qs ⟨38, by decide⟩) (R ⟨38, by decide⟩) (T ⟨38, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨38, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨38, by decide⟩)) (facts ⟨38, by decide⟩) 10 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨38, by decide⟩) 10 (by decide +kernel))
    (phL (tag ⟨38, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨38, by decide⟩)) (hcen ⟨38, by decide⟩) (hwid ⟨38, by decide⟩) (on (tag ⟨38, by decide⟩))

theorem okR039 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨39, by decide⟩) (kt ⟨39, by decide⟩) (Qs ⟨39, by decide⟩) (R ⟨39, by decide⟩) (T ⟨39, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨39, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨39, by decide⟩)) (facts ⟨39, by decide⟩) 10 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨39, by decide⟩) 10 (by decide +kernel))
    (phL (tag ⟨39, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨39, by decide⟩)) (hcen ⟨39, by decide⟩) (hwid ⟨39, by decide⟩) (on (tag ⟨39, by decide⟩))

theorem okR040 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨40, by decide⟩) (kt ⟨40, by decide⟩) (Qs ⟨40, by decide⟩) (R ⟨40, by decide⟩) (T ⟨40, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨40, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨40, by decide⟩)) (facts ⟨40, by decide⟩) 11 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨40, by decide⟩) 11 (by decide +kernel))
    (phL (tag ⟨40, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨40, by decide⟩)) (hcen ⟨40, by decide⟩) (hwid ⟨40, by decide⟩) (on (tag ⟨40, by decide⟩))

theorem okR041 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨41, by decide⟩) (kt ⟨41, by decide⟩) (Qs ⟨41, by decide⟩) (R ⟨41, by decide⟩) (T ⟨41, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨41, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨41, by decide⟩)) (facts ⟨41, by decide⟩) 11 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨41, by decide⟩) 11 (by decide +kernel))
    (phL (tag ⟨41, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨41, by decide⟩)) (hcen ⟨41, by decide⟩) (hwid ⟨41, by decide⟩) (on (tag ⟨41, by decide⟩))

theorem okR042 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨42, by decide⟩) (kt ⟨42, by decide⟩) (Qs ⟨42, by decide⟩) (R ⟨42, by decide⟩) (T ⟨42, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨42, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨42, by decide⟩)) (facts ⟨42, by decide⟩) 12 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨42, by decide⟩) 12 (by decide +kernel))
    (phL (tag ⟨42, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨42, by decide⟩)) (hcen ⟨42, by decide⟩) (hwid ⟨42, by decide⟩) (on (tag ⟨42, by decide⟩))

theorem okR043 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨43, by decide⟩) (kt ⟨43, by decide⟩) (Qs ⟨43, by decide⟩) (R ⟨43, by decide⟩) (T ⟨43, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨43, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨43, by decide⟩)) (facts ⟨43, by decide⟩) 12 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨43, by decide⟩) 12 (by decide +kernel))
    (phL (tag ⟨43, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨43, by decide⟩)) (hcen ⟨43, by decide⟩) (hwid ⟨43, by decide⟩) (on (tag ⟨43, by decide⟩))

theorem okR044 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨44, by decide⟩) (kt ⟨44, by decide⟩) (Qs ⟨44, by decide⟩) (R ⟨44, by decide⟩) (T ⟨44, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨44, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨44, by decide⟩)) (facts ⟨44, by decide⟩) 12 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨44, by decide⟩) 12 (by decide +kernel))
    (phL (tag ⟨44, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨44, by decide⟩)) (hcen ⟨44, by decide⟩) (hwid ⟨44, by decide⟩) (on (tag ⟨44, by decide⟩))

theorem okR045 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨45, by decide⟩) (kt ⟨45, by decide⟩) (Qs ⟨45, by decide⟩) (R ⟨45, by decide⟩) (T ⟨45, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨45, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨45, by decide⟩)) (facts ⟨45, by decide⟩) 12 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨45, by decide⟩) 12 (by decide +kernel))
    (phL (tag ⟨45, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨45, by decide⟩)) (hcen ⟨45, by decide⟩) (hwid ⟨45, by decide⟩) (on (tag ⟨45, by decide⟩))

theorem okR046 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨46, by decide⟩) (kt ⟨46, by decide⟩) (Qs ⟨46, by decide⟩) (R ⟨46, by decide⟩) (T ⟨46, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨46, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨46, by decide⟩)) (facts ⟨46, by decide⟩) 12 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨46, by decide⟩) 12 (by decide +kernel))
    (phL (tag ⟨46, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨46, by decide⟩)) (hcen ⟨46, by decide⟩) (hwid ⟨46, by decide⟩) (on (tag ⟨46, by decide⟩))

theorem okR047 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨47, by decide⟩) (kt ⟨47, by decide⟩) (Qs ⟨47, by decide⟩) (R ⟨47, by decide⟩) (T ⟨47, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨47, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨47, by decide⟩)) (facts ⟨47, by decide⟩) 12 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨47, by decide⟩) 12 (by decide +kernel))
    (phL (tag ⟨47, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨47, by decide⟩)) (hcen ⟨47, by decide⟩) (hwid ⟨47, by decide⟩) (on (tag ⟨47, by decide⟩))

theorem okR048 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨48, by decide⟩) (kt ⟨48, by decide⟩) (Qs ⟨48, by decide⟩) (R ⟨48, by decide⟩) (T ⟨48, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨48, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨48, by decide⟩)) (facts ⟨48, by decide⟩) 2 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨48, by decide⟩) 2 (by decide +kernel))
    (phL (tag ⟨48, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨48, by decide⟩)) (hcen ⟨48, by decide⟩) (hwid ⟨48, by decide⟩) (on (tag ⟨48, by decide⟩))

theorem okR049 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨49, by decide⟩) (kt ⟨49, by decide⟩) (Qs ⟨49, by decide⟩) (R ⟨49, by decide⟩) (T ⟨49, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨49, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨49, by decide⟩)) (facts ⟨49, by decide⟩) 3 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨49, by decide⟩) 3 (by decide +kernel))
    (phL (tag ⟨49, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨49, by decide⟩)) (hcen ⟨49, by decide⟩) (hwid ⟨49, by decide⟩) (on (tag ⟨49, by decide⟩))

theorem okR050 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨50, by decide⟩) (kt ⟨50, by decide⟩) (Qs ⟨50, by decide⟩) (R ⟨50, by decide⟩) (T ⟨50, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨50, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨50, by decide⟩)) (facts ⟨50, by decide⟩) 3 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨50, by decide⟩) 3 (by decide +kernel))
    (phL (tag ⟨50, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨50, by decide⟩)) (hcen ⟨50, by decide⟩) (hwid ⟨50, by decide⟩) (on (tag ⟨50, by decide⟩))

theorem okR051 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨51, by decide⟩) (kt ⟨51, by decide⟩) (Qs ⟨51, by decide⟩) (R ⟨51, by decide⟩) (T ⟨51, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨51, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨51, by decide⟩)) (facts ⟨51, by decide⟩) 2 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨51, by decide⟩) 2 (by decide +kernel))
    (phL (tag ⟨51, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨51, by decide⟩)) (hcen ⟨51, by decide⟩) (hwid ⟨51, by decide⟩) (on (tag ⟨51, by decide⟩))

theorem okR052 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨52, by decide⟩) (kt ⟨52, by decide⟩) (Qs ⟨52, by decide⟩) (R ⟨52, by decide⟩) (T ⟨52, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨52, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨52, by decide⟩)) (facts ⟨52, by decide⟩) 2 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨52, by decide⟩) 2 (by decide +kernel))
    (phL (tag ⟨52, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨52, by decide⟩)) (hcen ⟨52, by decide⟩) (hwid ⟨52, by decide⟩) (on (tag ⟨52, by decide⟩))

theorem okR053 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨53, by decide⟩) (kt ⟨53, by decide⟩) (Qs ⟨53, by decide⟩) (R ⟨53, by decide⟩) (T ⟨53, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨53, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨53, by decide⟩)) (facts ⟨53, by decide⟩) 3 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨53, by decide⟩) 3 (by decide +kernel))
    (phL (tag ⟨53, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨53, by decide⟩)) (hcen ⟨53, by decide⟩) (hwid ⟨53, by decide⟩) (on (tag ⟨53, by decide⟩))

theorem okR054 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨54, by decide⟩) (kt ⟨54, by decide⟩) (Qs ⟨54, by decide⟩) (R ⟨54, by decide⟩) (T ⟨54, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨54, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨54, by decide⟩)) (facts ⟨54, by decide⟩) 2 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨54, by decide⟩) 2 (by decide +kernel))
    (phL (tag ⟨54, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨54, by decide⟩)) (hcen ⟨54, by decide⟩) (hwid ⟨54, by decide⟩) (on (tag ⟨54, by decide⟩))

theorem okR055 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨55, by decide⟩) (kt ⟨55, by decide⟩) (Qs ⟨55, by decide⟩) (R ⟨55, by decide⟩) (T ⟨55, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨55, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨55, by decide⟩)) (facts ⟨55, by decide⟩) 3 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨55, by decide⟩) 3 (by decide +kernel))
    (phL (tag ⟨55, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨55, by decide⟩)) (hcen ⟨55, by decide⟩) (hwid ⟨55, by decide⟩) (on (tag ⟨55, by decide⟩))

theorem okR056 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨56, by decide⟩) (kt ⟨56, by decide⟩) (Qs ⟨56, by decide⟩) (R ⟨56, by decide⟩) (T ⟨56, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨56, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨56, by decide⟩)) (facts ⟨56, by decide⟩) 3 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨56, by decide⟩) 3 (by decide +kernel))
    (phL (tag ⟨56, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨56, by decide⟩)) (hcen ⟨56, by decide⟩) (hwid ⟨56, by decide⟩) (on (tag ⟨56, by decide⟩))

theorem okR057 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨57, by decide⟩) (kt ⟨57, by decide⟩) (Qs ⟨57, by decide⟩) (R ⟨57, by decide⟩) (T ⟨57, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨57, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨57, by decide⟩)) (facts ⟨57, by decide⟩) 2 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨57, by decide⟩) 2 (by decide +kernel))
    (phL (tag ⟨57, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨57, by decide⟩)) (hcen ⟨57, by decide⟩) (hwid ⟨57, by decide⟩) (on (tag ⟨57, by decide⟩))

theorem okR058 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨58, by decide⟩) (kt ⟨58, by decide⟩) (Qs ⟨58, by decide⟩) (R ⟨58, by decide⟩) (T ⟨58, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨58, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨58, by decide⟩)) (facts ⟨58, by decide⟩) 2 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨58, by decide⟩) 2 (by decide +kernel))
    (phL (tag ⟨58, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨58, by decide⟩)) (hcen ⟨58, by decide⟩) (hwid ⟨58, by decide⟩) (on (tag ⟨58, by decide⟩))

theorem okR059 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨59, by decide⟩) (kt ⟨59, by decide⟩) (Qs ⟨59, by decide⟩) (R ⟨59, by decide⟩) (T ⟨59, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨59, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨59, by decide⟩)) (facts ⟨59, by decide⟩) 3 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨59, by decide⟩) 3 (by decide +kernel))
    (phL (tag ⟨59, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨59, by decide⟩)) (hcen ⟨59, by decide⟩) (hwid ⟨59, by decide⟩) (on (tag ⟨59, by decide⟩))

theorem okR060 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨60, by decide⟩) (kt ⟨60, by decide⟩) (Qs ⟨60, by decide⟩) (R ⟨60, by decide⟩) (T ⟨60, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨60, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨60, by decide⟩)) (facts ⟨60, by decide⟩) 3 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨60, by decide⟩) 3 (by decide +kernel))
    (phL (tag ⟨60, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨60, by decide⟩)) (hcen ⟨60, by decide⟩) (hwid ⟨60, by decide⟩) (on (tag ⟨60, by decide⟩))

theorem okR061 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨61, by decide⟩) (kt ⟨61, by decide⟩) (Qs ⟨61, by decide⟩) (R ⟨61, by decide⟩) (T ⟨61, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨61, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨61, by decide⟩)) (facts ⟨61, by decide⟩) 2 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨61, by decide⟩) 2 (by decide +kernel))
    (phL (tag ⟨61, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨61, by decide⟩)) (hcen ⟨61, by decide⟩) (hwid ⟨61, by decide⟩) (on (tag ⟨61, by decide⟩))

theorem okR062 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨62, by decide⟩) (kt ⟨62, by decide⟩) (Qs ⟨62, by decide⟩) (R ⟨62, by decide⟩) (T ⟨62, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨62, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨62, by decide⟩)) (facts ⟨62, by decide⟩) 2 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨62, by decide⟩) 2 (by decide +kernel))
    (phL (tag ⟨62, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨62, by decide⟩)) (hcen ⟨62, by decide⟩) (hwid ⟨62, by decide⟩) (on (tag ⟨62, by decide⟩))

theorem okR063 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨63, by decide⟩) (kt ⟨63, by decide⟩) (Qs ⟨63, by decide⟩) (R ⟨63, by decide⟩) (T ⟨63, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨63, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨63, by decide⟩)) (facts ⟨63, by decide⟩) 3 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨63, by decide⟩) 3 (by decide +kernel))
    (phL (tag ⟨63, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨63, by decide⟩)) (hcen ⟨63, by decide⟩) (hwid ⟨63, by decide⟩) (on (tag ⟨63, by decide⟩))

theorem okR064 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨64, by decide⟩) (kt ⟨64, by decide⟩) (Qs ⟨64, by decide⟩) (R ⟨64, by decide⟩) (T ⟨64, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨64, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨64, by decide⟩)) (facts ⟨64, by decide⟩) 3 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨64, by decide⟩) 3 (by decide +kernel))
    (phL (tag ⟨64, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨64, by decide⟩)) (hcen ⟨64, by decide⟩) (hwid ⟨64, by decide⟩) (on (tag ⟨64, by decide⟩))

theorem okR065 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨65, by decide⟩) (kt ⟨65, by decide⟩) (Qs ⟨65, by decide⟩) (R ⟨65, by decide⟩) (T ⟨65, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨65, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨65, by decide⟩)) (facts ⟨65, by decide⟩) 2 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨65, by decide⟩) 2 (by decide +kernel))
    (phL (tag ⟨65, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨65, by decide⟩)) (hcen ⟨65, by decide⟩) (hwid ⟨65, by decide⟩) (on (tag ⟨65, by decide⟩))

theorem okR066 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨66, by decide⟩) (kt ⟨66, by decide⟩) (Qs ⟨66, by decide⟩) (R ⟨66, by decide⟩) (T ⟨66, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨66, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨66, by decide⟩)) (facts ⟨66, by decide⟩) 3 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨66, by decide⟩) 3 (by decide +kernel))
    (phL (tag ⟨66, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨66, by decide⟩)) (hcen ⟨66, by decide⟩) (hwid ⟨66, by decide⟩) (on (tag ⟨66, by decide⟩))

theorem okR067 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨67, by decide⟩) (kt ⟨67, by decide⟩) (Qs ⟨67, by decide⟩) (R ⟨67, by decide⟩) (T ⟨67, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨67, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨67, by decide⟩)) (facts ⟨67, by decide⟩) 2 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨67, by decide⟩) 2 (by decide +kernel))
    (phL (tag ⟨67, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨67, by decide⟩)) (hcen ⟨67, by decide⟩) (hwid ⟨67, by decide⟩) (on (tag ⟨67, by decide⟩))

theorem okR068 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨68, by decide⟩) (kt ⟨68, by decide⟩) (Qs ⟨68, by decide⟩) (R ⟨68, by decide⟩) (T ⟨68, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨68, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨68, by decide⟩)) (facts ⟨68, by decide⟩) 2 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨68, by decide⟩) 2 (by decide +kernel))
    (phL (tag ⟨68, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨68, by decide⟩)) (hcen ⟨68, by decide⟩) (hwid ⟨68, by decide⟩) (on (tag ⟨68, by decide⟩))

theorem okR069 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨69, by decide⟩) (kt ⟨69, by decide⟩) (Qs ⟨69, by decide⟩) (R ⟨69, by decide⟩) (T ⟨69, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨69, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨69, by decide⟩)) (facts ⟨69, by decide⟩) 3 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨69, by decide⟩) 3 (by decide +kernel))
    (phL (tag ⟨69, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨69, by decide⟩)) (hcen ⟨69, by decide⟩) (hwid ⟨69, by decide⟩) (on (tag ⟨69, by decide⟩))

theorem okR070 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨70, by decide⟩) (kt ⟨70, by decide⟩) (Qs ⟨70, by decide⟩) (R ⟨70, by decide⟩) (T ⟨70, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨70, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨70, by decide⟩)) (facts ⟨70, by decide⟩) 3 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨70, by decide⟩) 3 (by decide +kernel))
    (phL (tag ⟨70, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨70, by decide⟩)) (hcen ⟨70, by decide⟩) (hwid ⟨70, by decide⟩) (on (tag ⟨70, by decide⟩))

theorem okR071 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨71, by decide⟩) (kt ⟨71, by decide⟩) (Qs ⟨71, by decide⟩) (R ⟨71, by decide⟩) (T ⟨71, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨71, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨71, by decide⟩)) (facts ⟨71, by decide⟩) 2 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨71, by decide⟩) 2 (by decide +kernel))
    (phL (tag ⟨71, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨71, by decide⟩)) (hcen ⟨71, by decide⟩) (hwid ⟨71, by decide⟩) (on (tag ⟨71, by decide⟩))

theorem okR072 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨72, by decide⟩) (kt ⟨72, by decide⟩) (Qs ⟨72, by decide⟩) (R ⟨72, by decide⟩) (T ⟨72, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨72, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨72, by decide⟩)) (facts ⟨72, by decide⟩) 3 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨72, by decide⟩) 3 (by decide +kernel))
    (phL (tag ⟨72, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨72, by decide⟩)) (hcen ⟨72, by decide⟩) (hwid ⟨72, by decide⟩) (on (tag ⟨72, by decide⟩))

theorem okR073 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨73, by decide⟩) (kt ⟨73, by decide⟩) (Qs ⟨73, by decide⟩) (R ⟨73, by decide⟩) (T ⟨73, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨73, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨73, by decide⟩)) (facts ⟨73, by decide⟩) 2 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨73, by decide⟩) 2 (by decide +kernel))
    (phL (tag ⟨73, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨73, by decide⟩)) (hcen ⟨73, by decide⟩) (hwid ⟨73, by decide⟩) (on (tag ⟨73, by decide⟩))

theorem okR074 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨74, by decide⟩) (kt ⟨74, by decide⟩) (Qs ⟨74, by decide⟩) (R ⟨74, by decide⟩) (T ⟨74, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨74, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨74, by decide⟩)) (facts ⟨74, by decide⟩) 2 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨74, by decide⟩) 2 (by decide +kernel))
    (phL (tag ⟨74, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨74, by decide⟩)) (hcen ⟨74, by decide⟩) (hwid ⟨74, by decide⟩) (on (tag ⟨74, by decide⟩))

theorem okR075 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨75, by decide⟩) (kt ⟨75, by decide⟩) (Qs ⟨75, by decide⟩) (R ⟨75, by decide⟩) (T ⟨75, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨75, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨75, by decide⟩)) (facts ⟨75, by decide⟩) 3 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨75, by decide⟩) 3 (by decide +kernel))
    (phL (tag ⟨75, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨75, by decide⟩)) (hcen ⟨75, by decide⟩) (hwid ⟨75, by decide⟩) (on (tag ⟨75, by decide⟩))

theorem okR076 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨76, by decide⟩) (kt ⟨76, by decide⟩) (Qs ⟨76, by decide⟩) (R ⟨76, by decide⟩) (T ⟨76, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨76, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨76, by decide⟩)) (facts ⟨76, by decide⟩) 3 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨76, by decide⟩) 3 (by decide +kernel))
    (phL (tag ⟨76, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨76, by decide⟩)) (hcen ⟨76, by decide⟩) (hwid ⟨76, by decide⟩) (on (tag ⟨76, by decide⟩))

theorem okR077 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨77, by decide⟩) (kt ⟨77, by decide⟩) (Qs ⟨77, by decide⟩) (R ⟨77, by decide⟩) (T ⟨77, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨77, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨77, by decide⟩)) (facts ⟨77, by decide⟩) 2 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨77, by decide⟩) 2 (by decide +kernel))
    (phL (tag ⟨77, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨77, by decide⟩)) (hcen ⟨77, by decide⟩) (hwid ⟨77, by decide⟩) (on (tag ⟨77, by decide⟩))

theorem okR078 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨78, by decide⟩) (kt ⟨78, by decide⟩) (Qs ⟨78, by decide⟩) (R ⟨78, by decide⟩) (T ⟨78, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨78, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨78, by decide⟩)) (facts ⟨78, by decide⟩) 4 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨78, by decide⟩) 4 (by decide +kernel))
    (phL (tag ⟨78, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨78, by decide⟩)) (hcen ⟨78, by decide⟩) (hwid ⟨78, by decide⟩) (on (tag ⟨78, by decide⟩))

theorem okR079 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨79, by decide⟩) (kt ⟨79, by decide⟩) (Qs ⟨79, by decide⟩) (R ⟨79, by decide⟩) (T ⟨79, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨79, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨79, by decide⟩)) (facts ⟨79, by decide⟩) 4 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨79, by decide⟩) 4 (by decide +kernel))
    (phL (tag ⟨79, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨79, by decide⟩)) (hcen ⟨79, by decide⟩) (hwid ⟨79, by decide⟩) (on (tag ⟨79, by decide⟩))

theorem okR080 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨80, by decide⟩) (kt ⟨80, by decide⟩) (Qs ⟨80, by decide⟩) (R ⟨80, by decide⟩) (T ⟨80, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨80, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨80, by decide⟩)) (facts ⟨80, by decide⟩) 4 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨80, by decide⟩) 4 (by decide +kernel))
    (phL (tag ⟨80, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨80, by decide⟩)) (hcen ⟨80, by decide⟩) (hwid ⟨80, by decide⟩) (on (tag ⟨80, by decide⟩))

theorem okR081 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨81, by decide⟩) (kt ⟨81, by decide⟩) (Qs ⟨81, by decide⟩) (R ⟨81, by decide⟩) (T ⟨81, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨81, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨81, by decide⟩)) (facts ⟨81, by decide⟩) 4 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨81, by decide⟩) 4 (by decide +kernel))
    (phL (tag ⟨81, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨81, by decide⟩)) (hcen ⟨81, by decide⟩) (hwid ⟨81, by decide⟩) (on (tag ⟨81, by decide⟩))

theorem okR082 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨82, by decide⟩) (kt ⟨82, by decide⟩) (Qs ⟨82, by decide⟩) (R ⟨82, by decide⟩) (T ⟨82, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨82, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨82, by decide⟩)) (facts ⟨82, by decide⟩) 4 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨82, by decide⟩) 4 (by decide +kernel))
    (phL (tag ⟨82, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨82, by decide⟩)) (hcen ⟨82, by decide⟩) (hwid ⟨82, by decide⟩) (on (tag ⟨82, by decide⟩))

theorem okR083 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨83, by decide⟩) (kt ⟨83, by decide⟩) (Qs ⟨83, by decide⟩) (R ⟨83, by decide⟩) (T ⟨83, by decide⟩) :=
  NPAMMF2.LFE45.recFE45 NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨83, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨83, by decide⟩)) (facts ⟨83, by decide⟩) 4 _ List.mem_cons_self (NPAMMF2.KeyC0FMMXLV1.killAll (tag ⟨83, by decide⟩) 4 (by decide +kernel))
    (phL (tag ⟨83, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨83, by decide⟩)) (hcen ⟨83, by decide⟩) (hwid ⟨83, by decide⟩) (on (tag ⟨83, by decide⟩))

theorem okR084 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨84, by decide⟩) (kt ⟨84, by decide⟩) (Qs ⟨84, by decide⟩) (R ⟨84, by decide⟩) (T ⟨84, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨84, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨84, by decide⟩)) (facts ⟨84, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq9_0
    (phL (tag ⟨84, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨84, by decide⟩)) (hcen ⟨84, by decide⟩) (hwid ⟨84, by decide⟩) (on (tag ⟨84, by decide⟩))

theorem okR085 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨85, by decide⟩) (kt ⟨85, by decide⟩) (Qs ⟨85, by decide⟩) (R ⟨85, by decide⟩) (T ⟨85, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨85, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨85, by decide⟩)) (facts ⟨85, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq9_0
    (phL (tag ⟨85, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨85, by decide⟩)) (hcen ⟨85, by decide⟩) (hwid ⟨85, by decide⟩) (on (tag ⟨85, by decide⟩))

theorem okR086 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨86, by decide⟩) (kt ⟨86, by decide⟩) (Qs ⟨86, by decide⟩) (R ⟨86, by decide⟩) (T ⟨86, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨86, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨86, by decide⟩)) (facts ⟨86, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq9_0
    (phL (tag ⟨86, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨86, by decide⟩)) (hcen ⟨86, by decide⟩) (hwid ⟨86, by decide⟩) (on (tag ⟨86, by decide⟩))

theorem okR087 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨87, by decide⟩) (kt ⟨87, by decide⟩) (Qs ⟨87, by decide⟩) (R ⟨87, by decide⟩) (T ⟨87, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨87, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨87, by decide⟩)) (facts ⟨87, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq9_0
    (phL (tag ⟨87, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨87, by decide⟩)) (hcen ⟨87, by decide⟩) (hwid ⟨87, by decide⟩) (on (tag ⟨87, by decide⟩))

theorem okR088 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨88, by decide⟩) (kt ⟨88, by decide⟩) (Qs ⟨88, by decide⟩) (R ⟨88, by decide⟩) (T ⟨88, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨88, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨88, by decide⟩)) (facts ⟨88, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq9_0
    (phL (tag ⟨88, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨88, by decide⟩)) (hcen ⟨88, by decide⟩) (hwid ⟨88, by decide⟩) (on (tag ⟨88, by decide⟩))

theorem okR089 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨89, by decide⟩) (kt ⟨89, by decide⟩) (Qs ⟨89, by decide⟩) (R ⟨89, by decide⟩) (T ⟨89, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨89, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨89, by decide⟩)) (facts ⟨89, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq9_0
    (phL (tag ⟨89, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨89, by decide⟩)) (hcen ⟨89, by decide⟩) (hwid ⟨89, by decide⟩) (on (tag ⟨89, by decide⟩))

theorem okR090 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨90, by decide⟩) (kt ⟨90, by decide⟩) (Qs ⟨90, by decide⟩) (R ⟨90, by decide⟩) (T ⟨90, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨90, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨90, by decide⟩)) (facts ⟨90, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq9_0
    (phL (tag ⟨90, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨90, by decide⟩)) (hcen ⟨90, by decide⟩) (hwid ⟨90, by decide⟩) (on (tag ⟨90, by decide⟩))

theorem okR091 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨91, by decide⟩) (kt ⟨91, by decide⟩) (Qs ⟨91, by decide⟩) (R ⟨91, by decide⟩) (T ⟨91, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨91, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨91, by decide⟩)) (facts ⟨91, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq9_0
    (phL (tag ⟨91, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨91, by decide⟩)) (hcen ⟨91, by decide⟩) (hwid ⟨91, by decide⟩) (on (tag ⟨91, by decide⟩))

theorem okR092 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨92, by decide⟩) (kt ⟨92, by decide⟩) (Qs ⟨92, by decide⟩) (R ⟨92, by decide⟩) (T ⟨92, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨92, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨92, by decide⟩)) (facts ⟨92, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq9_0
    (phL (tag ⟨92, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨92, by decide⟩)) (hcen ⟨92, by decide⟩) (hwid ⟨92, by decide⟩) (on (tag ⟨92, by decide⟩))

theorem okR093 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨93, by decide⟩) (kt ⟨93, by decide⟩) (Qs ⟨93, by decide⟩) (R ⟨93, by decide⟩) (T ⟨93, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨93, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨93, by decide⟩)) (facts ⟨93, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq9_0
    (phL (tag ⟨93, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨93, by decide⟩)) (hcen ⟨93, by decide⟩) (hwid ⟨93, by decide⟩) (on (tag ⟨93, by decide⟩))

theorem okR094 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨94, by decide⟩) (kt ⟨94, by decide⟩) (Qs ⟨94, by decide⟩) (R ⟨94, by decide⟩) (T ⟨94, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨94, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨94, by decide⟩)) (facts ⟨94, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq9_0
    (phL (tag ⟨94, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨94, by decide⟩)) (hcen ⟨94, by decide⟩) (hwid ⟨94, by decide⟩) (on (tag ⟨94, by decide⟩))

theorem okR095 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨95, by decide⟩) (kt ⟨95, by decide⟩) (Qs ⟨95, by decide⟩) (R ⟨95, by decide⟩) (T ⟨95, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨95, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨95, by decide⟩)) (facts ⟨95, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq9_0
    (phL (tag ⟨95, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨95, by decide⟩)) (hcen ⟨95, by decide⟩) (hwid ⟨95, by decide⟩) (on (tag ⟨95, by decide⟩))

theorem okR096 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨96, by decide⟩) (kt ⟨96, by decide⟩) (Qs ⟨96, by decide⟩) (R ⟨96, by decide⟩) (T ⟨96, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨96, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨96, by decide⟩)) (facts ⟨96, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq9_0
    (phL (tag ⟨96, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨96, by decide⟩)) (hcen ⟨96, by decide⟩) (hwid ⟨96, by decide⟩) (on (tag ⟨96, by decide⟩))

theorem okR097 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨97, by decide⟩) (kt ⟨97, by decide⟩) (Qs ⟨97, by decide⟩) (R ⟨97, by decide⟩) (T ⟨97, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨97, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨97, by decide⟩)) (facts ⟨97, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq9_0
    (phL (tag ⟨97, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨97, by decide⟩)) (hcen ⟨97, by decide⟩) (hwid ⟨97, by decide⟩) (on (tag ⟨97, by decide⟩))

theorem okR098 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨98, by decide⟩) (kt ⟨98, by decide⟩) (Qs ⟨98, by decide⟩) (R ⟨98, by decide⟩) (T ⟨98, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨98, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨98, by decide⟩)) (facts ⟨98, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq9_0
    (phL (tag ⟨98, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨98, by decide⟩)) (hcen ⟨98, by decide⟩) (hwid ⟨98, by decide⟩) (on (tag ⟨98, by decide⟩))

theorem okR099 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨99, by decide⟩) (kt ⟨99, by decide⟩) (Qs ⟨99, by decide⟩) (R ⟨99, by decide⟩) (T ⟨99, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨99, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨99, by decide⟩)) (facts ⟨99, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq9_0
    (phL (tag ⟨99, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨99, by decide⟩)) (hcen ⟨99, by decide⟩) (hwid ⟨99, by decide⟩) (on (tag ⟨99, by decide⟩))

theorem okR100 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨100, by decide⟩) (kt ⟨100, by decide⟩) (Qs ⟨100, by decide⟩) (R ⟨100, by decide⟩) (T ⟨100, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨100, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨100, by decide⟩)) (facts ⟨100, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq9_0
    (phL (tag ⟨100, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨100, by decide⟩)) (hcen ⟨100, by decide⟩) (hwid ⟨100, by decide⟩) (on (tag ⟨100, by decide⟩))

theorem okR101 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨101, by decide⟩) (kt ⟨101, by decide⟩) (Qs ⟨101, by decide⟩) (R ⟨101, by decide⟩) (T ⟨101, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨101, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨101, by decide⟩)) (facts ⟨101, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq9_0
    (phL (tag ⟨101, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨101, by decide⟩)) (hcen ⟨101, by decide⟩) (hwid ⟨101, by decide⟩) (on (tag ⟨101, by decide⟩))

theorem okR102 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨102, by decide⟩) (kt ⟨102, by decide⟩) (Qs ⟨102, by decide⟩) (R ⟨102, by decide⟩) (T ⟨102, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨102, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨102, by decide⟩)) (facts ⟨102, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq9_0
    (phL (tag ⟨102, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨102, by decide⟩)) (hcen ⟨102, by decide⟩) (hwid ⟨102, by decide⟩) (on (tag ⟨102, by decide⟩))

theorem okR103 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨103, by decide⟩) (kt ⟨103, by decide⟩) (Qs ⟨103, by decide⟩) (R ⟨103, by decide⟩) (T ⟨103, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨103, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨103, by decide⟩)) (facts ⟨103, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq9_0
    (phL (tag ⟨103, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨103, by decide⟩)) (hcen ⟨103, by decide⟩) (hwid ⟨103, by decide⟩) (on (tag ⟨103, by decide⟩))

theorem okR104 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨104, by decide⟩) (kt ⟨104, by decide⟩) (Qs ⟨104, by decide⟩) (R ⟨104, by decide⟩) (T ⟨104, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨104, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨104, by decide⟩)) (facts ⟨104, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq9_0
    (phL (tag ⟨104, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨104, by decide⟩)) (hcen ⟨104, by decide⟩) (hwid ⟨104, by decide⟩) (on (tag ⟨104, by decide⟩))

theorem okR105 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨105, by decide⟩) (kt ⟨105, by decide⟩) (Qs ⟨105, by decide⟩) (R ⟨105, by decide⟩) (T ⟨105, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨105, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨105, by decide⟩)) (facts ⟨105, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq9_0
    (phL (tag ⟨105, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨105, by decide⟩)) (hcen ⟨105, by decide⟩) (hwid ⟨105, by decide⟩) (on (tag ⟨105, by decide⟩))

theorem okR106 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨106, by decide⟩) (kt ⟨106, by decide⟩) (Qs ⟨106, by decide⟩) (R ⟨106, by decide⟩) (T ⟨106, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨106, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨106, by decide⟩)) (facts ⟨106, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq9_0
    (phL (tag ⟨106, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨106, by decide⟩)) (hcen ⟨106, by decide⟩) (hwid ⟨106, by decide⟩) (on (tag ⟨106, by decide⟩))

theorem okR107 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨107, by decide⟩) (kt ⟨107, by decide⟩) (Qs ⟨107, by decide⟩) (R ⟨107, by decide⟩) (T ⟨107, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨107, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨107, by decide⟩)) (facts ⟨107, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq9_0
    (phL (tag ⟨107, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨107, by decide⟩)) (hcen ⟨107, by decide⟩) (hwid ⟨107, by decide⟩) (on (tag ⟨107, by decide⟩))

theorem okR108 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨108, by decide⟩) (kt ⟨108, by decide⟩) (Qs ⟨108, by decide⟩) (R ⟨108, by decide⟩) (T ⟨108, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨108, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨108, by decide⟩)) (facts ⟨108, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq9_0
    (phL (tag ⟨108, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨108, by decide⟩)) (hcen ⟨108, by decide⟩) (hwid ⟨108, by decide⟩) (on (tag ⟨108, by decide⟩))

theorem okR109 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨109, by decide⟩) (kt ⟨109, by decide⟩) (Qs ⟨109, by decide⟩) (R ⟨109, by decide⟩) (T ⟨109, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨109, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨109, by decide⟩)) (facts ⟨109, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq9_0
    (phL (tag ⟨109, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨109, by decide⟩)) (hcen ⟨109, by decide⟩) (hwid ⟨109, by decide⟩) (on (tag ⟨109, by decide⟩))

theorem okR110 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨110, by decide⟩) (kt ⟨110, by decide⟩) (Qs ⟨110, by decide⟩) (R ⟨110, by decide⟩) (T ⟨110, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨110, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨110, by decide⟩)) (facts ⟨110, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq9_0
    (phL (tag ⟨110, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨110, by decide⟩)) (hcen ⟨110, by decide⟩) (hwid ⟨110, by decide⟩) (on (tag ⟨110, by decide⟩))

theorem okR111 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨111, by decide⟩) (kt ⟨111, by decide⟩) (Qs ⟨111, by decide⟩) (R ⟨111, by decide⟩) (T ⟨111, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨111, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨111, by decide⟩)) (facts ⟨111, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq9_0
    (phL (tag ⟨111, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨111, by decide⟩)) (hcen ⟨111, by decide⟩) (hwid ⟨111, by decide⟩) (on (tag ⟨111, by decide⟩))

theorem okR112 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨112, by decide⟩) (kt ⟨112, by decide⟩) (Qs ⟨112, by decide⟩) (R ⟨112, by decide⟩) (T ⟨112, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨112, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨112, by decide⟩)) (facts ⟨112, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq9_0
    (phL (tag ⟨112, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨112, by decide⟩)) (hcen ⟨112, by decide⟩) (hwid ⟨112, by decide⟩) (on (tag ⟨112, by decide⟩))

theorem okR113 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨113, by decide⟩) (kt ⟨113, by decide⟩) (Qs ⟨113, by decide⟩) (R ⟨113, by decide⟩) (T ⟨113, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨113, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨113, by decide⟩)) (facts ⟨113, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq9_0
    (phL (tag ⟨113, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨113, by decide⟩)) (hcen ⟨113, by decide⟩) (hwid ⟨113, by decide⟩) (on (tag ⟨113, by decide⟩))

theorem okR114 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨114, by decide⟩) (kt ⟨114, by decide⟩) (Qs ⟨114, by decide⟩) (R ⟨114, by decide⟩) (T ⟨114, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨114, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨114, by decide⟩)) (facts ⟨114, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq9_0
    (phL (tag ⟨114, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨114, by decide⟩)) (hcen ⟨114, by decide⟩) (hwid ⟨114, by decide⟩) (on (tag ⟨114, by decide⟩))

theorem okR115 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨115, by decide⟩) (kt ⟨115, by decide⟩) (Qs ⟨115, by decide⟩) (R ⟨115, by decide⟩) (T ⟨115, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨115, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨115, by decide⟩)) (facts ⟨115, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq9_0
    (phL (tag ⟨115, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨115, by decide⟩)) (hcen ⟨115, by decide⟩) (hwid ⟨115, by decide⟩) (on (tag ⟨115, by decide⟩))

theorem okR116 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨116, by decide⟩) (kt ⟨116, by decide⟩) (Qs ⟨116, by decide⟩) (R ⟨116, by decide⟩) (T ⟨116, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨116, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨116, by decide⟩)) (facts ⟨116, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq9_0
    (phL (tag ⟨116, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨116, by decide⟩)) (hcen ⟨116, by decide⟩) (hwid ⟨116, by decide⟩) (on (tag ⟨116, by decide⟩))

theorem okR117 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨117, by decide⟩) (kt ⟨117, by decide⟩) (Qs ⟨117, by decide⟩) (R ⟨117, by decide⟩) (T ⟨117, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨117, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨117, by decide⟩)) (facts ⟨117, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq9_0
    (phL (tag ⟨117, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨117, by decide⟩)) (hcen ⟨117, by decide⟩) (hwid ⟨117, by decide⟩) (on (tag ⟨117, by decide⟩))

theorem okR118 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨118, by decide⟩) (kt ⟨118, by decide⟩) (Qs ⟨118, by decide⟩) (R ⟨118, by decide⟩) (T ⟨118, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨118, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨118, by decide⟩)) (facts ⟨118, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq9_0
    (phL (tag ⟨118, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨118, by decide⟩)) (hcen ⟨118, by decide⟩) (hwid ⟨118, by decide⟩) (on (tag ⟨118, by decide⟩))

theorem okR119 : NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag ⟨119, by decide⟩) (kt ⟨119, by decide⟩) (Qs ⟨119, by decide⟩) (R ⟨119, by decide⟩) (T ⟨119, by decide⟩) :=
  NPAMMF2.LFE45.recFE45hs NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) (fun _ => rfl) cenK widK (tag ⟨119, by decide⟩)
    (NPAMMF2.KeyC0FMMXLV1.keyFAll (tag ⟨119, by decide⟩)) (facts ⟨119, by decide⟩) (0, 0, 0, 0, 0, 0) (by decide) _ List.mem_cons_self hsEq9_0
    (phL (tag ⟨119, by decide⟩)) (List.mem_cons_of_mem _ List.mem_cons_self) (phEq (tag ⟨119, by decide⟩)) (hcen ⟨119, by decide⟩) (hwid ⟨119, by decide⟩) (on (tag ⟨119, by decide⟩))

theorem okAll : ∀ i : Fin 120, NPRLC3.EK45.RecOKFE45 certAny NPAMMF2.KC0FMMX.kfMM NPAMMF2.KC0FMMX.HSMM NPAMMF2.PC0FMMX45.exnMM (NPAMMF2.PC0FMMX45.ePhMM D4.toKDataA aU) 3 cenK widK
    (tag i) (kt i) (Qs i) (R i) (T i) := fun i => match i with
  | ⟨0, _⟩ => okR000
  | ⟨1, _⟩ => okR001
  | ⟨2, _⟩ => okR002
  | ⟨3, _⟩ => okR003
  | ⟨4, _⟩ => okR004
  | ⟨5, _⟩ => okR005
  | ⟨6, _⟩ => okR006
  | ⟨7, _⟩ => okR007
  | ⟨8, _⟩ => okR008
  | ⟨9, _⟩ => okR009
  | ⟨10, _⟩ => okR010
  | ⟨11, _⟩ => okR011
  | ⟨12, _⟩ => okR012
  | ⟨13, _⟩ => okR013
  | ⟨14, _⟩ => okR014
  | ⟨15, _⟩ => okR015
  | ⟨16, _⟩ => okR016
  | ⟨17, _⟩ => okR017
  | ⟨18, _⟩ => okR018
  | ⟨19, _⟩ => okR019
  | ⟨20, _⟩ => okR020
  | ⟨21, _⟩ => okR021
  | ⟨22, _⟩ => okR022
  | ⟨23, _⟩ => okR023
  | ⟨24, _⟩ => okR024
  | ⟨25, _⟩ => okR025
  | ⟨26, _⟩ => okR026
  | ⟨27, _⟩ => okR027
  | ⟨28, _⟩ => okR028
  | ⟨29, _⟩ => okR029
  | ⟨30, _⟩ => okR030
  | ⟨31, _⟩ => okR031
  | ⟨32, _⟩ => okR032
  | ⟨33, _⟩ => okR033
  | ⟨34, _⟩ => okR034
  | ⟨35, _⟩ => okR035
  | ⟨36, _⟩ => okR036
  | ⟨37, _⟩ => okR037
  | ⟨38, _⟩ => okR038
  | ⟨39, _⟩ => okR039
  | ⟨40, _⟩ => okR040
  | ⟨41, _⟩ => okR041
  | ⟨42, _⟩ => okR042
  | ⟨43, _⟩ => okR043
  | ⟨44, _⟩ => okR044
  | ⟨45, _⟩ => okR045
  | ⟨46, _⟩ => okR046
  | ⟨47, _⟩ => okR047
  | ⟨48, _⟩ => okR048
  | ⟨49, _⟩ => okR049
  | ⟨50, _⟩ => okR050
  | ⟨51, _⟩ => okR051
  | ⟨52, _⟩ => okR052
  | ⟨53, _⟩ => okR053
  | ⟨54, _⟩ => okR054
  | ⟨55, _⟩ => okR055
  | ⟨56, _⟩ => okR056
  | ⟨57, _⟩ => okR057
  | ⟨58, _⟩ => okR058
  | ⟨59, _⟩ => okR059
  | ⟨60, _⟩ => okR060
  | ⟨61, _⟩ => okR061
  | ⟨62, _⟩ => okR062
  | ⟨63, _⟩ => okR063
  | ⟨64, _⟩ => okR064
  | ⟨65, _⟩ => okR065
  | ⟨66, _⟩ => okR066
  | ⟨67, _⟩ => okR067
  | ⟨68, _⟩ => okR068
  | ⟨69, _⟩ => okR069
  | ⟨70, _⟩ => okR070
  | ⟨71, _⟩ => okR071
  | ⟨72, _⟩ => okR072
  | ⟨73, _⟩ => okR073
  | ⟨74, _⟩ => okR074
  | ⟨75, _⟩ => okR075
  | ⟨76, _⟩ => okR076
  | ⟨77, _⟩ => okR077
  | ⟨78, _⟩ => okR078
  | ⟨79, _⟩ => okR079
  | ⟨80, _⟩ => okR080
  | ⟨81, _⟩ => okR081
  | ⟨82, _⟩ => okR082
  | ⟨83, _⟩ => okR083
  | ⟨84, _⟩ => okR084
  | ⟨85, _⟩ => okR085
  | ⟨86, _⟩ => okR086
  | ⟨87, _⟩ => okR087
  | ⟨88, _⟩ => okR088
  | ⟨89, _⟩ => okR089
  | ⟨90, _⟩ => okR090
  | ⟨91, _⟩ => okR091
  | ⟨92, _⟩ => okR092
  | ⟨93, _⟩ => okR093
  | ⟨94, _⟩ => okR094
  | ⟨95, _⟩ => okR095
  | ⟨96, _⟩ => okR096
  | ⟨97, _⟩ => okR097
  | ⟨98, _⟩ => okR098
  | ⟨99, _⟩ => okR099
  | ⟨100, _⟩ => okR100
  | ⟨101, _⟩ => okR101
  | ⟨102, _⟩ => okR102
  | ⟨103, _⟩ => okR103
  | ⟨104, _⟩ => okR104
  | ⟨105, _⟩ => okR105
  | ⟨106, _⟩ => okR106
  | ⟨107, _⟩ => okR107
  | ⟨108, _⟩ => okR108
  | ⟨109, _⟩ => okR109
  | ⟨110, _⟩ => okR110
  | ⟨111, _⟩ => okR111
  | ⟨112, _⟩ => okR112
  | ⟨113, _⟩ => okR113
  | ⟨114, _⟩ => okR114
  | ⟨115, _⟩ => okR115
  | ⟨116, _⟩ => okR116
  | ⟨117, _⟩ => okR117
  | ⟨118, _⟩ => okR118
  | ⟨119, _⟩ => okR119
  | ⟨n + 120, h⟩ => absurd h (by omega)

noncomputable def LNL : List Int := [1, 10604499373, 10604499373, 23298085122481, 3937376385699289, 3937376385699289, 3937376385699289, 51185893014090757, 51185893014090757, 247064529073450392704413, 247064529073450392704413, 41753905413413116367045797, 41753905413413116367045797, 91733330193268616658399616009, 972786042517719014174576083150881262357, 972786042517719014174576083150881262357, 61040881526285814362156628321386486455989674569, 294632676319010105335586872991323185304149065116720321, 1422135653750684847524758738836375672734734444846971695885689, 3124432031290254610011894949223517352998211575328796815860858733, 3124432031290254610011894949223517352998211575328796815860858733, 15081036648520082563896904647966616571107944615701214429968535680172997, 15081036648520082563896904647966616571107944615701214429968535680172997]
noncomputable def LDL : List Int := [262144, 18014398509481984, 4722366482869645213696, 4722366482869645213696, 73786976294838206464, 19342813113834066795298816, 5070602400912917605986812821504, 1237940039285380274899124224, 324518553658426726783156020576256, 85070591730234615865843651857942052864, 22300745198530623141535718272648361505980416, 348449143727040986586495598010130648530944, 91343852333181432387730302044767688728495783936, 91343852333181432387730302044767688728495783936, 1645504557321206042154969182557350504982735865633579863348609024, 431359146674410236714672241392314090778194310760649159697657763987456, 7237005577332262213973186563042994240829374041602535252466099000494570602496, 497323236409786642155382248146820840100456150797347717440463976893159497012533375533056, 34175792574734561318320347298712833833643272357706444319152665725155515612490248800367393390985216, 8958978968711216842229769122273777112486581988938598139599956403855167484720643781523509973086428463104, 2348542582773833227889480596789337027375682548908319870707290971532209025114608443463698998384768703031934976, 615656346818663737691860001564743965704370926101022604186692084441339402679643915803347910232576806887603562348544, 161390617380431786853494948250188242145606612051826469551916209783790476376052574664352834580008614464743948248296718336]
noncomputable def LN : Nat → Int := fun g => LNL.getD g 0
noncomputable def LD : Nat → Int := fun g => LDL.getD g 0

noncomputable def Rj (i : Nat) : NPTL1.PT2.RectZ := NPRL1.LGT.rectOf (on (tagL.getD i 0)) (KT4X.rcC (RcL.getD i r000))

noncomputable def check (i j : Nat) : Bool :=
  NPRLC3.EK4.pairFE4 (Rj i) (Rj j) (decide (tagL.getD i 0 = tagL.getD j 0))
    (NPAMMF2.TC0FMMX.commMM (tagL.getD i 0) (tagL.getD j 0)) (NPAMMF2.KC0FMMX.kfMM (tagL.getD j 0)).sg (NPAMMF2.KC0FMMX.kfMM (tagL.getD j 0)).kd.n
    (NPAMMF2.TC0FMMX.tieMM LN LD (tagL.getD i 0) (tagL.getD j 0)) none (NPAMMF2.TC0FMMX.tieAMM 490082402979553737962908383936318 6977323173607329434333101376253169414 1414256876561885612246162944375738827572314180 58351907260487956169336312890502895961845970 168389204758060742020075919986278675106651604196880513153 (tagL.getD i 0) (tagL.getD j 0)) none none

theorem pairsOK : pairsB 120 check = true := by decide +kernel

/-- **the MM C0F order-4 F cone piece** (light records, ten MM keys, router tube with slopes in s_r, rho, T) -/
noncomputable def piece : RGK1.D3G.PieceC (CHTail.LC.LeadCoreS 1) :=
  NPAMMF2.PC0FMMX45.pieceC0FMM45 certAny ((3 : ℚ) / 4) ((13 : ℚ) / 16) ((24 : ℚ) / 25) (1 : ℚ) ((1 : ℚ) / 8) ((1 : ℚ) / 4) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
    cenK widK (by decide +kernel) D4 (by decide +kernel) ell hok rfl rfl rfl aU (by decide) (by decide) (by decide) (by decide)
    LN LD (by decide) (by decide +kernel)
    490082402979553737962908383936318 6977323173607329434333101376253169414 1414256876561885612246162944375738827572314180 58351907260487956169336312890502895961845970 168389204758060742020075919986278675106651604196880513153 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    120 tag kt Qs R T okAll (fun i j h => pairs_of_pairsB 120 check pairsOK i j h) (by norm_num)

end

end NPAMMF2C.M9_MM_Fp_p4_q9600_c0_rc1a0

#print axioms NPAMMF2C.M9_MM_Fp_p4_q9600_c0_rc1a0.piece
