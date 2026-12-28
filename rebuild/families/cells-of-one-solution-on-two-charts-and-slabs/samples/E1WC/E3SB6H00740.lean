import E1WC.E3SB6B00740
import E1WC.HeldKitV1
import E1WC.TsV1
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
/-! # E1WC.E3SB6H00740 (e3LegT2r with e1wallPk1 e1w_held_emit_v3.py): cells 002612 .. 002615 are held -/
namespace E1WC.E3SB6C002612.J

open MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.KG MixHoTM.Chk MixHoTM.Kill MixTM5 MixTMS MixTMKitsW192 PK2
open PK2 PK2.RG E1WC.V9NV1

noncomputable def T : PTube1 where
  K := K8
  hK := K8_lok
  wd := E1WC.E3SB6C002612.wd
  tsP := E1WC.E3SB6C002612.ts6
  tsL := E1WC.E3SB6C002612.tsY
  pcs := E1WC.E3SB6C002612.pcs
  parSt := E1WC.E3SB6C002612.parSt
  lamSt := E1WC.E3SB6C002612.lamSt
  cenSt := E1WC.E3SB6C002612.cenSt
  radN := E1WC.E3SB6C002612.radN
  N := E1WC.V9NV1.NX
  body := E1WC.V9NV1.body
  outB := E1WC.V9NV1.outB
  al := 0

/-- box centre and half-widths (scale 2^S) -/
def c : ℤ × ℤ × ℤ := ((18144096901094440960), (186899384535875584), (360287970189639680))
def h : ℤ × ℤ × ℤ := ((8646559440830464), (6755399441055744), (216172782113783808))

theorem ok : T.OK where
  shape := by decide +kernel
  hpar := by decide +kernel
  hk := E1WC.E3SB6C002612.hk
  hwf := E1WC.V9NV1.hwf
  tube := fun q => by
    obtain ⟨y, h1, h2, h3, h4⟩ := E1WC.E3SB6C002612.tube q
    exact ⟨y, h1, h2, h3, h4⟩

theorem okc : OKC T c h where
  ok := ok
  hpcs := by decide +kernel
  hpos := by decide +kernel
  hB := by decide +kernel
  hcen1 := by decide +kernel
  hsgd := hsgd_of_cenL1 T E1WC.TsV1.mf6_K8 (by decide +kernel)

theorem loc : LocP T E1WC.E3SB6C002612.rinN := fun q y hb hz => E1WC.E3SB6C002612.loc q y hb hz

/-- centre and radius of the unknown that fixes the root -/
def v : ℤ × ℤ × ℕ × ℕ := ((455235523977117632), (267285750060460096), 64, 263951252353584972)

theorem vt : E1WC.HeldKit.varT T.K T.hK T.wd T.tsP T.tsL T.pcs T.parSt T.lamSt T.cenSt T.radN T.N 9 v = true := by decide +kernel

/-- **the cell is held**, for either sign g of sg, at every distance from T(0;2,3) -/
theorem held (g : ℝ) (hg : g = 1 ∨ g = -1) : E1WC.V9.Held (-1) g (((g : ℝ) : ℂ) * (starRingEnd ℂ) (dyC v.1 v.2.1 v.2.2.1)) T :=
  E1WC.HeldKit.held9_of (Or.inr rfl) hg (E1WC.V9.cellOK_n okc rfl rfl rfl) ⟨c, h, okc⟩ E1WC.E3SB6C002612.hpcs E1WC.E3SB6C002612.hk v vt (E1WC.V9.kill_on_Tc_n rfl E1WC.E3SB6C002612.hold)

end E1WC.E3SB6C002612.J

#print axioms E1WC.E3SB6C002612.J.held

namespace E1WC.E3SB6C002613.J

open MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.KG MixHoTM.Chk MixHoTM.Kill MixTM5 MixTMS MixTMKitsW192 PK2
open PK2 PK2.RG E1WC.V9NV1

noncomputable def T : PTube1 where
  K := K8
  hK := K8_lok
  wd := E1WC.E3SB6C002613.wd
  tsP := E1WC.E3SB6C002613.ts6
  tsL := E1WC.E3SB6C002613.tsY
  pcs := E1WC.E3SB6C002613.pcs
  parSt := E1WC.E3SB6C002613.parSt
  lamSt := E1WC.E3SB6C002613.lamSt
  cenSt := E1WC.E3SB6C002613.cenSt
  radN := E1WC.E3SB6C002613.radN
  N := E1WC.V9NV1.NX
  body := E1WC.V9NV1.body
  outB := E1WC.V9NV1.outB
  al := 0

/-- box centre and half-widths (scale 2^S) -/
def c : ℤ × ℤ × ℤ := ((18126803782212780032), (193654783976931328), (360287970189639680))
def h : ℤ × ℤ × ℤ := ((8646559440830464), (13510798882111488), (216172782113783808))

theorem ok : T.OK where
  shape := by decide +kernel
  hpar := by decide +kernel
  hk := E1WC.E3SB6C002613.hk
  hwf := E1WC.V9NV1.hwf
  tube := fun q => by
    obtain ⟨y, h1, h2, h3, h4⟩ := E1WC.E3SB6C002613.tube q
    exact ⟨y, h1, h2, h3, h4⟩

theorem okc : OKC T c h where
  ok := ok
  hpcs := by decide +kernel
  hpos := by decide +kernel
  hB := by decide +kernel
  hcen1 := by decide +kernel
  hsgd := hsgd_of_cenL1 T E1WC.TsV1.mf6_K8 (by decide +kernel)

theorem loc : LocP T E1WC.E3SB6C002613.rinN := fun q y hb hz => E1WC.E3SB6C002613.loc q y hb hz

/-- centre and radius of the unknown that fixes the root -/
def v : ℤ × ℤ × ℕ × ℕ := ((489247742969106624), (287207773857476128), 64, 283659857648439642)

theorem vt : E1WC.HeldKit.varT T.K T.hK T.wd T.tsP T.tsL T.pcs T.parSt T.lamSt T.cenSt T.radN T.N 9 v = true := by decide +kernel

/-- **the cell is held**, for either sign g of sg, at every distance from T(0;2,3) -/
theorem held (g : ℝ) (hg : g = 1 ∨ g = -1) : E1WC.V9.Held (-1) g (((g : ℝ) : ℂ) * (starRingEnd ℂ) (dyC v.1 v.2.1 v.2.2.1)) T :=
  E1WC.HeldKit.held9_of (Or.inr rfl) hg (E1WC.V9.cellOK_n okc rfl rfl rfl) ⟨c, h, okc⟩ E1WC.E3SB6C002613.hpcs E1WC.E3SB6C002613.hk v vt (E1WC.V9.kill_on_Tc_n rfl E1WC.E3SB6C002613.hold)

end E1WC.E3SB6C002613.J

#print axioms E1WC.E3SB6C002613.J.held

namespace E1WC.E3SB6C002614.J

open MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.KG MixHoTM.Chk MixHoTM.Kill MixTM5 MixTMS MixTMKitsW192 PK2
open PK2 PK2.RG E1WC.V9NV1

noncomputable def T : PTube1 where
  K := K8
  hK := K8_lok
  wd := E1WC.E3SB6C002614.wd
  tsP := E1WC.E3SB6C002614.ts6
  tsL := E1WC.E3SB6C002614.tsY
  pcs := E1WC.E3SB6C002614.pcs
  parSt := E1WC.E3SB6C002614.parSt
  lamSt := E1WC.E3SB6C002614.lamSt
  cenSt := E1WC.E3SB6C002614.cenSt
  radN := E1WC.E3SB6C002614.radN
  N := E1WC.V9NV1.NX
  body := E1WC.V9NV1.body
  outB := E1WC.V9NV1.outB
  al := 0

/-- box centre and half-widths (scale 2^S) -/
def c : ℤ × ℤ × ℤ := ((18109510663331119104), (193654783976931328), (360287970189639680))
def h : ℤ × ℤ × ℤ := ((8646559440830464), (13510798882111488), (216172782113783808))

theorem ok : T.OK where
  shape := by decide +kernel
  hpar := by decide +kernel
  hk := E1WC.E3SB6C002614.hk
  hwf := E1WC.V9NV1.hwf
  tube := fun q => by
    obtain ⟨y, h1, h2, h3, h4⟩ := E1WC.E3SB6C002614.tube q
    exact ⟨y, h1, h2, h3, h4⟩

theorem okc : OKC T c h where
  ok := ok
  hpcs := by decide +kernel
  hpos := by decide +kernel
  hB := by decide +kernel
  hcen1 := by decide +kernel
  hsgd := hsgd_of_cenL1 T E1WC.TsV1.mf6_K8 (by decide +kernel)

theorem loc : LocP T E1WC.E3SB6C002614.rinN := fun q y hb hz => E1WC.E3SB6C002614.loc q y hb hz

/-- centre and radius of the unknown that fixes the root -/
def v : ℤ × ℤ × ℕ × ℕ := ((547485446110243584), (320700173597767744), 64, 317249474013815663)

theorem vt : E1WC.HeldKit.varT T.K T.hK T.wd T.tsP T.tsL T.pcs T.parSt T.lamSt T.cenSt T.radN T.N 9 v = true := by decide +kernel

/-- **the cell is held**, for either sign g of sg, at every distance from T(0;2,3) -/
theorem held (g : ℝ) (hg : g = 1 ∨ g = -1) : E1WC.V9.Held (-1) g (((g : ℝ) : ℂ) * (starRingEnd ℂ) (dyC v.1 v.2.1 v.2.2.1)) T :=
  E1WC.HeldKit.held9_of (Or.inr rfl) hg (E1WC.V9.cellOK_n okc rfl rfl rfl) ⟨c, h, okc⟩ E1WC.E3SB6C002614.hpcs E1WC.E3SB6C002614.hk v vt (E1WC.V9.kill_on_Tc_n rfl E1WC.E3SB6C002614.hold)

end E1WC.E3SB6C002614.J

#print axioms E1WC.E3SB6C002614.J.held

namespace E1WC.E3SB6C002615.J

open MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.KG MixHoTM.Chk MixHoTM.Kill MixTM5 MixTMS MixTMKitsW192 PK2
open PK2 PK2.RG E1WC.V9NV1

noncomputable def T : PTube1 where
  K := K8
  hK := K8_lok
  wd := E1WC.E3SB6C002615.wd
  tsP := E1WC.E3SB6C002615.ts6
  tsL := E1WC.E3SB6C002615.tsY
  pcs := E1WC.E3SB6C002615.pcs
  parSt := E1WC.E3SB6C002615.parSt
  lamSt := E1WC.E3SB6C002615.lamSt
  cenSt := E1WC.E3SB6C002615.cenSt
  radN := E1WC.E3SB6C002615.radN
  N := E1WC.V9NV1.NX
  body := E1WC.V9NV1.body
  outB := E1WC.V9NV1.outB
  al := 0

/-- box centre and half-widths (scale 2^S) -/
def c : ℤ × ℤ × ℤ := ((18083570985008627712), (193654783976931328), (360287970189639680))
def h : ℤ × ℤ × ℤ := ((17293118881660928), (13510798882111488), (216172782113783808))

theorem ok : T.OK where
  shape := by decide +kernel
  hpar := by decide +kernel
  hk := E1WC.E3SB6C002615.hk
  hwf := E1WC.V9NV1.hwf
  tube := fun q => by
    obtain ⟨y, h1, h2, h3, h4⟩ := E1WC.E3SB6C002615.tube q
    exact ⟨y, h1, h2, h3, h4⟩

theorem okc : OKC T c h where
  ok := ok
  hpcs := by decide +kernel
  hpos := by decide +kernel
  hB := by decide +kernel
  hcen1 := by decide +kernel
  hsgd := hsgd_of_cenL1 T E1WC.TsV1.mf6_K8 (by decide +kernel)

theorem loc : LocP T E1WC.E3SB6C002615.rinN := fun q y hb hz => E1WC.E3SB6C002615.loc q y hb hz

/-- centre and radius of the unknown that fixes the root -/
def v : ℤ × ℤ × ℕ × ℕ := ((630532887028921728), (368125847297485632), 64, 365064501517717646)

theorem vt : E1WC.HeldKit.varT T.K T.hK T.wd T.tsP T.tsL T.pcs T.parSt T.lamSt T.cenSt T.radN T.N 9 v = true := by decide +kernel

/-- **the cell is held**, for either sign g of sg, at every distance from T(0;2,3) -/
theorem held (g : ℝ) (hg : g = 1 ∨ g = -1) : E1WC.V9.Held (-1) g (((g : ℝ) : ℂ) * (starRingEnd ℂ) (dyC v.1 v.2.1 v.2.2.1)) T :=
  E1WC.HeldKit.held9_of (Or.inr rfl) hg (E1WC.V9.cellOK_n okc rfl rfl rfl) ⟨c, h, okc⟩ E1WC.E3SB6C002615.hpcs E1WC.E3SB6C002615.hk v vt (E1WC.V9.kill_on_Tc_n rfl E1WC.E3SB6C002615.hold)

end E1WC.E3SB6C002615.J

#print axioms E1WC.E3SB6C002615.J.held
