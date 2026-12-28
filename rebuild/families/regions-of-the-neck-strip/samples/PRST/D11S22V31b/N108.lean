import UREC.LNC5L.KeyC5LV1
import UREC.PinGlueV1
import UREC.LNC5L.PinC5LCutV1
import P2CERT.EzV1
import PRST.D11S22V31b.KP1

set_option autoImplicit false
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! # PRST.D11S22V31b.N108 (dapT1b1b; patch_sm9_tru_v2): C5Lp class l+_0 = ONE union leaf over the C5Lp box G of the region: 1 tiles (K-module keyed leaves), tile cover by a cut tree in C5Lp coordinates (UREC.tileCovCB), hull key discs (UREC.LeafWZK.unionPinP at UREC.PinC5L.c5lPins) -/

namespace PRST.D11S22V31b.N108

open PTM PTMCore1 CHTail.LC CHTail.GK PRST.D11S22V31b.UReg

noncomputable abbrev GC : List ℤ := [(9758988790522582711332970144 : ℤ), (10791023777619695921230638480 : ℤ), (76437961722593773458322096128 : ℤ)]
noncomputable abbrev GH : List ℕ := [(9758988790522582711332970144 : ℕ), (132096854808604083833148018 : ℕ), (2161559365470956964374642688 : ℕ)]

noncomputable def t_0 : UREC.PinTile 96 CHTail.LN.Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) UREC.LNC5L.KeyC5L.kapDC5 UREC.PinC5L.c5lPins :=
  ⟨PRST.D11S22V31b.Kk2c3.lfc_9, NS1C5L.HA0406VP15.CS, NS1C5L.HA0406VP15.HS, fun _ _ h => h⟩

noncomputable def ts : List (UREC.PinTile 96 CHTail.LN.Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) UREC.LNC5L.KeyC5L.kapDC5 UREC.PinC5L.c5lPins) := [t_0]

noncomputable def tree : UREC.CovC := .lf 0

theorem htree : UREC.tileCovCB (ts.map UREC.PinTile.box) tree (UREC.dblZ GC) (UREC.dblN GH) = true := by decide +kernel

noncomputable def EZu : List (Option NECK1.CellGlue4.DZ) := [none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some ⟨340911525729070962996646038637361834579, 15954649519424829536326036998017, 31069828755460055130287012672817915350⟩, some ⟨-4876252225480383523124488926102664505, -287968113114991902596276117952296933, 7202211652303386404337783881291981452⟩, some ⟨340912822297049023774724229892668105923, -7956977265052202593952858745526, 31070483497534835486399894584638174182⟩, none, none, none, none, none, none, none, none, none, none, none, none, some ⟨170456044256439826582712503899244356424, 3217725251092599249892858711406, 15548966472236705770816144544182712663⟩, none, none, some ⟨-160696232545173000910543645477816487014, -9489950218102716401453456482250527655, 27285017286602748423830762220853158891⟩]

theorem hezB : (ts.map (fun t => UREC.ezInclB t.x.EZ EZu)).all id = true := P2CERT.ezAll_of_walk (by decide +kernel)

theorem hez : ∀ t ∈ ts, UREC.ezInclB t.x.EZ EZu = true := by
  intro t ht
  have h := List.all_eq_true.mp hezB _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
  simpa using h

theorem hcntB : (ts.map (fun t => decide (1 ≤ t.x.l.cnt))).all id = true := by decide +kernel

theorem hcnt : ∀ t ∈ ts, 1 ≤ t.x.l.cnt := by
  intro t ht
  have h := List.all_eq_true.mp hcntB _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
  simpa using h

theorem hGB : UREC.PinC5L.boxC5LInB 96 CSR HSR GC GH = true := by decide +kernel

/-- **the union leaf of C5Lp class l+_0** (metadata: class 108, the region box, EZu) -/
noncomputable def lfu : UREC.LeafWZK 96 CHTail.LN.Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) UREC.LNC5L.KeyC5L.kapDC5 :=
  UREC.LeafWZK.unionPinP ts t_0.x 108 CSR HSR EZu 1 GC GH (UREC.cover_of_tileCovCB htree) hcnt hez (fun _ hR _ => hR.1)
    (fun C H => UREC.PinC5L.boxC5LInB 96 C H GC GH) (fun C H h P hR hP => UREC.PinC5L.inBox_c5lPins_of_boxC5LInB h hR.2.1 hR.2.2 hP)

end PRST.D11S22V31b.N108

#print axioms PRST.D11S22V31b.N108.lfu
#print axioms PRST.D11S22V31b.N108.hGB
