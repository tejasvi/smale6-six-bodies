#!/usr/bin/env python3
"""cells.py: writes the Lean files FC1CPZ.*, FC1K1C.* and FC1PAR.*

One file holds up to 25 cells. A cell belongs to one tight box of a close pair. Another file has a theorem for the whole
range of the third parameter s on this box (the leaf). The file written here repeats it for the seven overlapping pieces
of the range ("slabs") which the files FC1RPG.* use, in exactly the form which they expect: namespace S0 .. S6, each with
dP (the tight box), B0 (the box with its slab) and the theorem kill. That a slab lies in the box of the leaf is checked in
the kernel (hsub).

usage:  cells.py --table TABLE.jsonl[.zst] MODULE OUTDIR | --all OUTDIR | --sums | --list      (as glue.py)

TABLE: one file a line (JSON), fields
  m  module
  v  1 or 2: the wording of the head comment
  d  (only where needed) how the leaf is used: "dead" = the leaf is stated on its own box and restricted afterwards;
     "z1ne" = the leaf leaves out one label (zeta = 1), a second theorem closes that label
  x  the cells: [tag, module of the leaf, wide chart 0/1, lift 0/1, theorem, namespace of the box (, second theorem, its module)]
"""
import hashlib
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from glue import SLABS, records

FIRST = ['LK1EA.GlueNV1', 'H1bFQ2G.FullLCellV1', 'H1bFQ2G.CongrV1', 'H1bFQ2G.S12V1', 'GBRayLow_v3']
CHART = 'MinkA.CoreK1.R5.chartK1'
MORE = ('open HA1.GK HA1.GK.TM2 L8B.F1.Iv MinkALeaf MinkALeaf.Rcp2 MinkA.CoreK1 MinkA.CoreK1.R5 RCF2.EC E1D.EBC RK1.F3D LK1EF '
        'K5MH.EbL K5MH.Mix4 K5MH.Mix5 SMLight1Z SMLight1ZL FCZ1\n\n')


def cell(mod, z, x):
    tag, imp, wide, lift, leaf, box = x[:6]
    P, HU, SG, how = mod + '.' + tag, ('false', 'true')[wide], ('false', 'true')[lift], z.get('d', '')
    b = '\nset_option autoImplicit false\nset_option maxHeartbeats 4000000\n\n'
    if z['v'] == 1:
        b += '/-! # %s (fc1OpenD1 k1cell/k1cell_emit_v1.awk): K1 cells of one tight row for the FC1 record glue (kind zsplit): the seven glue\n' % P
        b += 'slabs from the K1 leaf `%s` (fcc2a0b K1 production, module `%s`, ALL labels, zeta = 1 included).\n' % (leaf, imp)
    else:
        b += '/-! # %s (fc1OpenD1 k1cell/k1cell_emit_v2.awk): cells of one tight row for the FC1 record glue (kind zsplit): the seven glue\n' % P
        b += 'slabs from the all-label leaf `%s` (module `%s`, dP / B0 of `%s`), zeta = 1 included.\n' % (leaf, imp, box)
    b += 'Region H1bFQ2G.RgS0. Standard axioms only. -/\n\nnamespace %s\n\nopen MinkALeaf\n\n' % P
    if how == 'z1ne':
        b += MORE
    b += 'noncomputable abbrev dP : RG.Eng.PCert := %s.dP\n' % box
    for k, (c, r) in enumerate(SLABS):
        cg = 'RCF2.EP.cellGPP c dP %s B0 %s' % (SG, CHART)
        b += '\nnamespace S%d\nnoncomputable abbrev dP : RG.Eng.PCert := %s.dP\n' % (k, P)
        b += 'noncomputable abbrev B0 : MinkALeaf.BoxL := E1Leaf.LPK.slabB dP %d %d\n' % (c, r)
        b += 'theorem hsub : LK1EA.GlueN.subBox B0 %s.B0 = true := by decide +kernel\n' % box
        b += '/-- slab s%d, ALL labels, interface of the FC1 record glue (kind zsplit) -/\n' % k
        b += 'theorem kill (c : RG.Eng.Cert) (hc : c.huge = %s) (hT : RG.Eng.TightOK c dP) (hnd : RG.Eng.ndOK c = true)\n' % HU
        b += '    (hpos : ∀ r2 r3 : ℝ, c.prect.memR r2 r3 → 0 < r2 ∧ 0 < r3) (Rg : Set RG.GPt) (hRg : ∀ p ∈ Rg, p ∈ H1bFQ2G.RgS0)'
        if how == 'z1ne':
            b += '\n    (hz : RG.RestBoxKillAll {p : RG.GPt | p.1 ∈ GBCore.certSet c %s ∧ RCF2.zetap p = 1} := by exact %s) :\n' % (SG, x[6])
            b += '    RG.RestBoxKillAll (%s Rg) :=\n' % cg
            b += '  join_cell (fun R => %s R) (fun R p => cellGPP_iff c dP %s B0 %s R p) Rg\n' % (cg, SG, CHART)
            b += '    (H1bFQ2G.rbk_subset hz (fun p hp => by\n      obtain ⟨⟨r2, r3, z, -, hcm, hb, hr, hpe, -⟩, -, hzz⟩ := hp\n'
            b += '      exact ⟨⟨r2, r3, z, hcm, hb, hr, hpe⟩, hzz⟩))\n'
            b += '    (%s c hc hT hnd hpos B0 hsub Rg (fun p hp => H1bFQ2G.hRgS0 p (hRg p hp))\n' % leaf
            b += '      (fun p hp rho eps eps3 hB => by\n        obtain ⟨h1, h2, h3⟩ := H1bFQ2G.mono_facts_rgS0_B p (hRg p hp) rho eps eps3 hB\n'
            b += '        exact ⟨h1, h2, h3⟩))\n'
        else:
            b += ' :\n    RG.RestBoxKillAll (%s Rg) :=\n' % cg
            if how == 'dead':
                b += '  LK1EA.GlueN.subCell c dP %s B0 %s.B0 hsub %s _ (%s c hc hT hnd hpos Rg (fun p hp => H1bFQ2G.hRgS0 p (hRg p hp))\n' % (SG, box, CHART, leaf)
            else:
                b += '  %s c hc hT hnd hpos B0 hsub Rg (fun p hp => H1bFQ2G.hRgS0 p (hRg p hp))\n' % leaf
            b += '    (fun p hp rho eps eps3 hB => by\n      obtain ⟨h1, h2, h3⟩ := H1bFQ2G.mono_facts_rgS0_B p (hRg p hp) rho eps eps3 hB\n'
            b += '      exact ⟨h1, h2, h3⟩)%s\n' % (')' if how == 'dead' else '')
        b += 'end S%d\n' % k
    return b + '\nend %s\n' % P


def text(z):
    mod, x = z['m'], z['x']
    imp = list(dict.fromkeys(y[1] for y in x))
    if z.get('d') == 'z1ne':
        imp += list(dict.fromkeys(y[7] for y in x)) + ['FCZ1.RowV3']
    return (''.join('import %s\n' % m for m in imp + FIRST) + ''.join(cell(mod, z, y) for y in x)
            + ''.join('#print axioms %s.%s.S%d.kill\n' % (mod, y[0], k) for y in x for k in range(7)))


if __name__ == '__main__':
    import glue
    glue.text = text                          # the same command line as glue.py, with this writer
    glue.__doc__ = __doc__
    glue.main(sys.argv[1:])
