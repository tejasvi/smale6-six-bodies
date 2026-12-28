"""the Lean text of a join whose base is a tree of classes"""
import os, sys
lab, bm, em, tag, outdir = sys.argv[1:6]
assert lab in ('PM', 'MP'), lab
B = 'NPGPML.D3PTMT.%s.' % bm; W = 'NPGPMB.D3PTMB.%s.' % bm; E = 'NPGPME.D3PTMT.%s.' % em; NS = 'NPGPMJ.D3PTMGX.%s' % tag
if lab == 'PM':
    TAB1 = 'NPGHOLES1.D3PTMTabPMNRV1.tabsu_n3d8'; TAB2 = 'SPSNH1.D3PTML.D3PTMTabE2xPMV1.tabsu_n3d8'; FN = 'joinPieceNBXEcWsu'; CORE = 'D3ASM1.Core.LeadCoreSU 1'
else:
    TAB1 = 'NPGHOLES1.D3PTMTabMPNRV1.tab_n3d8'; TAB2 = 'SPSNH1.D3PTML.D3PTMTabE2xMPV1.tab_n3d8'; FN = 'joinPieceNBXEcW'; CORE = 'CHTail.LC.LeadCoreS 1'
if len(sys.argv) > 6 and sys.argv[6] not in ('', '-'):
    TAB1 = sys.argv[6]
    assert TAB1 in ('MXNPG.TabPMKL.tabsu_n3d8', 'MXNPG.TabMPKL.tab_n3d8', 'MXNPG.TabPMKE.tabsu_n3d8', 'MXNPG.TabMPKE.tab_n3d8', 'NPGKH.TabPMKH.tabsu_n3d8', 'NPGKH.TabMPKH.tab_n3d8', 'NPGKS.TabPMKS.tabsu_n3d8', 'NPGKS.TabMPKS.tab_n3d8', 'MRNBT.TabPMNRVC2V1.tabsu_n3d8', 'NPGKS.TabPMVCKS.tabsu_n3d8'), TAB1
    assert (lab == 'PM') == TAB1.endswith('tabsu_n3d8'), (lab, TAB1)
LAY = 'LAY_n3d8s184'
s = 'import NPGPML.%sV1\nimport NPGPMB.%sV1\nimport NPGPME.%sV1\nimport GLE2J.JoinNBXEcWV1\n\n' % (bm, bm, em)
s += 'set_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n'
s += ('/-! # NPGPMJ.%s (npkPmNear2, tools/mk_gx_inst_v7.py = glLean1 py/mk_e2j_inst_v1.py, %s form): the class-tree E2 join piece with chart W\n'
      'of the base NPGPML.%sV1 (classes CL, W family NPGPMB.%sV1) and the E2-LOW partner NPGPME.%sV1 (GLE2J.%s). -/\n\n') % (tag, lab, bm, bm, em, FN)
s += 'namespace %s\n\nopen PTM PTMCore1 SPSP1.D3PTM MRNB MMNEAR1.KJoin\n\n' % NS
s += ('/-- every class hull against every E2 tube -/\ntheorem cross_ok : GLE2J.crossHCB %sCL %s %sR %s.ckT %s.xdT %s.xdT = true := by decide +kernel\n\n'
      % (B, LAY, E, TAB2, TAB1, TAB2))
s += ('/-- the last-coordinate map of the sig box into the base box, `t = sig^2` -/\n'
      'def PHI : List ℤ := [%sCS.getD 2 0 * %sCS.getD 2 0 - 2 ^ 60 * %sCS.getD 2 0, 2 * %sCS.getD 2 0 * ((%sHS.getD 2 0 : ℕ) : ℤ),\n'
      '  ((%sHS.getD 2 0 : ℕ) : ℤ) * ((%sHS.getD 2 0 : ℕ) : ℤ)]\n\n') % (E, E, B, E, E, E, E)
s += 'def PW : List (List ℤ) := (List.range (%s.d + 1)).map (fun k => Nat.iterate (convL PHI) k [1])\n\n' % LAY
s += 'theorem disc_ok : discNEB %s %sCS %sHS %sRU %s %sCS %sHS %sRU PW = true := by decide +kernel\n\n' % (LAY, B, B, B, LAY, E, E, E)
s += 'theorem mag2_ok : magRowNsB %s %sR %s.ckT %swW = true := by decide +kernel\n\n' % (LAY, E, TAB2, W)
s += 'theorem count116 : 116 ≤ %sCL.length + %sR.length := by\n  rw [%shlen, %shlen]\n  all_goals decide\n\n' % (B, E, B, E)
s += 'theorem count120 : 120 ≤ %sCL.length + %sR.length + %sT.K := by\n  rw [%shlen, %shlen, %sT_K]\n  all_goals decide\n\n' % (B, E, W, B, E, W)
s += ('/-- **the joined near piece**: base classes + W family + E2-LOW partner -/\n'
      'noncomputable def piece : RGK1.D3G.PieceC (%s) :=\n'
      '  GLE2J.%s %s %s rfl rfl rfl (fun _ h => h) rfl rfl rfl\n'
      '    %suok %shr_ok %sCL %sall_ok %sXS %sxs_ok %sRS %spairs_ok\n'
      '    %slay_ok rfl %sbox_ok rfl\n'
      '    %sR %sRU %sside_ok %smenu_ok %schunk_all %stubeU_ok rfl %sKSM %sKNM %sSGM %ssep_ok %ssepS_ok %shks_ok\n'
      '    cross_ok rfl rfl rfl PW disc_ok\n'
      '    %sT %swW %shW5 %smag_ok mag2_ok count116 count120\n\n') % ((CORE, FN, TAB1, TAB2) + (B,) * 8 + (E,) * 2 + (E,) * 12 + (W,) * 4)
s += 'end %s\n\n' % NS
for nm in ('cross_ok', 'disc_ok', 'mag2_ok', 'count116', 'count120', 'piece'):
    s += '#print axioms %s.%s\n' % (NS, nm)
p = os.path.join(outdir, 'NPGPMJ', tag + '.lean'); os.makedirs(os.path.dirname(p), exist_ok=True)
with open(p, 'x') as f:
    f.write(s)
print('WROTE', p, len(s))
