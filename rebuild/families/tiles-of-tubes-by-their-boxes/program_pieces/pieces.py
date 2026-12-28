"""pieces.py: the files that put one piece together: E3U (the piece: strip and column) and E3UK (the set of its strip in the last six unknowns)"""
from fractions import Fraction
SC = 1 << 36
def q(v): return '(%s : ℝ)' % Fraction(v, SC)

def e3u(box, col, kill, form, x2, strip, y, c, tiles):
    """box: name of the piece, col: of its column of tubes, kill: module of the kill; form: 0 = strips of two modes, 4 = strips of mode 4, 5 = the same with the kit M5; x2: ends of x2; strip: ends of x3 of the strip, y: of the piece; c: half width of the strip in h;
    tiles: (arm, tile, number of its tests, file of tests) for the tiles that cross the edge of the strip"""
    m4, m5 = form > 0, form == 5; S = 'WE3P%s.P0.S' % box; D = 'E3F1D_' + box; WC = 'WE3P_' + col; P = 'E3U_' + box; kit = [{0: 'E3UnionKitV2_c25kp', 4: 'E3UnionKitM4_e3union1', 5: 'E3UnionKitM5_e3union1'}[form]]
    left = lambda n, s: 'andL (' * n + s + ')' * n
    L = ['import ' + i for i in kit + [WC, 'H2E3KT_' + col, 'E3F1_' + box, 'E3FA_' + box, kill] + sorted({t[3] for t in tiles})] + ['', 'set_option autoImplicit false', 'set_option maxHeartbeats 40000000', 'set_option maxRecDepth 200000', '',
        "/-! %s (c25kp, e3tube/py/e3u_inst_emit_v1.py): the E3 union piece of hpAL2's pinned strip `WE3P%s.P0` and my E3 tube column `%s`" % (P, box, col),
        '(p1hE1f1 column facts `%s.colFacts`, hpH2 tile kills `H2E3KT_%s.col_kill`) over x2 in [%s, %s], x3 in [%s, %s], and its' % (WC, col, q(x2[0]), q(x2[1]), q(y[0]), q(y[1])),
        '`HpZ1.StripCellKitV1.PieceFacts` via `E3UnionKit.pieceFacts_union3`%s ((F1) `E3F1_%s.hF`, Ku sides `E3FA_%s.hFU`, strip kill `%s.killB`).' % ('%MODE4%', box, box, kill), 'Standard axioms only. -/', '', 'noncomputable section', '', 'namespace ' + P,
        'open Set Complex HpureE3Zone2 WallE1 WallGen WallGenP WallGenPIntK WallTube WallTube1D WallTube3 WallTubeE3AL2 WallE3UnionF WallE3UnionA', 'open WallTubeColX3 AL2E3Glue E3UnionKit' + ' E3UnionKitM4' * m4, '',
        'theorem andL {a b : Bool} (h : (a && b) = true) : a = true := by cases a <;> simp_all', 'theorem andR {a b : Bool} (h : (a && b) = true) : b = true := by cases a <;> cases b <;> simp_all', '', '/-- the E3 union piece: strip ∪ tube column -/',
        'def piece : Set ((ℝ × ℝ) × (Fin 7 → ℂ)) :=', '  AL2E3Piece.piece (rect %s.hB) (K3 %s.Kset) ∪ colPieceE3N (colTiles %s.arms)' % (S, S, WC), '', 'theorem x2B_eq : %s.x2B = CBall.mk (%d) (%d) 0 0 := rfl' % (S, *x2),
        'theorem cuts_lo : (%s.cuts3.getD 0 0 : Int) = %d := by decide' % (S, strip[0]), 'theorem cuts_hi : (%s.cuts3.getD (%s.cuts3.length - 1) 0 : Int) = %d := by decide' % (S, S, strip[1]),
        'theorem hB_eq : %s.hB = CBall.mk (-%d) %d (-%d) %d := rfl' % (S, c, c, c, c), '', 'theorem hTk : colTiles %s.arms = H2E3KT_%s.tiles := rfl' % (WC, col), '',
        'noncomputable def Vs : List TVals := [%s]' % ', '.join('E3UD_%s_%s.V%s' % (col, a, t[1:]) for a, t, _, _ in tiles), '',
        'theorem hT : ∀ i, i < %s.Ts.length → chkVals TE3 (%s.Ts.getD i dT) (Vs.getD i dV) = true ∧ chkInZ (%s.Ts.getD i dT) (Vs.getD i dV) = true := by' % (D, D, D)]
    count = ['  intro i hi', '  have hl : %s.Ts.length = %d := rfl' % (D, len(tiles)), '  rw [hl] at hi', '  interval_cases i']
    L += count + ['  · exact ⟨%s, andR (%s)⟩' % (left(n - 1, '%s.%s_all' % (f, t)), left(n - 2, '%s.%s_all' % (f, t))) for _, t, n, f in tiles]
    L += ['', "theorem hTsW : ∀ i, i < %s.Ts.length → ∀ m, cbSub' ((%s.Ts.getD i dT).Zb m) ((%s.Ts.getD i dT).Wb m) = true := by decide +kernel" % (D, D, D), '', 'theorem hTsCol : ∀ i, i < %s.Ts.length → %s.Ts.getD i dT ∈ colTiles %s.arms := by' % (D, D, WC)] + count
    L += ['  · exact mem_col_of_tile (A := %s.arm_%s) (by simp [%s.arms]) (k := %s) (j := %s) (by decide +kernel) (by decide +kernel)' % (WC, a, WC, *t[1:].split('_')) for a, t, _, _ in tiles]
    L += ['', 'theorem hrow0 : ∀ A ∈ %s.arms, ∀ j, j < A.n 0 → chkInnerB %s (A.tile 0 j).T (%d) (%d) = true ∧ cbIn (A.tile 0 j).T.hB %s.hB = true := by decide +kernel' % (WC, S, *y, S), '',
        'theorem pieceFacts : HpZ1.StripCellKitV1.PieceFacts %s %s %s %s piece := by' % (q(x2[0]), q(x2[1]), q(y[0]), q(y[1])), '  have hsc := scR_eq',
        '  refine pieceFacts_union%d%s %s.colFacts %s.hchk %s.hrows hTk H2E3KT_%s.col_kill' % (3 + m4, 'M5' * m5, WC, WC, WC, col),
        '    WE3P%s.P0 WE3P%s.P0_ok WE3P%s.P0_int %d hB_eq E3FAD_%s.FU E3FA_%s.hFU %s.Ts Vs hT %s.FF E3F1_%s.hF hTsW hTsCol (%d) (%d) hrow0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_' % (box, box, box, c, box, box, D, D, box, *y)] + ['  · rw [hsc]; norm_num'] * 6
    L += ['  · intro x hx', '    rw [x2B_eq]', '    show ((%d : Int) : ℝ) / scR ≤ (x : ℂ).re ∧ (x : ℂ).re ≤ ((%d : Int) : ℝ) / scR ∧ ((0 : Int) : ℝ) / scR ≤ (x : ℂ).im ∧' % tuple(x2), '      (x : ℂ).im ≤ ((0 : Int) : ℝ) / scR',
        '    simp only [Complex.ofReal_re, Complex.ofReal_im, Int.cast_zero, zero_div, le_refl, and_true]', '    rw [hsc]; obtain ⟨h1, h2⟩ := hx; constructor <;> push_cast <;> linarith', '  · intro y hy',
        '    rw [cuts_lo, cuts_hi, hsc]; obtain ⟨h1, h2⟩ := hy; constructor <;> push_cast <;> linarith', "  · intro s hsc' hx hy h Y hne hhB hY hz", "    exact %s.killB s hsc' ⟨hx.1, hx.2, hy.1, hy.2⟩ h Y hne hhB hY hz" % kill,
        '', 'end ' + P, '', 'end', '', '#print axioms %s.pieceFacts' % P, '']
    return '\n'.join(L) + '\n'

def e3uk(box, node, script='tools/node_py_v7.sh'):
    n, w = 'E3UK' + box, 'WE3P' + box
    return '''import AL2E3Glue3V1
import %s

set_option autoImplicit false

/-! %s (e3union1, %s): the strip K set `K3R = K3 %s.P0.S.Kset` of E3 union node %s
(for the kill generator gen_e3xkill_al2_v2; no zeta tree). Standard axioms only. -/

noncomputable section

namespace %s

open Complex HpureE3Zone2 WallE1 AL2E3ZP AL2E3ZPSound AL2E3Glue

def K3R : Set (Fin 6 → ℂ) := K3 %s.P0.S.Kset

theorem isCompact_K3R : IsCompact K3R := isCompact_K3 (WStrip.Kset_compact _)

end %s

end
''' % (w, n, script, w, node, n, w, n)
