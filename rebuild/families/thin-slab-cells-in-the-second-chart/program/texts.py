"""texts.py: the Lean texts of the slab in the second chart, for a cell (parts S1, S2, Z), an excluded quarter (S1, S2X, XL) and a disc with its excluded squares."""
from fractions import Fraction as Fr
from cells import OFFSET, ONE, WIDTH, cube_roots, far, first_stage, kept, second_stage, excluded, rectangle
HEAD = ['set_option autoImplicit false', 'set_option exponentiation.threshold 2048', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', 'set_option Elab.async false', '']
HEADZ = HEAD[:5] + ['set_option linter.unusedVariables false', 'set_option linter.unusedSimpArgs false', '']
OPEN = 'open C116L.E3 C133R2 TM2L RCRK1S1 TMStage1'; PM, IM, XM = 'TMStage1.ZW8R4Qf0c74e82', 'TMStage1.ZW8R4Jf0c74e82', 'TMStage1.ZW8R4Xd2b18bba'; G1, G2X = 'TMStage1.G1Gf0c74e82', 'TMStage1.G2GXd2b18bba'
TE = '(RCKIT.EZ.toE c)'; NNV = 'norm_num [C116L.E3.val, C116L.E3.B]'; NONE = '(⟨0, 0, 0, 0, 0⟩ : RCRK1S1.EncE)'; AT = (('X3_1', 'qX', 7), ('d35_1', 'qD', 8), ('x2', 'qx2', 10), ('y2n', 'qy2', 11))
DEN = '(den (%s.pre ++ %s.body1) (List.map (fun x : ℝ => (x : ℂ)) %s))'


def short(q): return str(q).replace('-', 'm').replace('/', 'o')
def real(q): return '(%d : ℝ)' % q.numerator if q.denominator == 1 else '(%d / %d : ℝ)' % (q.numerator, q.denominator)
def point(x, y): return '(⟨%s, %s⟩ : ℂ)' % (real(x), real(y))
def size(h): return '((%s : ℝ) : ℂ)' % real(h)
def step(s): return 'TOp.cst (%d) (%d) (%d)' % s[1:]
def row(l): return '[%s]' % ', '.join(map(str, l))
def up(l): return [OFFSET + x for x in l]
def one(M): return '⟨%d, %s, [%s], %d, %d⟩' % (OFFSET + M[0], row(up(M[1])), ', '.join(row(up(q)) for q in M[2]), M[3], M[4])
def rect(e): return '⟨%d, %d, %d, %d, %d⟩' % (e[0], *up(e[1:]))
def rects(l): return '[%s]' % ', '.join(map(rect, l))


def stage1(m, title, B, pre, L, ents):
    order = [B[i] for i in (0, 1, 2, 3, 4, 14, 15, 5, 6, 7, 8, 9, 10, 11, 12, 13)]
    return ['import TMStage1.StageV2', 'import ' + PM, ''] + HEAD + title + ['namespace ' + m, OPEN, '', 'noncomputable def pre : List TOp := [%s]' % ', '.join(map(step, pre)), '', 'noncomputable def bcs : List Nat := ' + row(up(c for c, _ in order)), '',
            'noncomputable def bhs : List Nat := ' + row(h for _, h in order), '', 'noncomputable def lits : List CTM2 := [%s]' % ', '.join('⟨%s, %s⟩' % (one(x), one(y)) for x, y in L), '', 'noncomputable def ents : List EncE := ' + rects(ents), '',
            'theorem cert : encStageE (pre ++ %s.body1) bcs bhs %s.outs1 lits ents = true := by decide +kernel' % (PM, PM), '', 'end ' + m, '', '#print axioms %s.cert' % m]


def staged(name, ents, body, S1, proof):
    """the theorem that joins both stages"""
    return ['theorem %s : ∀ xs, InBox %s.bcs %s.bhs xs →' % (name, S1, S1), '    (∀ e ∈ %s.ents, e.den %s) ∧' % (S1, DEN % (S1, PM, 'xs')), '    ∀ e ∈ %s, e.den (den %s (%s.outs1.map (fun k =>' % (ents, body, PM),
            '      %s.getD k 0))) :=' % (DEN % (S1, PM, 'xs')), '  stagedE_sound %s.cert %s' % (S1, proof), '']


class Place:
    """a square (centre cr + i ci, half side h) over the disc number k of tau and part j of n of the range of r13: how the texts speak of it"""
    def __init__(s, piece, k, cr, ci, h, n=1, j=0):
        s.p, s.cell = piece, (k, cr, ci, h, n, j); s.A1 = 'RCRK1S1R3.A1' + piece.name; x, y = piece.corner; s.big, s.bigsize, s.centre, s.half = point(x, y), size(Fr(1, 64)), point(cr, ci), size(h); s.cr, s.ci, s.h = cr, ci, h
        d = (piece.b - piece.a) / n; s.sa, s.sb = piece.a + d * j, piece.a + d * (j + 1); s.qw = 'Complex.I' if piece.sign == 1 else '(-Complex.I)'; s.tau = piece.tau[k]; s.inputs = '(%s.cpInZ %s %s %s)' % (G1, TE, s.centre, s.half)

    def hypotheses(s, end):
        t = s.tau; return ['    (hA1 : InBox %s.bcsA1 %s.bhsA1 (RCRK1S1H1.R3A1.cpIn %s %s %s))' % (s.A1, s.A1, TE, s.big, s.bigsize),
            '    (htau : ‖%s.tau - %s‖ ≤ %s) (hw : ‖%s.d25 / %s.d35 - %s‖ ≤ 67 / 5000)' % (TE, point(*t), real(s.p.rt), TE, TE, s.qw), '    (hcell : |%s.sg.re - %s| ≤ %s ∧ |%s.sg.im - %s| ≤ %s)' % (TE, real(s.cr), real(s.h), TE, real(s.ci), real(s.h)),
            '    (hr : %s ≤ RCKIT.MRE.r13 %s ∧ RCKIT.MRE.r13 %s ≤ %s)%s' % (real(s.sa), TE, TE, real(s.sb), end)]

    def in_box(s, B, S1):
        """the theorem that the box of the cell holds the coordinates of every point of the slab over the square"""
        A1 = s.A1; lo, hi = cube_roots(s.sa, s.sb); E = '((%s.sg - %s) / %s)' % (TE, s.centre, s.half); c = [OFFSET + x for x, _ in B]; h = [x for _, x in B]; v = lambda i: (c[i], h[i])
        L = ['/-- the permuted S1 box of the cell holds the stage-1 inputs at the chart point -/', 'theorem inBox (c : RCOEZ.Chart) (hb : RCKIT.MRE.MRBaseE %s)' % TE,
             '    (hthin : |RCKIT.MRE.r23 %s - 1 - RCKIT.MRE.r13 %s| < ‖%s.sg ^ 2 * %s.xi3‖ ^ 2)' % (TE, TE, TE, TE)] + s.hypotheses(' :') + ['    InBox %s.bcs %s.bhs %s := by' % (S1, S1, s.inputs),
             '  have hS1 : (RCRK1S1R3.cvals %s.csA1).getD 2 0 = %s := by' % (A1, s.big), '    rw [RCRK1S1H1.cvals_getD]; exact RCRK1S1H1.cv_mk _ _ _ _ (by norm_num) (by norm_num)', '  have hH1 : (RCRK1S1R3.cvals %s.csA1).getD 3 0 = %s := by' % (A1, s.bigsize),
             '    rw [RCRK1S1H1.cvals_getD]; exact RCRK1S1H1.cv_re _ _ (by norm_num)', '  have hh1 : %s ≠ 0 := by norm_num' % s.bigsize, '  have hall1 : %s.csA1.all RCRK1S1R3.TOp.isCst = true := by decide +kernel' % A1,
             '  have hlen1 : %s.csA1.length = 4 := by decide +kernel' % A1, '  have hnz1 : RCRK1S1H1.shapeNZ RCRK1S1H1.R3A1.DEN %s.LA1 = true := by decide +kernel' % A1]
        for n, q, i in AT: L += ['  have %s := RCRK1S1H1.R3A1.rect_%s %s.csA1 %s.bcsA1 %s.bhsA1 %s.LA1 hall1 hlen1 %s.certA1 hnz1 %s hb %s %s hh1 hS1 hH1 hA1' % (q, n, A1, A1, A1, A1, A1, TE, s.big, s.bigsize),
                                 "    (%s.LA1.getD %d %s) (RCRK1S1H1.getD_mem' _ _ _ (by decide +kernel)) (by decide +kernel)" % (A1, i, NONE)]
        L += ['  have hE := RCRK1S1R3.e_bounds (sg := %s.sg) (sgc := %s) (hsg := %s) (by norm_num)' % (TE, s.centre, real(s.h)), '    (by simpa using hcell.1) (by simpa using hcell.2)', '  have hQ := RCRK1S1R3.q_bounds hE.1 hE.2',
              '  have hs13 : %s ≤ RCRK1S1H1.R3A1.s13 %s ∧ RCRK1S1H1.R3A1.s13 %s ≤ %s := by' % (real(lo), TE, TE, real(hi)), '    unfold RCRK1S1H1.R3A1.s13; rw [RCRK1S1R3.s13_eq]',
              '    exact RCRK1S1R3.cbrt_mem hr.1 hr.2 (by norm_num) (by norm_num) (by norm_num) (by linarith [hr.1])', '  have hw2 := RCRK1S1R3.disc_box hw', '  have ht2 := RCRK1S1R3.disc_box htau',
              '  have z0 : |RCRK1S1H1.R3A1.s13 %s - val %d| ≤ (%d : ℝ) / 2 ^ 64 :=' % (TE, *v(0)), '    RCRK1S1R3.box_coord (RCRK1S1R3.abs_sub_mid hs13.1 hs13.2) (by %s)' % NNV]
        for i, x, r, q in ((1, E + '.re', 1, 'hE.1'), (2, E + '.im', 1, 'hE.2'), (3, '(%s ^ 2).re' % E, 1, 'hQ.1'), (4, '(%s ^ 2).im' % E, 2, 'hQ.2')):
            L += ['  have z%d : |%s - val %d| ≤ (%d : ℝ) / 2 ^ 64 :=' % (i, x, *v(i)), '    RCRK1S1R3.box_coord (m := 0) (r := %s) (by rw [sub_zero]; exact %s) (by %s)' % (r, q, NNV)]
        for y, i in (5, 14), (6, 15):
            L += ["  have y%d := RCRK1S1H1.coord_of_norm (RCRK1S1H1.d12c_coord (cN := %d) (hN := %d) (dx := %d) (dy := %d) (dx' := %d) (dy' := %d)" % (y, *v(i), *s.p.fx, *s.p.fy), '    (ac := 0) hb.fd12 qx2 qy2 (by decide +kernel))']
        L += ['  have y7 := RCRK1S1H1.del_coord (dl := RCKIT.MRE.r23 %s - 1 - RCKIT.MRE.r13 %s) (X3 := RCKIT.MRE.X3 %s) (sg := %s.sg) (xi3 := %s.xi3)' % (TE, TE, TE, TE, TE),
              '    (cN := %d) (hN := %d) (dx := %d) (dy := %d) (ac := 0) rfl hthin qX (by decide +kernel)' % (*v(5), *s.p.del1)]
        for y, i, q in (8, 6, 'qX'), (12, 10, 'qD'):
            L += ['  have y%d := RCRK1S1H1.inBox2_of_inRect (cr := %d) (hr := %d) (ci := %d) (hi := %d) %s' % (y, *v(i), *v(i + 1), q), '    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)']
        for z, i, m, r, q in ((10, 8, '(%s).re' % s.qw, WIDTH, 'hw2.1'), (11, 9, '(%s).im' % s.qw, WIDTH, 'hw2.2'), (14, 12, real(s.tau[0]), s.p.rt, 'ht2.1'), (15, 13, real(s.tau[1]), s.p.rt, 'ht2.2')):
            L.append('  have z%d := RCRK1S1R3.box_coord (c := %d) (h := %d) (m := %s) (r := %s) %s (by %s)' % (z, *v(i), m, real(r), q, NNV))
        return L + ['  exact ⟨z0, z1, z2, z3, z4, y5.1, y6.2, y7, y8.1, y8.2, z10, z11, y12.1, y12.2, z14, z15, trivial⟩', '']

    def registers(s, S1, G):
        """the part of a proof that turns the registers of both stages into the quantities of the chart"""
        d = DEN % (S1, PM, s.inputs)
        return ['  have hS : (RCRK1S1R3.cvals %s.pre).getD 3 0 = %s := by' % (S1, s.centre), '    rw [RCRK1S1H1.cvals_getD]; exact RCRK1S1H1.cv_mk _ _ _ _ (by norm_num) (by norm_num)', '  have hH : (RCRK1S1R3.cvals %s.pre).getD 4 0 = %s := by' % (S1, s.half),
                '    rw [RCRK1S1H1.cvals_getD]; exact RCRK1S1H1.cv_re _ _ (by norm_num)', '  have hc : (RCRK1S1R3.cvals %s.pre).length = 5 := by' % S1, '    unfold RCRK1S1R3.cvals; rw [List.length_map]; rfl',
                '  have hn1 := %s.nz_of_ents %s.pre hpre %s.ents shp1 _ h1' % (G1, S1, S1), '  have hg := %s.glue1 %s P.mr %s %s (by norm_num) _ hc hS hH hn1' % (G1, TE, s.centre, s.half), '  have e1 : ∀ k, %s.getD k 0 =' % d,
                '      TMStage1.G1Sf0c74e82.R %s (RCRK1S1R3.cvals %s.pre) k := fun k => %s.regs_of_prefix %s.pre hpre _ k' % (s.inputs, S1, G1, S1), '  have hv : %s.outs1.map (fun k => %s.getD k 0) =' % (PM, d), '      %s.vinZ c := by' % G,
                '    simp only [e1]', '    exact hg.trans rfl', '  rw [hv] at h2']


def signs(piece): return ['pP', 'pM', 'mP', 'mM'] + (['pP2', 'pM2', 'mP2', 'mM2'] if piece.second else [])


def cell(P, piece, k, lev, cr, ci, n, j, keep, parts):
    """the texts of the asked parts (S1, S2, Z) of a cell"""
    h = Fr(1, 64 << lev); cid = '%s_k%d_L%d_%s_%s_n%d_%d' % (piece.name, k, lev, cr, ci, n, j); base = 'RCRK1S1ZW.C.%s.k%dL%d_%s_%s_n%d_%d' % (piece.name, k, lev, short(cr), short(ci), n, j); S1, S2, Z = (base + e for e in ('_S1', '_S2', '_Z')); out = {}
    B, pre, R, ents = first_stage(P, piece, k, cr, ci, h, n, j); L = kept(P, R, keep); progs = signs(piece)
    if 'S1' in parts: out[S1] = stage1(S1, ['/-! # %s (tmStage1, emit_cells_v2): STAGE-1 certificate of the zeta-w cell %s (%s.body1 on the' % (S1, cid, PM),
        'PERMUTED cell box [s13, e.re, e.im, q.re, q.im, d12c.re, d12c.im, del, X3, w, d35, tau] = v8 box positions [0, 1, 2, 3, 4, 14, 15, 5, 6, 7, 8, 9, 10, 11, 12, 13]; literals of the S1OUT',
        'registers with the noise symbols >= %d dropped; rectangles of the %d stage-1 inverses). -/' % (keep, len(ents)), ''], B, pre, L, ents)
    if set(parts) <= {'S1'}: return out
    E = {c: second_stage(P['progs'][c], L) for c in progs}
    if 'S2' in parts:
        t = ['import ' + S1, ''] + HEAD + ['/-! # %s (tmStage1, emit_cells_v2): STAGE-2 certificates of the zeta-w cell %s, programs %s' % (S2, cid, ' '.join(progs)),
             '(%s.body2<cb> on %s.lits, keep %d); ents<cb> = the 101 ZRegRects fields in field order, then the other inverses / outputs. -/' % (PM, S1, keep), '', 'namespace ' + S2, OPEN, '']
        for c in progs:
            t += ['noncomputable def ents%s : List EncE := %s' % (c, rects(E[c][0] + E[c][1])), '', 'theorem cert%s : encLeafI %s.body2%s %s.lits ents%s = true := by decide +kernel' % (c, PM, c, S1, c), ''] + staged('staged' + c, 'ents' + c, PM + '.body2' + c, S1, 'cert' + c)
        out[S2] = t + ['end ' + S2, ''] + ['#print axioms %s.staged%s' % (S2, c) for c in progs]
    if 'Z' in parts:
        p = Place(piece, k, cr, ci, h, n, j); G = lambda c: 'TMStage1.G2G%sf0c74e82' % c
        t = ['import ' + m for m in [S2, G1] + [G(c) for c in progs] + ['RCRK1S7.CellRectsZV1', p.A1, 'RCRK1S1R3.BoxBoundsV1', 'RCRK1S1R3.BoxCoordV1', 'RCRK1S1H1.R3CellV1', 'RCRK1S1H1.StageV1', 'RCRK1S1H1.StageV2', 'RCRK1S1H1.StageV3']] + [''] + HEADZ
        t += ['/-! # %s (tmStage1, emit_zcell_v1): LEAF layer of the zeta-w cell %s (programs %s): register rectangles' % (Z, cid, ' '.join(progs)),
              '`R<cb>` / `X<cb>` of the stage-2 entries, `rectsOK`, the box `inBox` (A1 piece %s, rcoutRK1s1h1 A2-box template, permuted order)' % piece.name,
              'and `leaf<cb> c σ P hσ hal hA1 htau hw hcell hr : ETUBEASM1.CellOKZ c σ`. -/', '', 'namespace ' + Z, OPEN, '', 'noncomputable section', '']
        for c in progs:
            F, X = E[c]; t += ['def R%s : RCRK1S1ZW.ZRegRects := ⟨%s⟩' % (c, ', '.join('⟨%d, %d, %d, %d⟩' % tuple(up(e[1:])) for e in F)), '', 'def X%s : List EncE := %s' % (c, rects(X)), '',
                  'theorem ents%s_eq : %s.ents%s = TMStage1.zents R%s %s.I%s ++ X%s := rfl' % (c, S2, c, c, IM, c, c), '', 'theorem ok%s : RCRK1S7.ZW.rectsOK R%s = true := by decide +kernel' % (c, c), '',
                  'theorem shp2%s : RCRK1S1H1.shapeNZ %s.DEN2 %s.ents%s = true := by decide +kernel' % (c, G(c), S2, c), '']
        t += ['theorem shp1 : RCRK1S1H1.shapeNZ %s.DEN %s.ents = true := by decide +kernel' % (G1, S1), '', 'theorem hpre : %s.pre.all RCRK1S1R3.TOp.isCst = true := by decide +kernel' % S1, ''] + p.in_box(B, S1)
        for c in progs:
            sg, al, w = 1 if c[0] == 'p' else -1, 1 if c[1] == 'P' else -1, '(RCKIT.omg ^ 2)' if c.endswith('2') else 'RCKIT.omg'
            t += ['/-- **leaf %s** (sigma %d, al sign %d, zeta %s) of the cell %s -/' % (c, sg, al, w, cid), 'theorem leaf%s (c : RCOEZ.Chart) (σ : ℝ) (P : RCRK1S7.ZW.PtZB %s σ c) (hσ : σ = %d) (hal : %s)' % (c, w, sg, '0 < c.al.re' if al == 1 else 'c.al.re < 0')]
            t += p.hypotheses(' :') + ['    ETUBEASM1.CellOKZ c σ := by', '  have hbox := inBox c P.mr P.thin hA1 htau hw hcell hr', '  obtain ⟨h1, h2⟩ := %s.staged%s _ hbox' % (S2, c)] + p.registers(S1, G(c))
            t += ['  have hn2 := %s.nz2_of_ents %s.ents%s shp2%s _ h2' % (G(c), S2, c, c), '  have h3 : ∀ e ∈ TMStage1.zents R%s %s.I%s ++ X%s, e.den (den %s.body2%s (%s.vinZ c)) := by' % (c, IM, c, c, PM, c, G(c)), '    rw [← ents%s_eq]; exact h2' % c,
                  '  have hat := TMStage1.zregsAt_of R%s %s.I%s _ X%s h3' % (c, IM, c, c), '  exact RCRK1S7.ZW.cellOKZ_of_rects R%s ok%s (%s.zregsIn_of_at R%s c σ P hσ hal hn2 hat)' % (c, c, G(c), c), '']
        out[Z] = t + ['end', '', 'end ' + Z, ''] + ['#print axioms %s.leaf%s' % (Z, c) for c in progs]
    return out


def quarter_name(piece, k, lev, cr, ci): return 'RCRK1S1ZW.X.%s.k%dL%d_%s_%s' % (piece.name, k, lev, short(cr), short(ci))


def quarter(P, piece, k, lev, cr, ci, keep, parts):
    """the texts of the asked parts (S1, S2X, XL) of a quarter in which no point of the slab lies"""
    h = Fr(1, 64 << lev); cid = '%s_k%d_L%d_%s_%s' % (piece.name, k, lev, cr, ci); base = quarter_name(piece, k, lev, cr, ci); S1, S2, X = (base + e for e in ('_S1', '_S2X', '_XL')); out = {}; B, pre, R, ents = first_stage(P, piece, k, cr, ci, h, 1, 0); L = kept(P, R, keep)
    if 'S1' in parts: out[S1] = stage1(S1, ['/-! # %s (tmStage1, emit_xcells_v1): STAGE-1 certificate of the zeta-w p35 EXCLUSION quarter %s (%s.body1 on the' % (S1, cid, PM),
        'PERMUTED quarter box, whole segment; literals with the noise symbols >= %d dropped; rectangles of the %d stage-1 inverses). -/' % (keep, len(ents)), ''], B, pre, L, ents)
    if set(parts) <= {'S1'}: return out
    E = excluded(P['X'], L); _, a, b, c, d = E[0]; verdict = 'IM+' if c > 0 else 'IM-' if d < 0 else 'RE-'
    if 'S2X' in parts:
        out[S2] = ['import ' + S1, 'import ' + XM, ''] + HEAD + ['/-! # %s (tmStage1, emit_xcells_v1): STAGE-2X certificate of the p35 exclusion quarter %s: the P35 = sg3 m3T conj m5T' % (S2, cid),
            'rectangle (entry 0, verdict %s) and the body2X inverses, on %s.lits (keep %d). -/' % (verdict, S1, keep), '', 'namespace ' + S2, OPEN, '', 'noncomputable def ents : List EncE := ' + rects(E), '',
            'theorem cert : encLeafI %s.body2X %s.lits ents = true := by decide +kernel' % (XM, S1), ''] + staged('staged', 'ents', XM + '.body2X', S1, 'cert') + ['end ' + S2, '', '#print axioms %s.staged' % S2]
    if 'XL' in parts:
        p = Place(piece, k, cr, ci, h)
        t = ['import ' + m for m in [S2, G1, G2X, p.A1, 'RCRK1S7.PtZV2', 'RCRK1S1R3.BoxBoundsV1', 'RCRK1S1R3.BoxCoordV1', 'RCRK1S1H1.R3CellV1', 'RCRK1S1H1.StageV1', 'RCRK1S1H1.StageV2', 'RCRK1S1H1.StageV3']] + [''] + HEADZ
        t += ['/-! # %s (tmStage1, emit_xleaf_v1): LEAF of the p35 exclusion quarter %s (verdict %s): the certified P35 rectangle' % (X, cid, verdict), '`RP` misses the positive real axis (`exclOK`), the box `inBox` and `quarter : False` at every binder point of the quarter. -/', '',
              'namespace ' + X, OPEN, '', 'noncomputable section', '', 'def RP : RCRK1S1ZW.ZRect := ⟨%d, %d, %d, %d⟩' % tuple(up((a, b, c, d))), '', 'theorem okP : RCRK1S1ZW.X.exclOK RP = true := by decide +kernel', '',
              'theorem shp1 : RCRK1S1H1.shapeNZ %s.DEN %s.ents = true := by decide +kernel' % (G1, S1), '', 'theorem hpre : %s.pre.all RCRK1S1R3.TOp.isCst = true := by decide +kernel' % S1, ''] + p.in_box(B, S1)
        t += ['/-- **the quarter is empty**: no binder point (any zeta) lies in it -/', 'theorem quarter (c : RCOEZ.Chart) (σ : ℝ) {zw : ℂ} (P : RCRK1S7.ZW.PtZB zw σ c)'] + p.hypotheses(' : False := by')
        t += ['  have hbox := inBox c P.mr P.thin hA1 htau hw hcell hr', '  obtain ⟨h1, h2⟩ := %s.staged _ hbox' % S2] + p.registers(S1, G2X)
        t += ["  have hm := %s.p35_mem c P.gz %s.ents h2 (%s.ents.getD 0 %s) (RCRK1S1H1.getD_mem' _ _ _ (by decide +kernel)) (by decide +kernel)" % (G2X, S2, S2, NONE), '  exact RCRK1S1ZW.X.excl_of_binder P.gz RP okP hm', '', 'end', '', 'end ' + X, '', '#print axioms %s.quarter' % X]
        out[X] = t
    return out


def outside(cr, ci, h): x, y = max(abs(cr) - h, 0), max(abs(ci) - h, 0); return x * x + y * y > Fr(1, 1024)      # the square misses the disc of radius 1/32


def halving(piece, k, built, lev, cr, ci, hyp, depth, used):
    """a proof that a square is empty, out of its four quarters"""
    x, y, sp, h = TE + '.sg.re', TE + '.sg.im', ' ' * (2 * depth + 2), Fr(1, 128 << lev); L = ['%srcases le_or_gt %s %s with hx%d | hx%d <;> rcases le_or_gt %s %s with hy%d | hy%d' % (sp, x, real(cr), depth, depth, y, real(ci), depth, depth)]
    for a, b in (0, 0), (0, 1), (1, 0), (1, 1):
        u, v, q = cr + (2 * a - 1) * h, ci + (2 * b - 1) * h, 'hq%d_%d%d' % (depth, a, b)
        L.append('%s· have %s : |%s - %s| ≤ %s ∧ |%s - %s| ≤ %s := RCRK1S7.ZWC.GenSq.sq_%d%d %s hx%d hy%d (by norm_num) (by norm_num) (by norm_num)' % (sp, q, x, real(u), real(h), y, real(v), real(h), a, b, hyp, depth, depth))
        if outside(u, v, h):
            def side(c, i):
                if c - h >= 0: return c - h, '(Or.inl (RCRK1S7.ZWC.GenSq.lo_of_sq %s.%d (by norm_num)))' % (q, i)
                if c + h <= 0: return -(c + h), '(Or.inr (RCRK1S7.ZWC.GenSq.hi_of_sq %s.%d (by norm_num)))' % (q, i)
                return Fr(0), '(Or.imp_right (fun hz => by rw [neg_zero]; exact hz) (le_total 0 _))'
            (m, s), (n, t) = side(u, 1), side(v, 2); L.append('%s  exact (RCRK1S7.ZWC.GenOut.out_disc P.sgS (a := %s) (b := %s) (by norm_num) (by norm_num) %s %s (by norm_num)).elim' % (sp, real(m), real(n), s, t))
        elif (lev + 1, u, v) in built: n = quarter_name(piece, k, lev + 1, u, v) + '_XL'; used.add(n); L.append('%s  exact %s.quarter c σ P hA1 htau hw %s hr' % (sp, n, q))
        else: L += halving(piece, k, built, lev + 1, u, v, q, depth + 1, used)
    return L


def disc(piece, k, edition, squares, built):
    """the text that shows the excluded squares over the disc number k of tau to be empty; squares = (level, centre, is it one quarter by itself), built = the quarters that have a text"""
    m = 'RCRK1S1ZW.X.%s.k%d' % (piece.name, k); used = set(); t = []; names = []
    for lev, cr, ci, alone in squares:
        n = 'excl_%d_%s_%s' % (lev, short(cr), short(ci)); names.append(n); cid = lambda c: '%s_k%d_%s%d_%s_%s' % (piece.name, k, c, lev, cr, ci)
        t += ['/-- the excl square %s is empty%s -/' % (cid('X'), ' (one X cell: %s)' % cid('L') if alone else ''), 'theorem %s (c : RCOEZ.Chart) (σ : ℝ) {zw : ℂ} (P : RCRK1S7.ZW.PtZB zw σ c)' % n] + Place(piece, k, cr, ci, Fr(1, 64 << lev)).hypotheses(' : False := by')
        if alone and (lev, cr, ci) in built: q = quarter_name(piece, k, lev, cr, ci) + '_XL'; used.add(q); t += ['  exact %s.quarter c σ P hA1 htau hw hcell hr' % q, '']
        else: t += halving(piece, k, built, lev, cr, ci, 'hcell', 0, used) + ['']
    return ['import ' + n for n in sorted(used)] + ['import RCRK1S7.ZWC.GenSq', 'import RCRK1S7.ZWC.GenOut', ''] + HEADZ + ['/-! # %s (tmStage1, emit_xleaf_v%s): the p35 EXCLUSION leaves of disc %d of piece %s: excl_<lev>_<cr>_<ci> : False on' % (m, edition, k, piece.name),
        'each planner excl square of the plan (any zeta): xself leaves = their own X cell, others split into their quarter leaves', '`<quarter>_XL.quarter` (squares missing the sg disc: GenOut.out_disc). -/', '', 'namespace ' + m, OPEN, ''] + t + ['end ' + m, ''] + ['#print axioms %s.%s' % (m, n) for n in names]
