"""texts.py: the Lean files of one lattice, in the packages E1ESC, E1ESCR and E1K.

    L     the packed cells, the table of neighbours, the box                   P<k>  the test of each cell and of its neighbours, some cells a file
    S     (oldest style) middle and radius of each cell                        A2    all cells pass, the lattice is closed, m2 and h are the same in all
    K     over the core of each cell a point is alone, or there is one fold    W     from A2 and K: the four facts about the set of the lattice
    F     (in place of W) the same with the other solutions of the box, which are held by trees
    PD, and files of the same content in E1ESC.PDX, E1K.PDX, E1K.PDR and E1ESCR.PD: the cells unpacked, compared with L
    SA    boxes around the solutions at one point lie in the set

The files were written over some weeks by several versions of one program; words of the table say which style a file has."""
from fractions import Fraction as Fr

from exclude import SC, fr_lit, kc2_lit, kc4_lit, kc5_lit, kill_choose2, kill_choose4, kill_choose5, rows_lit

TEST = {3: 'E1ESC.PackE3B.pieceBoxOK m2c h2 H (ns.getD %d 0) = true',
        31: 'E1ESCA.PackE31.pieceBoxOK31 m2c h2 H (ns.getD %d 0) = true', 'old': 'E1ESC.PackE3.pieceAllE3N (ns.getD %d 0) = true'}
LOW2, HIGH2 = '(((m2c - h2 : Int) : Real) / scaleR)', '(((m2c + h2 : Int) : Real) / scaleR)'
LOW3, HIGH3 = '(((m3c - h3 : Int) : Real) / scaleR)', '(((m3c + h3 : Int) : Real) / scaleR)'
LIMITS = ' '.join((LOW2, HIGH2, LOW3, HIGH3))
SET = {3: 'E1ESC.GlueE3.escTubeE3 ', 31: 'E1ESC.TubeG.escTube E1ESC.Charts.chartE31 '}


def box_of(me, name):
    """the box as the comments of L and A2 name it"""
    return name[:7] if me.startswith('E1ESCR.') else name


def file_L(r, me, name, old):
    ns, (s0, hs, c3, h3) = ['0x%x' % n for n in r['packed']], r['box']
    t = ['E1ESC.PackE3V1', 'E1ESC.CovLatNV1'] if old else ['E1ESC.PackE3BV1'] if r['chart'] == 3 else ['E1ESCA.PackE31V1']
    t = ['import ' + m for m in t] + ['', '/-! # %s.L (esc1E1, py/e3_emit_box_v1.py): Case-1E escape box %s, chart %d, %d packed pieces (lattice h = %d / 2^60,'
                                      % (me, box_of(me, name), r['chart'], len(ns), r['h']), 'slab m2c %d +- %d, m3 range (%d -+ %d) / 2^60). -/' % (s0, hs, c3, h3), '',
                                      'set_option maxHeartbeats 0', '', 'namespace ' + me, '']
    groups = [ns[i:i + 16] for i in range(0, len(ns), 16)]
    for k, g in enumerate(groups):
        t += ['def ns%d : List ℕ := [%s]' % (k, ',\n  '.join(g)), '']
    t += ['def ns : List ℕ := ' + ' ++ '.join('ns%d' % k for k in range(len(groups))), '']
    rows = ('[' + ', '.join('none' if e is None else 'some %d' % e for e in w) + ']' for w in r['table'])
    t += ['def wit : List (List (Option ℕ)) := [%s]' % ',\n  '.join(rows), '']
    t += ['def %s : ℤ := %d' % x for x in (('m2c', s0), ('h2', hs), ('m3c', c3), ('h3', h3), ('H', r['h']))]
    t += ['', 'def LN : E1ESC.CovLatN.LatN := ⟨H, ns, wit, 7, ((m3c - h3 : ℤ) / (C143ESC.TM.SC : ℚ)), ((m3c + h3 : ℤ) / (C143ESC.TM.SC : ℚ))⟩', '', 'end ' + me]
    return '\n'.join(t) + '\n'


def file_P(r, me, cells, old):
    t = ['import %s.L' % me, '', 'set_option maxHeartbeats 0', 'set_option Elab.async false', '', 'namespace ' + me, '']
    for k in cells:
        t += ['theorem ok%d : %s := by decide +kernel' % (k, TEST['old' if old else r['chart']] % k), '', 'theorem lat%d : E1ESC.CovLatN.pieceLatOKN LN %d = true := by decide +kernel' % (k, k), '']
    return '\n'.join(t + ['end ' + me, ''])


def file_S(r, me, name):
    t = ['import %s.L' % me, '', '/-! # %s.S (esc1E1, py/e3_emit_sa_v2.py): slab / rt header facts of the %d pieces of box %s, one kernel decide per piece. -/' % (me, len(r['packed']), name),
         '', 'set_option maxHeartbeats 0', 'set_option Elab.async false', '', 'namespace ' + me, '']
    for k in range(len(r['packed'])):
        d = '(C143ESC.Pack.decode (ns.getD %d 0)).d' % k
        t += ['theorem hs%d : decide (%s.s0 = m2c ∧ %s.hs = h2 ∧ %s.rt = H) = true := by decide +kernel' % (k, d, d, d), '']
    return '\n'.join(t + ['end ' + me, ''])


def file_A2(r, me, name, files, old):
    n, chart = len(r['packed']), 'old' if old else r['chart']
    each = lambda x: '\n'.join('  · exact %s%d' % (x, k) for k in range(n))
    about = {3: '''/-! # %s.A2 (esc1E1, py/e3_emit_box_v4.py): assembly of the Case-1E escape box %s: ContG / KOKE3 / Cov (box_facts_B), with the premises
hall / hlat / hslab / hrt of E1ESC.Final.rowTube_four. -/''', 31: '''/-! # %s.A2 (esc1E1, py/e3_emit_box_v4.py): assembly of the Case-1E escape box %s: CHART 31: the premises
hall / hlat / hslab / hrt of E1ESC.Final.rowTube_four. -/''', 'old': '''import ''' + me + '''.S

/-! # %s.A2 (esc1E1, py/e3_emit_sa_v2.py): assembly of the Case-1E escape box %s: ContG / KOKE3 / Cov (box_facts),
with the premises hall / hlat / hslab / hrt of E1ESC.Final.rowTube_four. -/'''}[chart] % (me, box_of(me, name))
    head = '\n'.join('import %s.P%d' % (me, k) for k in range(files)) + ('\n' if old else '\n\n') + about + '''

set_option maxHeartbeats 0

namespace %s

open Set C143ESC.Pack C143ONRA.EscTubeG

theorem len_ns : ns.length = %d := by decide +kernel

theorem hlatN : E1ESC.CovLatN.latOKN LN = true := by
  simp only [E1ESC.CovLatN.latOKN, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨by decide, fun k hk => ?_⟩
  have hk' : k < %d := by rw [← len_ns]; exact hk
  interval_cases k
%s
''' % (me, n, n, each('lat'))
    lat = '''theorem hlat : E1ESC.CovLatE3.latOK2 (E1ESC.PackE3.latD ns wit H 7 ((m3c - h3 : ℤ) / (C143ESC.TM.SC : ℚ))
    ((m3c + h3 : ℤ) / (C143ESC.TM.SC : ℚ))) = true :=
  E1ESC.CovLatN.latOK2_of_latOKN LN hlatN
'''
    limit = lambda x: '(((%s : Int) : Real) / Smale6AllMasses.C143NonReal.FastArithSound.scaleR)' % x
    facts = '''theorem facts :
    (∀ P ∈ E1ESC.PackE3.boxPs ns H, ContG P) ∧
    (∀ P ∈ E1ESC.PackE3.boxPs ns H, E1ESC.GlueE3.KOKE3
      %s
      %s P) ∧
    Cov %s
      %s
      %s
      %s (E1ESC.PackE3.boxPs ns H) :=
  %s m2c h2 m3c h3 ns wit H 7 %s

end %s

#print axioms %s.facts
''' % (*[limit(x) for x in ('m2c - h2', 'm2c + h2') * 2 + ('m3c - h3', 'm3c + h3')], *(('E1ESC.PackE3.box_facts', 'hall hlat hslab hrt') if old else ('E1ESC.PackE3B.box_facts_B', 'hbox hlatN')), me, me)
    if old:
        return head + '''
theorem hall : ∀ n ∈ ns, E1ESC.PackE3.pieceAllE3N n = true := by
  apply C143ESC.Pack.forall_mem_of_getD
  intro i hi
  rw [len_ns] at hi
  interval_cases i
%s

%s
theorem hsr : ∀ n ∈ ns, decide ((C143ESC.Pack.decode n).d.s0 = m2c ∧ (C143ESC.Pack.decode n).d.hs = h2 ∧
    (C143ESC.Pack.decode n).d.rt = H) = true := by
  apply C143ESC.Pack.forall_mem_of_getD (f := fun n => decide ((C143ESC.Pack.decode n).d.s0 = m2c ∧
    (C143ESC.Pack.decode n).d.hs = h2 ∧ (C143ESC.Pack.decode n).d.rt = H))
  intro i hi
  rw [len_ns] at hi
  interval_cases i
%s

theorem hslab : E1ESC.PackE3.slabOK m2c h2 ns = true := by
  unfold E1ESC.PackE3.slabOK
  rw [List.all_eq_true]
  intro n hn
  have h := hsr n hn
  simp only [decide_eq_true_eq] at h ⊢
  exact ⟨h.1, h.2.1⟩

theorem hrt : ns.all (fun n => decide ((decode n).d.rt = H)) = true := by
  rw [List.all_eq_true]
  intro n hn
  have h := hsr n hn
  simp only [decide_eq_true_eq] at h ⊢
  exact h.2.2

''' % (each('ok'), lat, each('hs')) + facts
    test, all_, of = {3: ('E1ESC.PackE3B.pieceBoxOK', 'E1ESC.PackE3.pieceAllE3N', 'E1ESC.PackE3B.of_pieceBoxOK'),
                      31: ('E1ESCA.PackE31.pieceBoxOK31', 'E1ESCA.PackE31.pieceAllE31N', 'E1ESCA.PackE31.of_pieceBoxOK31')}[chart]
    s = head + '''
theorem hbox : ∀ n ∈ ns, %s m2c h2 H n = true := by
  apply C143ESC.Pack.forall_mem_of_getD
  intro i hi
  rw [len_ns] at hi
  interval_cases i
%s

theorem hall : ∀ n ∈ ns, %s n = true := fun n hn => (%s (hbox n hn)).1

%s
theorem hslab : E1ESC.PackE3.slabOK m2c h2 ns = true := by
  unfold E1ESC.PackE3.slabOK
  rw [List.all_eq_true]
  intro n hn
  have h := %s (hbox n hn)
  simp only [decide_eq_true_eq]
  exact ⟨h.2.1, h.2.2.1⟩

theorem hrt : ns.all (fun n => decide ((decode n).d.rt = H)) = true := by
  rw [List.all_eq_true]
  intro n hn
  have h := %s (hbox n hn)
  simp only [decide_eq_true_eq]
  exact h.2.2.2

''' % (test, each('ok'), all_, of, lat, of, of)
    if chart == 31:
        return s + 'end %s\n\n#print axioms %s.hlat\n' % (me, me)
    return s + facts


def file_K(r, me, name, kind):
    """kind: number of the certificate type (2, 4, 5), for 2 also the version of the program (2.1, 2.2); m behind it: with the line maxRecDepth"""
    v, deep = int(kind[0]), kind.endswith('m')
    n, cells = len(r['packed']), 8
    core = Fr(3, 4) * Fr(r['h'], SC)
    found = []
    for d in r['cells']:
        c = {2: kill_choose2, 4: kill_choose4, 5: kill_choose5}[v](dict(rt=d['rt'], C=d['C'], Kc=d['K'], rs=d['rs'], t0=d['t0']), core)
        if c is None:
            raise ArithmeticError('no way for a cell')
        found.append(c)

    def slow(c):                                         # the pieces proved row by row
        if v == 2:
            return None
        if c[0] == 'sqtree':
            return 'sqtree'
        k = c if v == 4 else c[1]
        return ('sgrid2', k[1]) if k[0] == 'sgrid2' else ('sgrid', k[1][1]) if k[0] == 'v3' and k[1][0] == 'sgrid' else None
    heavy = [(j, slow(c)) for j, c in enumerate(found) if slow(c)]
    blocks = (n + cells - 1) // cells
    if v == 2:
        about = ['/-! # %s.K (esc1Eh2, py/emit_boxK_v%s.py): kill certificates of Case-1E escape box %s, chart %s, %d pieces,' % (me, kind[2], name, r['chart'], n),
                 'lattice h = %d / 2^60, core 3/4 h; %d chunks of %d (E1K.KillChunkV2). -/' % (r['h'], blocks, cells)]
    else:
        about = None
    t = ['import %s.L' % me, 'import E1K.' + {2: 'KillChunkV2', 4: 'KillSplitV1', 5: 'BoxKillV5'}[v], '',
         *(about or ['/-! # %s.K (esc1Eh2, py/emit_boxK_%s.py): kill certificates (KillCert%d) of Case-1E escape box %s, chart %s, %d pieces,' % (me, 'v4b' if v == 4 else 'v5', v, name, r['chart'], n),
         'lattice h = %d / 2^60, core 3/4 h; %d chunks of %d; %d %s -/' % (r['h'], blocks, cells, len(heavy),
                                                                         'grid-in-sigma pieces proved row by row (E1K.KillSplitV1).' if v == 4 else 'heavy pieces proved row by row.')]),
         '', 'set_option autoImplicit false', 'set_option Elab.async false', 'set_option maxHeartbeats 0', *(['set_option maxRecDepth 100000'] if deep else []), '', 'namespace ' + me, '']
    if v == 5:
        t += ['open E1ESC.Quad (QT)', 'open E1ESC.Kill (LeafTag FoldRect)', '']
        for j, k in heavy:
            if k == 'sqtree':
                t += ['def kt%d : List (List FoldRect × QT LeafTag) := %s' % (j, rows_lit(found[j][1][3])), '']
    terms = [kc2_lit(c) if v == 2 else kc4_lit(c) if v == 4 else kc5_lit(c, 'kt%d' % j) if c[0] == 'sqtree' else kc5_lit(c) for j, c in enumerate(found)]
    t += ['noncomputable def kcs : List E1ESC.Kill.KillCert%d := [%s]' % (v, ',\n  '.join(terms)), '']
    if heavy:
        t += ['def kex : List ℕ := [%s]' % ', '.join(str(j) for j, _ in heavy), '']
    for j, k in heavy:
        d = '(C143ESC.Pack.decode (ns.getD %d 0)).d' % j
        if k == 'sqtree':
            rc, rho, m, _ = found[j][1]
            L = '%s %s %d' % (fr_lit(rc), fr_lit(rho), m)
            t += ['theorem kqg%d : E1ESC.Kill.sgridGuard %s %s 1 = true := by decide +kernel' % (j, d, L), '']
            for i in range(m):
                t += ['theorem kq%d_%d : E1ESC.Kill.sqRowOK %s %s %d (kt%d.getD %d E1ESC.Kill.row0).1 (kt%d.getD %d E1ESC.Kill.row0).2 = true := by decide +kernel' % (j, i, d, L, i, j, i, j, i), '']
            t += ['theorem kp%d : E1ESC.Kill.killIdxOK5 ns kcs H %d = true := by' % (j, j),
                  '  refine E1ESC.Kill.killIdxOK5_of_sqtree ns kcs H %d %s kt%d (by rfl) (by decide +kernel) kqg%d ?_' % (j, L, j, j)]
            row = 'kq'
        else:
            kind, (rc, rho, m, w) = k
            L = '%s %s %d %d' % (fr_lit(rc), fr_lit(rho), m, w)
            t += ['theorem kpg%d : E1ESC.Kill.sgridGuard %s %s = true := by decide +kernel' % (j, d, L), '']
            for i in range(m):
                t += ['theorem kpr%d_%d : E1ESC.Kill.%sRow %s %s %d = true := by decide +kernel' % (j, i, kind, d, L, i), '']
            t += ['theorem kp%d : E1ESC.Kill.killIdxOK%d ns kcs H %d = true := by' % (j, v, j)]
            if v == 4:
                t += ['  refine E1ESC.Kill.killIdxOK4_of_%s ns kcs H %d %s (by rfl) (by decide +kernel) kpg%d ?_' % (kind, j, L, j)]
            else:
                term = 'E1ESC.Kill.KillCert4.sgrid2 ' + L if kind == 'sgrid2' else 'E1ESC.Kill.KillCert4.v3 (E1ESC.Kill.KillCert3.sgrid %s)' % L
                t += ['  refine E1ESC.Kill.killIdxOK5_of_v4 ns kcs H %d (%s) (by rfl) ?_ (by decide +kernel)' % (j, term), '  refine E1ESC.Kill.%sOK_of_rows _ %s kpg%d ?_' % (kind, L, j)]
            row = 'kpr'
        t += ['  intro i hi', '  interval_cases i'] + ['  · exact %s%d_%d' % (row, j, i) for i in range(m)] + ['']
    simple = v == 2 or v == 4 and not heavy
    for k in range(blocks):
        t += ['theorem kch%d : E1ESC.Kill.killRangeOK%s ns kcs H (%d * %d) %d%s = true := by decide +kernel' % (k, '%db' % v if simple else '%dx' % v, k, cells, cells, '' if simple else ' kex' if heavy else ' []'), '']
    t += ['theorem kcs_len : ns.length ≤ %d * %d := by decide +kernel' % (blocks, cells), '', 'theorem hkc : E1ESC.Kill.killAllOK%d ns kcs H = true := by' % v]
    if simple:
        t += ['  refine E1ESC.Kill.killAllOK%d_of_rangesB ns kcs H %d %d kcs_len ?_' % (v, cells, blocks), '  intro j hj', '  interval_cases j'] + ['  · exact kch%d' % k for k in range(blocks)]
    else:
        t += ['  refine E1ESC.Kill.killAllOK%d_of_rangesX ns kcs H %d %d %s kcs_len ?_ ?_' % (v, cells, blocks, 'kex' if heavy else '[]'), '  · intro j hj', '    interval_cases j']
        t += ['    · exact kch%d' % k for k in range(blocks)] + ['  · intro i hi']
        for j, _ in heavy:
            t += ['    rcases List.mem_cons.mp hi with h | hi', '    · subst h; exact kp%d' % j]
        t += ['    simp at hi']
    return '\n'.join(t + ['', 'end ' + me, '', '#print axioms %s.hkc' % me]) + '\n'


TOP = """open {me}
open L8B.Persist
open Smale6AllMasses.C143NonReal.T0PersistBridge
open Smale6AllMasses.C143NonReal.T0TubeCert
open Smale6AllMasses.C143NonReal.TM2Sound (boxSet fullBoxTube symClose)
open Smale6AllMasses.C143NonReal.FastArithSound (scaleR)
open Smale6AllMasses.C143NonReal.CollarC.TreeG (Four)
"""
FACTS = """/-- the escape set's four tube facts{more}: no hypotheses -/
theorem fourW : Four (boxSet m2c h2 m3c h3) ({tube}) :=
  E1ESC.Kill.{four} m2c h2 m3c h3 ns wit H 7 kcs hall hlat hslab hrt hkc{finite}

/-- escape-set facts (c143tm2h S41 input): no hypotheses -/
theorem escSetFacts : Smale6AllMasses.C143NonReal.TM2Sound.tm2h_EscSetFacts {limits} ({tube}) :=
  E1ESC.{facts} m2c h2 m3c h3 ns wit H 7 kcs hall hlat hslab hrt hkc
"""


def two_facts(chart, kind, more=''):
    four, facts = {2: ('box_four_kill2', 'Final.escSetFacts_kill2'), 5: ('box_four_kill5', 'Kill.escSetFacts_kill5'), 4: ('box_four_kill4E31', 'Kill.escSetFacts31_kill4')}[kind]
    finite = '\n    (E1ESC.BoxE3.hfin_box m2c h2 m3c h3 ns wit H 7 hall hlat hslab hrt)' if chart == 3 else ''
    return FACTS.format(more=more, tube=SET[chart] + LIMITS + ' (E1ESC.PackE3.boxPs ns H)', limits=LIMITS, four=four, facts=facts, finite=finite)


def file_W(r, me, name, kind, note=None):
    """kind: number of the certificate type; note: the line of the published text that names the file of the lattice (without it a shorter one is written)"""
    chart, about = r['chart'], '(esc1E1, emitted by py/e3_emit_W_v1.py from the E047 W template, trees-free)'
    imports = {2: ['E1ESCA.FinalV5'], 4: ['E1K.KillE31V1'], 5: ['E1ESCA.FinalV5', 'E1K.BoxKillV5', 'E1K.FinalKill5V1']}[kind]
    if kind == 5:
        about = '(esc1Eh2, py/tb_emit_v1.py = esc1E1 e3_emit_W4_v1 template with kill v5, trees-free)'
    note = note or 'Box %s (lattice lat3.json, chart %d, h = %d / 2^60, %d pieces), kill v%d.' % (name, chart, r['h'], len(r['packed']), kind)
    return """{imports}

/-!
# {me}.W {about}
{note}
`fourW` (Four of the escape tube) and `escSetFacts` (S41 escape-set facts), both with ZERO hypotheses.
-/

set_option autoImplicit false
set_option Elab.async false

namespace {me}.W

{top}
{facts}
end {me}.W

#print axioms {me}.W.fourW
#print axioms {me}.W.escSetFacts
""".format(imports='\n'.join('import ' + x for x in [me + '.A2', me + '.K'] + imports), me=me, about=about, note=note, top=TOP.format(me=me), facts=two_facts(chart, kind))


def file_F(r, me, name, version, trees, checks, whole):
    """trees, checks: the modules with the trees of the box and with the tests at its corners; whole: False = the last theorem is missing"""
    s0, hs, c3, h3 = r['box']
    boxes = 'C143L1b.%s.boxTrees' % name
    tube = '(fullBoxTube m2c h2 m3c h3 %s ∪ symClose (%s (E1ESC.PackE3.boxPs ns H)))' % (boxes, SET[3] + LIMITS)
    kind, short = ('the Case-1E escape box', '(escTubeE3 .. (boxPs ns H))` with') if version == 1 else ('the Case-1E CHART-3 escape box', 'W_B` (W_B = escTubeE3 .. (boxPs ns H)) with')
    last = """/-- **box certificate of {name}** (c143tm2h S41, hR from LowKitV3); open: Cover1E triple, seam -/
theorem certify (x0 y0 : Real)
    (hcov : C143ONRE.L5.Cover1E_P2 (boxSet m2c h2 m3c h3) {tube} ∧
      C143ONRE.L5.Cover1E_P3 (boxSet m2c h2 m3c h3) {tube} ∧
      C143ONRE.L5.Cover1E_P1 (boxSet m2c h2 m3c h3) {tube})
    (hpB : boxSet m2c h2 m3c h3 (x0, y0))
    (hseam : Smale6AllMasses.C143NonReal.T0BoxStep.SeamComplete x0 y0 {tube}) :
    Smale6AllMasses.C143NonReal.T0BoxStep.BoxCertified {limits} {tube} :=
  E1ESC.Final.certify_escBox_cov m2c h2 m3c h3 {boxes} ns wit H 7 kcs _ x0 y0 hB hall hlat hslab hrt
    hkc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    {checks}.c3a_{name} {checks}.c2c_{name} hcov hpB hseam""" if whole else '-- certify NOT emitted: lowprod1 chk audit: c2c_{name} missing (C2C_FALSE_dot_route); LowKitV3 needs c3a and c2c'
    last = last.format(name=name, tube=tube, limits=LIMITS, boxes=boxes, checks=checks)
    return """import {me}.A2
import {me}.K
import {trees}
import {checks}
import E1ESCA.FinalV5

/-!
# {me}.F (generated by esc1Eh1 py/emit_boxF_v{version}.py): {kind} {name}

Row tube `fullBoxTube B boxTrees ∪ symClose {short} ZERO hypotheses (`rowTube_four`),
the escape set's `Four` (`fourW`) and escape-set facts (`escSetFacts`); `certify` = `BoxCertified` through c143tm2h S41
with `hR` from c143lowprod1 LowKitV3 (open: Cover1E triple for the row tube, the seam point, SeamComplete there).
Trees: {trees} (lowprod1); checks: {checks} (c3a_{name}, c2c_{name}); box Ints m2c {s0} h2 {hs} m3c {c3} h3 {h3}.
-/

set_option autoImplicit false
set_option Elab.async false

namespace {me}.F

{top}
/-- the box's lowprod1 trees are checked with `tm2h_killProd` -/
theorem hB : Smale6AllMasses.C143NonReal.TM2Sound.checkAllSheetTreesX Smale6AllMasses.C143NonReal.TM2Sound.tm2h_killProd
    m2c h2 m3c h3 {boxes} = true :=
  {boxes}_ok

/-- **the row tube of {name}**: no hypotheses -/
theorem rowTube_four : Four (boxSet m2c h2 m3c h3) {tube} :=
  E1ESC.Final.rowTube_four m2c h2 m3c h3 {boxes} ns wit H 7 kcs hB hall hlat hslab hrt hkc

{facts}
{last}

end {me}.F

""".format(me=me, name=name, trees=trees, checks=checks, version=version, kind=kind, short=short, s0=s0, hs=hs, c3=c3, h3=h3, boxes=boxes, tube=tube, last=last, top=TOP.format(me=me),
           facts=two_facts(3, 2, " (`h4T` of c143foldInst1's KitLX links)")) + '\n'.join('#print axioms %s.F.%s' % (me, x) for x in ['hB', 'rowTube_four', 'fourW', 'escSetFacts'] + ['certify'] * whole) + '\n'


def file_unpacked(r, me, name, root, style):
    """root: name of the module; style: for E1ESC.PDX print, none or match, for the files PD of E1K cells a list (0: one list) and, with k behind it, `keys` in parts"""
    whole = lambda v: '(%d : ℤ)' % v if v < 0 else str(v)
    pair = lambda c: '(%s, %s)' % (whole(c[0]), whole(c[1]))
    ratio = lambda x: '((%d : ℤ) : ℚ) / ((%d : ℤ) : ℚ)' % (x.numerator, x.denominator)
    n, own, band = len(r['packed']), root == me + '.PD', style in ('none', 'match')
    cells = ['  { s0 := %s, hs := %s, t0 := %s, rt := %s,\n    C := [%s],\n    Kc := [%s], Yp := [], r := %s, rs := %s, q := 0, NV := 0, NJ := 0, emax := [] }' % (
        whole(d['s0']), whole(d['hs']), pair(d['t0']), whole(d['rt']), ', '.join('[' + ', '.join('[' + ', '.join(pair(c) for c in row) + ']' for row in p) + ']' for p in d['C']),
        ', '.join(whole(k) for k in d['K']), ratio(d['r']), ratio(d['rs'])) for d in r['cells']]
    parts = own and style.endswith('k')
    a_list = int(style.rstrip('k')) if own else 32 if root.startswith('E1ESCR.PD.') else 0
    t = ['import ESC1E7H.SeamE3V2', 'import %s.L' % me] + ['import E1K.KeysChunkV1'] * parts + ['']
    if band:
        t += ['/-! %s (esc1E1h2 py/pdx_b5_emit_v1.py = gbipbnd7h esc/py/m9_pd_emit_v2.py reading the packed pieces from' % root,
              '%s.L; lat3 JSON check: %s): the %d decoded pieces of col-5 band unit %s as literal data for' % (me, style, n, name),
              'ESC1E7H.SeamE3V2.absE3D / ESC1E7H.SeamE31.absE31D (key fields exact, unused fields dummy); `keys` ties them to %s.ns' % me,
              "(one kernel decode per piece); `lenOK` gives ns.length <= ds.length. Added under esc1E1's E1ESC.PDX with esc1E1's leave. -/"]
    else:
        first = '%s (c143onrEsc1 py/oe_pd_emit_v1.py = gbipbnd7h esc/py/m9_pd_emit_v1.py with root E1ESCR, from %s_lat3.json)' % (root, name[:7]) if root.startswith('E1ESCR.PD.') \
            else 'ESC1E7H.PD.%s (gbipbnd7h, generated by esc/py/m9_pd_emit_v1.py from esc1E1 runs/gen3/%s_lat3.json)' % (name, name)
        t += ['/-! %s: the %d decoded' % (first, n), 'pieces of box %s as literal data for ESC1E7H.SeamE3V2.absE3D (key fields exact, unused fields dummy); `keys` ties' % name, 'them to %s.ns (one kernel decode per piece). -/' % me]
    t += ['', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0'] + ['set_option Elab.async false'] * root.startswith('E1ESCR.PD.') + ['', 'namespace ' + root, '', 'open C143ESC.Piece', '']
    word = 'noncomputable def' if band else 'def'
    if a_list:
        lists = [cells[i:i + a_list] for i in range(0, n, a_list)]
        for k, x in enumerate(lists):
            t += ['%s ds%d : List PieceD := [' % (word, k), ',\n'.join(x), ']', '']
        t += ['%s ds : List PieceD := ' % word + ' ++ '.join('ds%d' % k for k in range(len(lists))), '']
    else:
        t += [word + ' ds : List PieceD := [', ',\n'.join(cells), ']', '']
    ns = me + '.ns'
    if parts:
        m = max(1, (n + 15) // 16)
        drop = lambda e, j: '(List.drop 16 ' * j + e + ')' * j
        t += ['theorem klen : decide (ds.length ≤ %s.length) = true := by decide +kernel' % ns, '']
        for j in range(m):
            a, b = drop('ds', j), drop(ns, j)
            if j < m - 1:
                a, b = '(List.take 16 %s)' % a, '(List.take 16 %s)' % b
            t.append('theorem kc%d : E1K.KeysChunk.kAll %s %s = true := by decide +kernel' % (j, a, b))
        proof = 'kc%d' % (m - 1)
        for j in range(m - 2, -1, -1):
            proof = '(E1K.KeysChunk.kAll_of_take_drop 16 %s %s kc%d %s)' % (drop('ds', j), drop(ns, j), j, proof)
        t += ['', 'theorem kAll_ds : E1K.KeysChunk.kAll ds %s = true :=' % ns, '  ' + proof, '', 'theorem keys : ESC1E7H.SeamE3V2.keysOK %s ds = true := E1K.KeysChunk.keysOK_of_kAll _ _ klen kAll_ds' % ns]
    else:
        t.append('theorem keys : ESC1E7H.SeamE3V2.keysOK %s ds = true := by decide +kernel' % ns)
    if band:
        t += ['', 'theorem lenOK : %s.length ≤ ds.length := by decide +kernel' % ns]
    t += ['', 'end ' + root, '']
    if root.startswith('E1ESC.PDX.'):
        t += ['#print axioms %s.%s' % (root, x) for x in ['keys'] + ['lenOK'] * band] + ['']
    return '\n'.join(t)


def file_SA(r, me, name, point, boxes):
    chart, (a, b) = r['chart'], point
    m2, m3 = '(((%d : Int) : Real) / scaleR)' % a, '(((%d : Int) : Real) / scaleR)' % b
    lib, sound, absorb = {3: ('E1K.SeedAbsV1', 'E1K.SeedAbs.habsSeedE3', 'ESC1E7H.SeamE3V2.absE3D'), 31: ('E1K.SeedAbsE31V1', 'E1K.SeedAbs31.habsSeedE31', 'ESC1E7H.SeamE31.absE31D')}[chart]
    limits = ' '.join('(((%s.%s %s %s.%s : Int) : Real) / scaleR)' % (me, x, s, me, y) for x, s, y in (('m2c', '-', 'h2'), ('m2c', '+', 'h2'), ('m3c', '-', 'h3'), ('m3c', '+', 'h3')))
    t = ['import ' + lib, 'import %s.PD' % me, 'import %s.W' % me, '',
         '/-! # %s.SA (esc1Eh2, py/%s.py): SGENERIC IN absorber of the whole-box chart-%d escape tube of %s at the band seed' % (me, 'tb_seedabs_v1' if chart == 3 else 'tb_seedabs31_v1', chart, name),
         "(%d, %d) / 2^60 for c143band1 (C143BAND1.KitV31.hLV_absorbS): `T` is literally the set of `%s.W.fourW`; `abSeed` = gbipbnd7h's" % (a, b, me),
         '`%s 3` on the literal pieces `PD.ds`; `habsSeed` = `%s`; `seed_ok<k>`: the PX leaf z-boxes at the' % (absorb, sound), 'seed are absorbed (decide +kernel). Standard axioms only. -/',
         '', 'set_option autoImplicit false', 'set_option maxHeartbeats 0', 'set_option maxRecDepth 100000', '',
         'namespace %s.SA' % me, '', 'open Smale6AllMasses.C143NonReal.FastCheckV2 Smale6AllMasses.C143NonReal.FastArithSound',
         'open Smale6AllMasses.C143NonReal.T0PersistBridge (P_F6 S_F6)', 'open L8B.Persist (IsZero2 satV2)', 'open Smale6AllMasses.C143NonReal.TM2Sound (boxSet)',
         'open Smale6AllMasses.C143NonReal.CollarC.TreeG (Four)', '', 'def a2c : Int := %d' % a, 'def a3c : Int := %d' % b, '',
         '/-- the set of `%s.W.fourW` (the whole-box chart-%d escape tube) -/' % (me, chart), 'abbrev T : Set ((Real × Real) × (Fin 6 -> Complex)) :=',
         '  %s%s (E1ESC.PackE3.boxPs %s.ns %s.H)' % (SET[chart], limits, me, me), '', 'theorem four : Four (boxSet %s.m2c %s.h2 %s.m3c %s.h3) T := %s.W.fourW' % (me, me, me, me, me), '',
         '/-- the absorb predicate at the seed -/', 'def abSeed : Vec6CIv -> Bool := %s 3 %s.PD.ds %s.H %d %d' % (absorb, me, me, a, b), '',
         '/-- **IN soundness at the seed** (SGENERIC habsK shape, conclusion `T`) -/', 'theorem habsSeed : forall w : Vec6CIv, abSeed w = true -> forall u : Fin 6 -> Complex, vec6Mem w u ->',
         '    IsZero2 P_F6 (Complex.ofReal %s) (Complex.ofReal %s) u ->' % (m2, m3), '    (satV2 S_F6 (Complex.ofReal %s) (Complex.ofReal %s) u = 0 -> False) -> T ((%s, %s), u) :=' % (m2, m3, m2, m3),
         '  %s 3 %s.ns %s.PD.ds %s.PD.keys %s.H %s.m2c %s.h2 %s.m3c %s.h3 %d %d' % (sound, *[me] * 8, a, b), '    (by decide) (by decide) (by decide) (by decide)', '']
    for k, (tree, z) in enumerate(boxes):
        z = ', '.join('⟨⟨%d, %d⟩, ⟨%d, %d⟩⟩' % tuple(z[4 * i:4 * i + 4]) for i in range(6))
        t += ['/-- PX tree %s leaf z-box at the seed -/' % tree, 'def Z%d : Vec6CIv := ⟨%s⟩' % (k, z), 'theorem seed_ok%d : abSeed Z%d = true := by decide +kernel' % (k, k), '']
    return '\n'.join(t + ['end %s.SA' % me, ''] + ['#print axioms %s.SA.%s' % (me, x) for x in ['habsSeed', 'four'] + ['seed_ok%d' % k for k in range(len(boxes))]]) + '\n'


def writers(f, r=None, note=None):
    """f: a line of the table (words by the names of the columns), r: its lattice; name of the module -> the function that writes its text"""
    me, name, n, a, old = f['lattice'], f['lattice'].split('.')[2], int(f['cells']), int(f['a file']), f['older'] == '1'
    parts = [range(i, min(n, i + a)) for i in range(0, n, a)]
    w = {me + '.L': lambda: file_L(r, me, name, old), me + '.A2': lambda: file_A2(r, me, name, len(parts), old), me + '.K': lambda: file_K(r, me, name, f['K'])}
    w.update({'%s.P%d' % (me, k): lambda c=c: file_P(r, me, c, old) for k, c in enumerate(parts)})
    if old:
        w[me + '.S'] = lambda: file_S(r, me, name)
    if f['F'] == '-':
        w[me + '.W'] = lambda: file_W(r, me, name, int(f['K'][0]), note)
    elif f['F'] != 'none':
        v, trees, checks, whole = f['F'].split(' ')
        w[me + '.F'] = lambda: file_F(r, me, name, int(v), trees, checks, whole == '1')
    for x in f['unpacked'].split(' ') if f['unpacked'] != '-' else []:
        root, style = x.split('=')
        root = me + '.PD' if root == 'PD' else root + '.' + name
        w[root] = lambda root=root, style=style: file_unpacked(r, me, name, root, style)
    if f['point'] != '-':
        boxes = [(z.split(' ')[0], [int(v) for v in z.split(' ')[1:]]) for z in (f['boxes'].split('|') if f['boxes'] != '-' else [])]
        w[me + '.SA'] = lambda: file_SA(r, me, name, tuple(int(v) for v in f['point'].split(' ')), boxes)
    return w
