"""texts.py: the Lean files of one lattice in chart 39.

    L     the packed cells, the table of neighbours, the box                   Q<k>  the test of one cell and of its neighbours
    A3    all cells pass, the lattice is closed                                K     over the core of each cell a point is alone, or there is one fold
    F3    from A3 and K: the four facts about the set of the lattice, over the image of the box in the two masses"""
from fractions import Fraction as Fr

from exclude import SC, fr_lit, kc2_lit, kc4_lit, kc5_lit, kill_choose2, kill_choose4, kill_choose5, rows_lit

LOW2, HIGH2 = '(((m2c - h2 : Int) : Real) / scaleR)', '(((m2c + h2 : Int) : Real) / scaleR)'
LOW3, HIGH3 = '(((m3c - h3 : Int) : Real) / scaleR)', '(((m3c + h3 : Int) : Real) / scaleR)'
LIMITS = ' '.join((LOW2, HIGH2, LOW3, HIGH3))
FORM = {39: ('39', 's', 't'), 40: ('39T', 't', 's')}     # ending of the library's names, the parameter with a slab, the one that is an unknown


def file_L(r, me, name, version):
    ns, (s0, hs, c3, h3), (T, a, b) = ['0x%x' % n for n in r['packed']], r['box'], FORM[r['chart']]
    t = ['import E39ESC.PackE39V1' if T == '39' else 'import E39ESC.KillE39TV1', '',
         '/-! # %s.L (c146efg1, e39/e39_emit_box_v%s.py): chart-39 A-fold escape box %s, %d packed pieces (lattice h = %d / 2^60,' % (me, version, name, len(ns), r['h']),
         '%s slab m2c %d +- %d, %s range (%d -+ %d) / 2^60). -/' % (a, s0, hs, b, c3, h3) if T != '39' else '%s-slab m2c %d +- %d, %s range (%d -+ %d) / 2^60). -/' % (a, s0, hs, b, c3, h3),
         '', 'set_option maxHeartbeats 0', 'set_option maxRecDepth 100000', '', 'namespace ' + me, '']
    groups = [ns[i:i + 16] for i in range(0, len(ns), 16)]
    for k, g in enumerate(groups):
        t += ['def ns%d : List ℕ := [%s]' % (k, ',\n  '.join(g)), '']
    t += ['def ns : List ℕ := ' + ' ++ '.join('ns%d' % k for k in range(len(groups))), '']
    rows = ('[' + ', '.join('none' if e is None else 'some %d' % e for e in w) + ']' for w in r['table'])
    t += ['def wit : List (List (Option ℕ)) := [%s]' % ',\n  '.join(rows), '']
    t += ['def %s : ℤ := %d' % x for x in (('m2c', s0), ('h2', hs), ('m3c', c3), ('h3', h3), ('H', r['h']))]
    t += ['', 'def LN : E1ESC.CovLatN.LatN := ⟨H, ns, wit, 7, ((m3c - h3 : ℤ) / (C143ESC.TM.SC : ℚ)), ((m3c + h3 : ℤ) / (C143ESC.TM.SC : ℚ))⟩', '', 'end ' + me]
    return '\n'.join(t) + '\n'


def file_Q(r, me, k):
    T, bottom = FORM[r['chart']][0], r['box'][0] == r['box'][1]
    more = """theorem xi%d : decide (H ≤ (decode (ns.getD %d 0)).d.t0.1) = true := by decide +kernel

""" % (k, k) if bottom else ''
    return """import %s.L

set_option maxHeartbeats 0
set_option Elab.async false

namespace %s
%s
theorem ok%d : E39ESC.Pack%s.pieceBoxOK%s m2c h2 H (ns.getD %d 0) = true := by decide +kernel

theorem lat%d : E1ESC.CovLatN.pieceLatOKN LN %d = true := by decide +kernel

%send %s
""" % (me, me, '\nopen C143ESC.Pack\n' if bottom else '', k, T, T, k, k, k, more, me)


def file_A3(r, me, name, version):
    n, T = len(r['packed']), FORM[r['chart']][0]
    each = lambda x: '\n'.join('  · exact %s%d' % (x, k) for k in range(n))
    more = """
theorem hxi : E39ESC.Kill39T.xiOK ns H = true := by
  unfold E39ESC.Kill39T.xiOK
  rw [List.all_eq_true]
  apply C143ESC.Pack.forall_mem_of_getD
  intro i hi
  rw [len_ns] at hi
  interval_cases i
%s""" % each('xi') if r['box'][0] == r['box'][1] else ''
    return '\n'.join('import %s.Q%d' % (me, k) for k in range(n)) + """

/-! # %s.A3 (c146efg1, e39/e39_emit_box_v%s.py): assembly premises of the chart-39 escape box %s for the box_four kill:
hlatN (lattice) and hbox (every piece passes the per-piece check on the slab). -/

set_option maxHeartbeats 0

namespace %s

open Set C143ESC.Pack

theorem len_ns : ns.length = %d := by decide +kernel

theorem hlatN : E1ESC.CovLatN.latOKN LN = true := by
  simp only [E1ESC.CovLatN.latOKN, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨by decide, fun k hk => ?_⟩
  have hk' : k < %d := by rw [← len_ns]; exact hk
  interval_cases k
%s

theorem hbox : ∀ n ∈ ns, E39ESC.Pack%s.pieceBoxOK%s m2c h2 H n = true := by
  apply C143ESC.Pack.forall_mem_of_getD
  intro i hi
  rw [len_ns] at hi
  interval_cases i
%s
%s

end %s

#print axioms %s.hbox
#print axioms %s.hlatN
""" % (me, version, name, me, n, n, each('lat'), T, T, each('ok'), more, me, me, me)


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
        about = ['/-! # %s.K (esc1Eh2, py/emit_boxK_v%s.py): kill certificates of Case-1E escape box %s, chart %s, %d pieces,' % (me, kind[2], name, 39, n),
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


def file_F3(r, me, name, version):
    (s0, hs, c3, h3), (T, a, b) = r['box'], FORM[r['chart']]
    chain = "dldLean1h2h1's (s, t) chain (s slab, t range)" if T == '39' else "dldLean1h2h1's slab-t corner chain 39T (t slab, s range)"
    lib, closed = ('E39ESC.KillE39V1', 'E39ESC.Kill39.massBox39_closed') if T == '39' else ('E39R.Wrap39TV1', 'E39R.Wrap39T.massBox39T_closedI')
    return """import {me}.A3
import {me}.K
import {lib}

/-! # {me}.F3 (c146efg1, e39/e39_emit_boxF_v{version}.py): chart-39 eps- A-fold escape box {name} of the K45 zone, {chain}.
`fourW`: the escape set's four tube facts over the mass image of the chart box, with ZERO hypotheses; `closedB`: that mass box
is closed. Box Ints m2c {s0} h2 {hs} ({a} slab) m3c {c3} h3 {h3} ({b} range) (2^-60), {n} pieces, lattice h = {h} / 2^60, NS 7. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0

namespace {me}.F3

open {me}
open Smale6AllMasses.C143NonReal.FastArithSound (scaleR)
open Smale6AllMasses.C143NonReal.CollarC.TreeG (Four)
open E39ESC.EscH E39ESC.Inst{T}

theorem hax : (0 : ℤ) < m2c - h2 := by decide

theorem hay : (0 : ℤ) < m3c - h3 := by decide

/-- **the escape set of box {name}**: four tube facts over the mass box, no hypotheses -/
theorem fourW : Four (massBox chart{T} mass{T} {limits})
    (massTube chart{T} mass{T} {limits} (E1ESC.PackE3.boxPs ns H)) :=
  E39ESC.Kill{T}.box_four{T}_kill m2c h2 m3c h3 ns wit H 7 kcs hax hay hbox hlatN hkc

/-- the mass box is closed -/
theorem closedB : IsClosed (massBox chart{T} mass{T} {limits}) :=
  {closed} m2c h2 m3c h3 hax hay

end {me}.F3

#print axioms {me}.F3.fourW
#print axioms {me}.F3.closedB
""".format(me=me, name=name, version=version, lib=lib, closed=closed, chain=chain, T=T, a=a, b=b, s0=s0, hs=hs, c3=c3, h3=h3, n=len(r['packed']), h=r['h'], limits=LIMITS)


def file_bottom(r, me, name, version):
    """F3 for the box whose range of t begins at 0"""
    s0, hs, c3, h3 = r['box']
    box = 'massBox chart39T mass39T 0 (((m2c + h2 : Int) : Real) / scaleR) (((m3c - h3 : Int) : Real) / scaleR) (((m3c + h3 : Int) : Real) / scaleR)'
    tube = box.replace('massBox', 'massTube') + ' (E1ESC.PackE3.boxPs ns H)'
    return """import {me}.A3
import {me}.K
import E39R.Wrap39TV1

/-! # {me}.F3 (c146efg1, e39/e39_emit_boxF_v{version}.py): chart-39 eps- A-fold escape box {name} of the K45 zone, dldLean1h2h1's slab-t corner chain 39T, BOTTOM box (t slab from 0, s range).
`fourW`: the escape set's four tube facts over the mass image of the chart box, with ZERO hypotheses; `closedB`: that mass box
is closed; `bottomM`: c143onrDL1's bottom member. Box Ints m2c {s0} h2 {hs} (t slab) m3c {c3} h3 {h3} (s range) (2^-60), {n} pieces, lattice h = {h} / 2^60, NS 7. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0

namespace {me}.F3

open {me}
open Smale6AllMasses.C143NonReal.FastArithSound (scaleR)
open Smale6AllMasses.C143NonReal.CollarC.TreeG (Four)
open E39ESC.EscH E39ESC.Inst39T

theorem h0 : m2c - h2 = 0 := by decide

theorem hh2 : (0 : ℤ) ≤ h2 := by decide

theorem hay : (0 : ℤ) < m3c - h3 := by decide

theorem hh3 : (0 : ℤ) ≤ h3 := by decide

theorem hH : (0 : ℤ) < H := by decide

/-- **the escape set of the bottom box {name}** (t slab [0, (m2c + h2) / 2^60], the point (0, 0) added): four tube facts, no hypotheses -/
theorem fourW : Four ({box} ∪ {{((0 : ℝ), (0 : ℝ))}}) ({tube}) :=
  E39ESC.Kill39T.box_four39T0_kill m2c h2 m3c h3 ns wit H 7 kcs h0 hay hH hbox hlatN hkc hxi

/-- the bottom mass box with (0, 0) is closed -/
theorem closedB : IsClosed ({box} ∪ {{((0 : ℝ), (0 : ℝ))}}) :=
  E39R.Wrap39T.massBox39T0_closedI m2c h2 m3c h3 h0 hh2 hay hh3

/-- c143onrDL1's bottom member: the box cut at `ay' <= m3` is closed and carries the four tube facts -/
theorem bottomM (ay' : ℝ) (hay'0 : 0 < ay') :
    IsClosed ({box} ∩ {{p : ℝ × ℝ | ay' ≤ p.2}}) ∧
      Four ({box} ∩ {{p : ℝ × ℝ | ay' ≤ p.2}})
        {{q | {tube} q ∧ q.1 ∈ {box} ∩ {{p : ℝ × ℝ | ay' ≤ p.2}}}} :=
  E39ESC.Kill39T.bottom_member m2c h2 m3c h3 ns wit H 7 kcs h0 hay hh3 hh2 hH hbox hlatN hkc hxi ay' hay'0

end {me}.F3

#print axioms {me}.F3.fourW
#print axioms {me}.F3.closedB
#print axioms {me}.F3.bottomM
""".format(me=me, name=name, version=version, s0=s0, hs=hs, c3=c3, h3=h3, n=len(r['packed']), h=r['h'], box=box, tube=tube)


def writers(f, r=None, note=None):
    """f: a line of the table (words by the names of the columns), r: its lattice; name of the module -> the function that writes its text"""
    me, name = f['lattice'], f['lattice'].split('.')[2]
    w = {me + '.L': lambda: file_L(r, me, name, f['L']), me + '.A3': lambda: file_A3(r, me, name, f['A3']), me + '.K': lambda: file_K(r, me, name, f['K']), me + '.F3': lambda: (file_bottom if r['box'][0] == r['box'][1] else file_F3)(r, me, name, f['F3'])}
    w.update({'%s.Q%d' % (me, k): lambda k=k: file_Q(r, me, k) for k in range(int(f['cells']))})
    return w
