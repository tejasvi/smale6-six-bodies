"""texts.py: the files T (a certificate), U (larger radii in which the solution is the only one) and P (pairs of boxes that touch) as Lean texts."""
import math
from fractions import Fraction as Fr
from equations import SC, lean

NS = 'C147DBE1'
OPTIONS = '\nset_option autoImplicit false\nset_option maxRecDepth 100000\n'
OPEN = 'open HA1.GK HA1.GK.TM2 L8B.F1.Iv NKTube NKTube.DC10 GBC127A1.TP C147DBE1\n'
PER_FILE = 22                                 # pairs in a file P


def real(x):
    x = Fr(x)
    return '(%d : ℝ)' % x.numerator if x.denominator == 1 else '((%d : ℝ) / %d)' % (x.numerator, x.denominator)


def ints(v):
    if isinstance(v, int):
        return '(%d)' % v
    return '[' + ', '.join(ints(x) for x in v) + ']'


def corners(b):
    return ' '.join(real(x) for s in b for x in s)


def q_bounds(box):
    """bounds of q = w^3 over the box"""
    (a1, b1), (a2, b2), (a3, b3) = box
    return max(1 / b3 - 1, a1 / (b2 * b3 * b3) - 1), b1 / (a2 * a3 * a3) - 1


def which(q, box):
    return 'le_max_of_le_left (by norm_num)' if q == 1 / box[2][1] - 1 else 'le_max_of_le_right (by norm_num)'


def turn(D):
    """the power of i that turns A nearest to the positive axis"""
    A = complex(D['cR'][4], D['cI'][4]) / SC
    return A, max(range(4), key=lambda k: ((1j) ** k * A).real)


def file_T(sheet, i, box, D, aM, maker):
    """aM / 2^80 is the lower bound of |A| that is proved with the certificate"""
    mod = '%s.L%s.T%04d' % (NS, sheet, i)
    A, k = turn(D)
    qL, qH = q_bounds(box)
    pc, h = D['pc'], D['h']
    low = 'Or.inl (by norm_num [hpc0, hh0])' if pc[0] - h[0] <= 0 else 'Or.inr (by norm_num [hpc0, hh0, SC])'
    L = ['import C147DBE1.KillV1\nimport C147DBE1.BoxV1\n' + OPTIONS,
         '/-! # %s (%s): END leaf %d of %s, box (irho1, ir, s) = %s, centre A ~ %.5f%+.5fi, escape k %d -/\n' % (
             mod, maker, i, sheet, [[str(a), str(b)] for a, b in box], A.real, A.imag, k),
         'namespace %s\n\n%s' % (mod, OPEN)]
    for n, v in (('pcL', pc), ('hL', h), ('cRL', D['cR']), ('cIL', D['cI']), ('rRL', D['rR']), ('rIL', D['rI'])):
        L.append('noncomputable def %s : List Int := %s' % (n, ints(v)))
    L += ['noncomputable def VL : List (List Int) := %s' % ints(D['V']),
          'noncomputable def YL : List (List Int) := %s' % ints(D['Y']),
          'noncomputable def Y1L : List (List (List Int)) := %s' % ints(D['Y1']),
          'noncomputable def QL : List CE := [%s]' % ', '.join('(%s)' % lean(x) for x in D['Q']),
          'noncomputable def Q : Nat → CE := fun j => QL.getD j (.cst 0 0)\n',
          'noncomputable def D : KDataT where\n  k := 3\n  n := 10\n  F := FS Q\n  pc := fun t => pcL.getD t 0\n  h := fun t => hL.getD t 0\n'
          '  cR := fun j => cRL.getD j 0\n  cI := fun j => cIL.getD j 0\n  V := fun a t => (VL.getD a []).getD t 0\n'
          '  rR := fun j => rRL.getD j 0\n  rI := fun j => rIL.getD j 0\n  Y := fun a c => (YL.getD a []).getD c 0\n'
          '  Y1 := fun t a c => ((Y1L.getD t []).getD a []).getD c 0\n',
          'theorem D_ok : D.kcheckT = true := by decide +kernel\n',
          'theorem D_hQ : ∀ j < 10, (Q j).vb 3 = true := by decide +kernel\n',
          'theorem D_esc : C147LB.posTc D (holdS Q (cAk %d %d)) = true := by decide +kernel\n' % (k, aM),
          'theorem D_hA : C147LB.posTc D (holdS Q holdA) = true := by decide +kernel\n',
          'theorem D_hB : C147LB.posTc D (holdS Q holdB) = true := by decide +kernel\n',
          'theorem D_hC : C147LB.posTc D (holdS Q holdC) = true := by decide +kernel\n',
          '\n'.join('theorem hpc%d : D.toKDataA.pc %d = %d := rfl' % (t, t, pc[t]) for t in range(3)),
          '\n'.join('theorem hh%d : D.toKDataA.h %d = %d := rfl' % (t, t, h[t]) for t in range(3)) + '\n',
          '/-- the leaf mass polytope -/\nnoncomputable def M : Set (Fin 3 → ℝ) := MBox %s\n' % corners(box),
          '/-- the escape constant `aM / SC` -/\nnoncomputable def Amin : ℝ := (((%d : Int) : ℝ)) / ((SC : Int) : ℝ)\n' % aM,
          'theorem M_pos : ∀ ρ ∈ M, ∀ t, 0 < ρ t := fun _ hρ => MBox_pos (by norm_num) (by norm_num) hρ\n',
          'theorem hMq : ∀ ρ ∈ M, qOK D.k D.h (qD D.toKDataA ρ) :=\n'
          '  params_ok D.toKDataA %s %s %s (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)\n'
          '    (%s) (by norm_num) (by norm_num) (%s) (by norm_num [hpc0, hh0])\n'
          '    (by norm_num [hpc0, hh0, SC]) (by norm_num [hpc1, hh1, SC]) (by norm_num [hpc1, hh1, SC])\n'
          '    (by norm_num [hpc2, hh2, SC]) (by norm_num [hpc2, hh2, SC])\n' % (corners(box), real(qL), real(qH), which(qL, box), low),
          'theorem Amin_pos : 0 < Amin := by unfold Amin; exact div_pos (by norm_num) SC_pos\n',
          '/-- **TubeFacts of the leaf** -/\ntheorem leaf_facts : TubeFacts (tubeE D.toKDataA Q M Amin) M :=\n'
          '  tubeFactsE D Q rfl rfl (fun _ _ => rfl) D_hQ D_ok M (isClosed_MBox _ _ _ _ _ _) M_pos hMq Amin Amin_pos\n'
          '    (hAin_of_posTc D Q rfl rfl D_hQ D_ok %d %d D_esc M hMq)\n' % (k, aM),
          '/-- **triangle HOLD at the zeros of the leaf** -/\ntheorem leaf_kill : ∀ x ∈ tubeE D.toKDataA Q M Amin, Z10 x.1 x.2 → TriHoldQ x :=\n'
          '  triHold_of_posTc D Q rfl rfl D_hQ D_ok D_hA D_hB D_hC M M_pos hMq Amin Amin_pos\n',
          'end %s\n\n#print axioms %s.leaf_facts\n#print axioms %s.leaf_kill\n' % (mod, mod, mod)]
    return '\n'.join(L)


def file_U(sheet, i, D, kap, aM, maker):
    T, mod = '%s.L%s.T%04d' % (NS, sheet, i), '%s.L%s.U%04d' % (NS, sheet, i)
    r = [int(kap * v) + 1 for v in D['rR'] + D['rI']]
    return '\n'.join([
        'import %s\nimport C147DBE1.GlueV1\n' % T + OPTIONS,
        '/-! # %s (%s): uniqueness radii (kap %s) and the LeafOK bundle of END leaf %d of sheet %s -/\n' % (mod, maker, kap, i, sheet),
        'namespace %s\n\n%s' % (mod, OPEN),
        'noncomputable def rRUL : List Int := %s' % ints(r[:10]),
        'noncomputable def rIUL : List Int := %s' % ints(r[10:]),
        'noncomputable def rRU : Nat → Int := fun j => rRUL.getD j 0',
        'noncomputable def rIU : Nat → Int := fun j => rIUL.getD j 0\n',
        'theorem U_ok : (withR TT.D rRU rIU).kcheckU = true := by decide +kernel\n'.replace('TT', T),
        'theorem U_r : ∀ j < 10, TT.D.rR j ≤ rRU j ∧ TT.D.rI j ≤ rIU j := by decide +kernel\n'.replace('TT', T),
        ('theorem leaf_ok : LeafOK TT.D TT.Q TT.M TT.Amin :=\n  ⟨rfl, rfl, fun _ _ => rfl, TT.D_hQ, TT.D_ok, TT.M_pos, TT.hMq, TT.Amin_pos,\n'
         '    hAin_of_posTc TT.D TT.Q rfl rfl TT.D_hQ TT.D_ok %d %d TT.D_esc TT.M TT.hMq⟩\n' % (turn(D)[1], aM)).replace('TT', T),
        'end %s\n\n#print axioms %s.U_ok\n#print axioms %s.leaf_ok\n' % (mod, mod, mod)])


# ---------------------------------------------------------------- pairs
def common(A, B):
    """the common part of two boxes and which of them gives each bound; None if they do not meet at a point with rho2 >= rho3 >= rho1 .."""
    box = [(max(A[t][0], B[t][0]), min(A[t][1], B[t][1])) for t in range(3)]
    if any(a > b for a, b in box) or box[2][0] * box[1][0] > box[0][1]:
        return None
    return box, [A[t][0] >= B[t][0] for t in range(3)], [A[t][1] <= B[t][1] for t in range(3)]


def around(box):
    """centre and half widths, whole numbers, of a box of w, rho1, rho2 that holds the given box"""
    (a1, b1), (a2, b2), (a3, b3) = box
    qL, qH = q_bounds(box)
    lo = [float(qL) ** (1 / 3) if qL > 0 else 0.0, float(1 / b1), float(1 / (b2 * b3))]
    hi = [float(qH) ** (1 / 3), float(1 / a1), float(1 / (a2 * a3))]
    for g in range(40):
        pc = [int(round((lo[t] + hi[t]) / 2 * SC)) for t in range(3)]
        h = [int(math.ceil((hi[t] - lo[t]) / 2 * SC * (1 + 1e-9 * 4 ** g))) + 4 * 4 ** g for t in range(3)]
        l, u = [Fr(pc[t] - h[t], SC) for t in range(3)], [Fr(pc[t] + h[t], SC) for t in range(3)]
        if ((l[0] <= 0 or l[0] ** 3 <= qL) and u[0] >= 0 and qH <= u[0] ** 3 and l[1] <= 1 / b1 and 1 / a1 <= u[1]
                and l[2] <= 1 / (b2 * b3) and 1 / (a2 * a3) <= u[2]):
            return pc, h
    raise ArithmeticError('no box')


def file_P(sheet, c, pairs, boxes, maker):
    """pairs: (x, y): the tube of x lies in the larger tube of y over the common part of their boxes"""
    mod = '%s.L%s.P%02d' % (NS, sheet, c)
    T, U = ['%s.L%s.%s%%04d' % (NS, sheet, k) for k in 'TU']
    L = [''.join('import %s\n' % (U % i) for i in sorted({i for p in pairs for i in p})) + OPTIONS,
         '/-! # %s (%s): gluing of %d touching END leaf pairs of sheet %s (existence box of x inside the uniqueness box of y) -/\n' % (mod, maker, len(pairs), sheet),
         'namespace %s\n\n%s' % (mod, OPEN)]
    for x, y in pairs:
        a, b = min(x, y), max(x, y)
        g, X, Y, UX, UY = 'G%03d_%03d' % (x, y), T % x, T % y, U % x, U % y
        box, low, high = common(boxes[a], boxes[b])
        pc, h = around(box)
        qL, qH = q_bounds(box)
        wlo = ('Or.inl (by norm_num [%s_pc0, %s_h0])' if pc[0] - h[0] <= 0 else 'Or.inr (by norm_num [%s_pc0, %s_h0, SC])') % (g, g)
        L.append('noncomputable def %s : KDataT where\n  k := 3\n  n := 10\n  F := GapCE %s.D.toKDataA %s.D.toKDataA %s.Q %s.Q\n'
                 '  pc := fun t => %s.getD t 0\n  h := fun t => %s.getD t 0\n  cR := fun _ => 0\n  cI := fun _ => 0\n  V := fun _ _ => 0\n'
                 '  rR := fun _ => 1\n  rI := fun _ => 1\n  Y := fun _ _ => 0\n  Y1 := fun _ _ _ => 0\n' % (g, X, Y, X, Y, ints(pc), ints(h)))
        L.append('theorem %s_ok : gapOK %s %s.D.rR %s.D.rI %s.rRU %s.rIU = true := by decide +kernel\n' % (g, g, X, X, UY, UY))
        L.append('\n'.join('theorem %s_pc%d : %s.toKDataA.pc %d = %d := rfl' % (g, t, g, t, pc[t]) for t in range(3)))
        L.append('\n'.join('theorem %s_h%d : %s.toKDataA.h %d = %d := rfl' % (g, t, g, t, h[t]) for t in range(3)) + '\n')
        L.append(('theorem GG_q : ∀ ρ ∈ MBox BOX, qOK GG.k GG.h (qD GG.toKDataA ρ) :=\n'
                  '  params_ok GG.toKDataA BOX %s %s (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)\n'
                  '    (%s) (by norm_num) (by norm_num) (%s) (by norm_num [GG_pc0, GG_h0])\n'
                  '    (by norm_num [GG_pc0, GG_h0, SC]) (by norm_num [GG_pc1, GG_h1, SC]) (by norm_num [GG_pc1, GG_h1, SC])\n'
                  '    (by norm_num [GG_pc2, GG_h2, SC]) (by norm_num [GG_pc2, GG_h2, SC])\n' % (real(qL), real(qH), which(qL, box), wlo))
                 .replace('GG', g).replace('BOX', corners(box)))

        def of(first):                        # the hypothesis about x is hA, the one about y is hB
            return 'hA' if (a if first else b) == x else 'hB'
        inside = '⟨%s.1, %s.2.1, %s.2.2.1, %s.2.2.2.1, %s.2.2.2.2.1, %s.2.2.2.2.2.1, hA.2.2.2.2.2.2⟩' % (
            of(high[0]), of(low[0]), of(low[1]), of(high[1]), of(high[2]), of(low[2]))
        L.append(('/-- **leaves %d and %d hold the same zero at every common mass point** -/\ntheorem %s :\n' % (x, y, g.replace('G', 'P', 1))
                  + '    (∀ ρ u, Z10 ρ u → ρ ∈ X#.M → ρ ∈ Y#.M → (ρ, u) ∈ tubeE X#.D.toKDataA X#.Q X#.M X#.Amin →\n'
                  '      (ρ, u) ∈ tubeE Y#.D.toKDataA Y#.Q Y#.M Y#.Amin) ∧\n'
                  '    (∀ ρ u, Z10 ρ u → ρ ∈ X#.M → ρ ∈ Y#.M → (ρ, u) ∈ tubeE Y#.D.toKDataA Y#.Q Y#.M Y#.Amin →\n'
                  '      (ρ, u) ∈ tubeE X#.D.toKDataA X#.Q X#.M X#.Amin) :=\n'
                  '  glue_pair X#.D Y#.D X#.Q Y#.Q X#.M Y#.M X#.Amin Y#.Amin UX.leaf_ok UY.leaf_ok UY.rRU UY.rIU UY.U_r UY.U_ok\n'
                  '    (fun ρ hA hB => gap_of_check X#.D Y#.D GG X#.Q Y#.Q rfl rfl rfl X#.D_hQ Y#.D_hQ (fun _ _ => rfl) UY.rRU UY.rIU\n'
                  '      GG_ok _ GG_q ρ %s)\n' % inside).replace('X#', X).replace('Y#', Y).replace('UX', UX).replace('UY', UY).replace('GG', g))
    L.append('end %s\n\n%s' % (mod, ''.join('#print axioms %s.P%03d_%03d\n' % ((mod,) + p) for p in pairs)))
    return '\n'.join(L)
