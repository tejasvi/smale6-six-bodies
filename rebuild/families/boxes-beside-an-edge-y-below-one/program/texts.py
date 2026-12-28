# texts.py: the fifteen files of a box that need no calculation, and the opening lines of the data file
# forms: X and Y (the sides of the box in the ratio 1 or a power of 2, polynomials of degree 6), S (sides in any ratio, degree 8); a box is the list K, tau, h, t, ht of decimal numbers
import math
from fractions import Fraction

P, ROOT3 = 128, math.isqrt(3 << 254)                                          # sqrt(3) / 2 in units of 2^-128, rounded down
XY = 'Smale6AllMasses.C41Case1EndXYV1'
IMPORT = {'X': 'C41Case1EndXT.Box5X0V1', 'Y': 'NPC0XY.BoxYV1', 'S': 'NPC0XY.BoxSV2'}
CLASS = {'X': 'ClassCertJX', 'Y': 'ClassCertY', 'S': 'ClassCertS'}
CHECK = {'X': 'checkClassJ3X', 'Y': 'checkClassY', 'S': 'checkClassS'}
LAW = {'X': XY + '.boxPosPX3XY_J7Inj', 'Y': XY + '.boxPosY_J7Inj', 'S': 'boxPosS_J7Inj'}
SPACES = {'X': '', 'Y': ' ' + XY, 'S': ' %s %s.WS' % (XY, XY)}


def space(name):
    return 'Smale6AllMasses.C41Case1EndXTV1.BoxXY_' + name


def head(name, part, box):
    k, tau, h, t, ht = box
    return ['/-! NPC0XYB.Box%s%sV1 (ttrEnd1 emit_box_c1x0_v1.py, 2026-12-23): %sV1; Case-1 x = 0 end-kit box tau = %s +- %s, t = %s +- %s (x = -tau^3, t = 1/y; P %d, K %s) -/'
            % (name, part, part, tau, h, t, ht, P, k), '', 'namespace %s' % space(name), '']


def opens(form):
    return ['open TTR41CX TTR41CX.T1 TTREnd1 Smale6AllMasses.C41PfaffOps' + SPACES[form], '']


def data_opening(form, name, box):
    return ['import ' + IMPORT[form], ''] + head(name, 'Data', box) + opens(form)


def box_line(form, tau, t, h, box):
    ratio = Fraction(box[4]) / Fraction(box[2])
    if form == 'S':
        return 'noncomputable def bx : BoxS := ⟨%s, %s, %d, %d⟩' % (tau, t, h, math.ceil(ratio * 2 ** P))
    return 'noncomputable def bp : BoxP := ⟨%s, %s, %d, %d⟩' % (tau, t, h, -round(math.log2(ratio)))


def small(form, name, part, box):
    k = int(box[0])
    me = 'NPC0XYB.Box' + name
    b, dev, base = ('bx', 'boxDevS bx', 'S') if form == 'S' else ('bp', 'boxDev bp', 'X')
    size = '%d %d %d %s bc' % (P, k, ROOT3, b)
    check = '%s %d %d (%s) (baseTOf%s %s) false' % (CHECK[form], P, k, dev, base, size)
    top = head(name, part, box)
    first = ['import %sDataV1' % me, '', 'set_option maxHeartbeats 0', ''] + top + opens(form)
    if part == 'Base':
        L = first + ['theorem base_ok : baseCheck%s %s = true := by decide +kernel' % (base, size), '', 'theorem len_ok : classes.length = 120 := by decide +kernel']
    elif part == 'Pairs':
        L = first + ['theorem pairs_ok : pairsAll (sepPairDX %d (%s)) %s = true := by decide +kernel' % (P, dev, 'classes' if form == 'X' else '(classes.map %s.toJX)' % CLASS[form])]
    elif part == 'Final':
        given = '(hy : 0 < y) (hy1 : y ≤ 15 / 16) (hx : -(1 / 2) ≤ x)'
        L = ['import %sBaseV1' % me] + ['import %sP%02dV1' % (me, j) for j in range(12)] + ['import %sPairsV1' % me] + (['import NPC0XY.BoxXYV1'] if form == 'X' else []) + [''] + top
        L += ['open TTR41CX TTR41CX.T1 R147KTTR R147KTTR.NKB R147KTTRW.C1NKB Smale6AllMasses.C41PfaffLift Smale6AllMasses.C41PfaffOps',
              'open TTREnd1 Smale6AllMasses.C41PfaffSoundNKB Smale6AllMasses.Ttr41CplxCoreAndTransfer' + SPACES[form], '',
              'theorem all_ok : ∀ c ∈ classes, %s c = true :=' % check,
              '  List.all_eq_true.mp (by simp only [classes, List.all_append, %s, Bool.and_self, Bool.true_and])' % ', '.join('cl%02d_ok' % j for j in range(12)), '',
              '/-- every Case-1 point with `x = -tau^3`, `(tau, 1/y)` in this box (and `%s`) has `J7Inj` -/' % given[1:-1],
              'theorem box_ok {p : TTRPt} {x y : ℝ} (hc : Case1Pt x y p) %s {tau : ℝ} (htau : 0 < tau) (htx : tau ^ 3 = -x)' % given,
              '    (hbt : |tau - (Pt.val %d %s.tc).re| ≤ (%s.h : ℝ) / 2 ^ %d)' % (P, b, b, P)]
        if form == 'S':
            L += ['    (hbg : |1 / y - (Pt.val %d bx.gc).re| ≤ (bx.h : ℝ) / 2 ^ %d * ((bx.r : ℝ) / 2 ^ %d)) : J7Inj p :=' % (P, P, P)]
        else:
            L += ['    (hbg : |(1 / y - (Pt.val %d bp.gc).re) * 2 ^ bp.k| ≤ (bp.h : ℝ) / 2 ^ %d) : J7Inj p :=' % (P, P)]
        L += ['  %s base_ok len_ok all_ok pairs_ok hc hy hy1 hx htau htx hbt hbg' % LAW[form]]
    else:
        j = int(part[1:])
        ten = range(10 * j, 10 * j + 10)
        L = list(first)
        for i in ten:
            L += ['theorem c%03d_ok : %s c%03d = true := by decide +kernel' % (i, check, i), '']
        L += ['theorem cl%02d_ok : cl%02d.all (%s) = true := by' % (j, j, check),
              '  simp only [cl%02d, List.all_cons, List.all_nil, %s, Bool.and_true, Bool.true_and]' % (j, ', '.join('c%03d_ok' % i for i in ten))]
    return '\n'.join(L + ['', 'end %s' % space(name)]) + '\n'
