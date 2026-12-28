"""tube_text.py: the text of a file RCSQ.Box.<frame>.<name> from its certificates.

A certificate: pc, h (centre and half widths of its box), X (centre: six pairs of coefficient lists), Y (6 x 6 such pairs), rR (radii). Everything
else in the text follows from it by exact integer arithmetic, a mirror of the check in Lean: the magnitudes A and B, the final radii, the
rectangles T. The mirror are the modules mixtm4_twin_v1, mixcore_twin_v4, mixcheckE_twin_v1 and a2fc_twin_v2."""
import math
from fractions import Fraction as F

import a2fc_twin_v2 as TW
import mixcheckE_twin_v1 as E4
import mixcore_twin_v4 as C4

try:
    from flint import fmpz as big       # python-flint: some three times faster
except ImportError:
    big = int

T, S, NU = TW.T, 64, 6
T._memo = lambda key, f, _c={}: _c[key] if key in _c else _c.setdefault(key, big(f()))
z = lambda v: str(v) if v >= 0 else '(%d)' % v
KITS = {}
CHARTS = {2: dict(sides=[3, 5, 17], module='FCPO.PoleV1', extra='', emitter='pole_emit_v1.py', labels='a2, 1/d25, d35/d25, d12, d13, d23/d25', rows='Rows', sol='PSol', close='one_pole'),
          3: dict(sides=[3, 4, 8, 17], module='FCPR.OneV1', extra=' FCPR', emitter='zero_emit_v1.py', labels='a2, d25, d35, d13/d35, d23/d35, d12', rows='RowsZ', sol='ZSol', close='one_zero')}


def kit(g, w):
    if (g, w) not in KITS:
        k = TW.kit(g, w)
        KITS[g, w] = k._replace(OL=tuple(big(v) for v in k.OL))
    return KITS[g, w]


def dense(cs):
    """a list of coefficients as one number, 96 bits each, moved up by 2^95"""
    n = 0
    for k, c in enumerate(cs):
        assert -2 ** 95 < c < 2 ** 95, 'coefficient too large'
        n |= (c + 2 ** 95) << (96 * k)
    return n


def pack0(K, c):
    return T.PM(big(TW.pack(K, c).v), 0, 0)


def matrix(ins, out, rR, rI, A, KR, KM, XR, YM, OM, pc, h):
    st = C4.tslopes(OM, 3, NU, E4.envMof(KR, KM, NU, pc, h, rR, rI, XR), ins)
    Sm = [C4.tsget(OM, NU, st, o)[1] for o in out]
    MM = [[C4.mT(OM, YM, Sm, NU, a, b) for b in range(NU)] for a in range(NU)]
    m0 = [[int(T.mag1(KM, v[0])) for v in r] for r in MM]
    m1 = [[int(T.mag1(KM, v[1])) for v in r] for r in MM]
    B = [m0[a] + m1[a] for a in range(NU)] + [m1[a] + m0[a] for a in range(NU)]
    rad = list(rR) + list(rI)
    w, good = 0.0, all(r > 0 for r in rad)
    for a in range(2 * NU):
        s = A[a] * 2 ** 64 + sum(x * y for x, y in zip(B[a], rad))
        good = good and s < rad[a] * 2 ** 64
        w = max(w, s / (rad[a] * 2 ** 64))
    return good, w, B


def halves(ins, out, c):
    """the exact magnitudes A (12) and B (12 x 12) of the check, and the radii, which begin at c['rR']"""
    W = c['w']
    KR, KM, KC, KY = (kit(g, W) for g in (c['gR'], c['gM'], c['cd'], c['yd']))
    X = [(pack0(KC, x[0]), pack0(KC, x[1])) for x in c['X']]
    Y = [[(pack0(KY, y[0]), pack0(KY, y[1])) for y in row] for row in c['Y']]
    pc, h, rR = c['pc'], c['h'], list(c['rR'])
    OR, OM = C4.rops(KR), C4.rops(KM)
    XR, YR = E4.xR(KR, KC, X), E4.yR(KR, KY, Y)
    V = C4.tvalues(OR, C4.parEnv(KR, pc, h) + XR, ins)
    Fv = [C4.tget(OR, V, o) for o in out]
    YM = [[T.ccast(KR, KM, y) for y in row] for row in YR]
    YF = [C4.yfT(OR, YR, Fv, NU, a) for a in range(NU)]
    A = [int(T.mag1(KR, YF[a][0])) for a in range(NU)] + [int(T.mag1(KR, YF[a][1])) for a in range(NU)]
    rR = [max(rR[j], 3 * max(A[j], A[NU + j]) + 1) for j in range(NU)]
    for step in range(4):
        good, w, B = matrix(ins, out, rR, rR, A, KR, KM, XR, YM, OM, pc, h)
        if good or step == 3:
            break
        rad = rR + rR
        img = [A[a] + sum(x * y for x, y in zip(B[a], rad)) // 2 ** 64 + 1 for a in range(2 * NU)]
        rR = [max(rR[j], 5 * max(img[j], img[NU + j]) // 4 + 1) for j in range(NU)]
    c['rR'] = rR
    return good, float(w), A, B


def rects(c):
    """the rectangles of the six unknowns at scale 2^40, rounded outwards"""
    KR, KC = TW.kit(c['gR'], c['w']), TW.kit(c['cd'], c['w'])
    XR = [T.csan(KR, T.ccast(KC, KR, (TW.pack(KC, x[0]), TW.pack(KC, x[1])))) for x in c['X']]
    w, rad = KR.L.w, list(c['rR']) + list(c['rR'])
    dig = lambda v: int((v + 2 ** (w - 1)) % 2 ** w) - 2 ** (w - 1)
    cE = lambda j, b: dig(XR[j][b].v)
    rE = lambda j, b: int(XR[j][b].bd) - abs(cE(j, b)) + rad[NU * b + j]

    def fit(cc, r):
        C = (cc * 2 ** 40 + 2 ** (S - 1)) >> S
        return C, -((-(abs(cc * 2 ** 40 - C * 2 ** S) + r * 2 ** 40)) >> S)
    return [fit(cE(j, 0), rE(j, 0)) + fit(cE(j, 1), rE(j, 1)) for j in range(6)]


def box_file(frame, name, fr, source, certs):
    """fr: the frame (chart, instructions, outputs, number of the first unknown); source: name of the file that the certificates came from"""
    ch = CHARTS[fr['chart']]
    ins, out, n0 = [tuple(t) for t in fr['ins']], fr['out'], fr['n0']
    FN, BN = 'RCSQ.Frame.' + frame, 'RCSQ.Box.%s.%s' % (frame, name)
    sides = '[' + ', '.join('%d + %d' % (r, n0) for r in ch['sides']) + ']'
    L = (['import MixTMKitLok192V1'] if any(c['w'] == 192 for c in certs) else []) + ['import MixTMKitLok160V1', 'import MixTMCheckV1', 'import ' + ch['module'], 'import FCPL.DataV1', 'import %sV1' % FN, '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000',
         'set_option Elab.async false', '', '/-! b3Asm2 pole2/py/%s: single tubes of the frame %s, certificates %s -/' % (ch['emitter'], frame, source), '', 'namespace ' + BN, '', 'open MixTM5 MixTMC6 MixTMS MixTMKits5 FCF FCPL FCPO%s %s' % (ch['extra'], FN), '']
    for n, c in enumerate(certs):
        good, worst, A, B = halves(ins, out, c)
        assert good, 'the certificate does not pass its own check'
        W, nm = c['w'], 'c%d' % n
        NS = '' if W == 160 else 'MixTMKitsW192.'
        a = dict(n=nm, gR=NS + 'K%d' % c['gR'], gM=NS + 'K%d' % c['gM'], cd=NS + 'K%d' % c['cd'], yd=NS + 'K%d' % c['yd'], nu=NU, pr='prog1', ou='out1', rs=sides)
        a['tp'] = ('tubeP %(gR)s %(cd)s 6 %(n)s_pc %(n)s_h %(n)s_rR %(n)s_rI %(n)s_X') % a
        a['ck'] = '%(gR)s %(gM)s %(cd)s %(yd)s %(gR)s_lok %(gM)s_lok 3 %(nu)d %(pr)s %(ou)s %(n)s_pc %(n)s_h %(n)s_rR %(n)s_rI %(n)s_X %(n)s_Y' % a
        nat = '[' + ', '.join(str(v) for v in c['rR']) + ']'
        L += ['noncomputable def %s_pc : List Int := [%s]' % (nm, ', '.join(z(v) for v in c['pc'])), 'noncomputable def %s_h : List Int := [%s]' % (nm, ', '.join(z(v) for v in c['h'])),
              'noncomputable def %s_rR : List Nat := %s' % (nm, nat), 'noncomputable def %s_rI : List Nat := %s' % (nm, nat),
              'noncomputable def %s_X : List CT := unL %sK%d pos%d_%d [%s]' % (nm, NS, c['cd'], c['cd'], W, ', '.join('(%d, %d)' % (dense(x[0]), dense(x[1])) for x in c['X'])),
              'noncomputable def %s_Y : List (List CT) := unM %sK%d pos%d_%d [%s]' % (nm, NS, c['yd'], c['yd'], W, ', '.join('[' + ', '.join('(%d, %d)' % (dense(y[0]), dense(y[1])) for y in row) + ']' for row in c['Y'])),
              'def %s_A : List Nat := %s' % (nm, A), 'def %s_B : List (List Nat) := %s' % (nm, B),
              '/-- rectangles of %s, scale 2^40: centre and half width of the real part, of the imaginary part -/' % ch['labels'], 'def %s_T : List (Int × Int × Int × Int) := [%s]' % (nm, ', '.join('(%s)' % ', '.join(z(v) for v in t) for t in rects(c))),
              'set_option maxHeartbeats 0 in',
              'theorem %(n)s_hA : (List.range (2 * %(nu)d)).map (aN %(gR)s %(gR)s_lok %(nu)d (yR %(gR)s %(yd)s %(n)s_Y) (MixHoTM.ChkE.resOuts (kops %(gR)s %(gR)s_lok).toCheckOps (envRof %(gR)s %(n)s_pc %(n)s_h (xR %(gR)s %(cd)s %(n)s_X)) %(pr)s %(ou)s)) = %(n)s_A := by decide +kernel' % a,
              'set_option maxHeartbeats 0 in',
              'theorem %(n)s_hB : (List.range (2 * %(nu)d)).map (fun a => (List.range (2 * %(nu)d)).map (bN %(gM)s %(gM)s_lok %(nu)d (yMof %(gR)s %(gM)s (yR %(gR)s %(yd)s %(n)s_Y)) (MixHoTM.ChkE.slopeOuts (kops %(gM)s %(gM)s_lok).toCheckOps 3 %(nu)d (envMof %(gR)s %(gM)s %(nu)d %(n)s_pc %(n)s_h %(n)s_rR %(n)s_rI (xR %(gR)s %(cd)s %(n)s_X)) %(pr)s %(ou)s) a)) = %(n)s_B := by decide +kernel' % a,
              'theorem %(n)s_ok : checkE %(ck)s = true :=' % a, '  checkE_of %(ck)s %(n)s_A %(n)s_B %(n)s_hA %(n)s_hB (by decide +kernel)' % a]
        q = lambda v: str(F(v, 2 ** 64))
        box_q = [[q(p - h), q(p + h)] for p, h in zip(c['pc'], c['h'])]
        box = 'boxP %(gR)s.S %(n)s_pc %(n)s_h' % a
        tr = ' '.join('(truQ rc ra rb p %d)' % k for k in range(3))
        trc = ' '.join('((truQ rc ra rb p %d : ℝ) : ℂ)' % k for k in range(3))
        L += ['set_option maxHeartbeats 0 in', 'theorem %(n)s_rect : rect1B %(gR)s %(cd)s %(n)s_rR %(n)s_rI %(n)s_X %(n)s_T = true := by decide +kernel' % a,
              'set_option maxHeartbeats 0 in', 'theorem %(n)s_side : side1B %(gR)s %(gM)s %(cd)s %(gM)s_lok %(n)s_pc %(n)s_h %(n)s_rR %(n)s_rI %(n)s_X prog1 %(rs)s = true := by decide +kernel' % a,
              '/-- box %s, degrees %s, ratio %.4f -/' % (box_q, [c['cd'], c['yd'], c['gR'], c['gM']], worst), 'theorem %(n)s_tube : ∃ f : (Fin 3 → ℝ) → (Fin %(nu)d → ℂ), ZFam (PZ %(nu)d %(pr)s %(ou)s) (%(bx)s) f ∧' % dict(a, bx=box), '    (∀ p ∈ %s, (p, f p) ∈ %s) ∧' % (box, a['tp']),
              '    (∀ p ∈ %s, ∀ x, (p, x) ∈ %s → %s %s (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) → x = f p) ∧' % (box, a['tp'], ch['rows'], trc), '    ∀ p ∈ %s, %s %s %s_T (f p) :=' % (box, ch['sol'], tr, nm),
              '  %s D ' % ch['close'] + '%(gR)s %(gM)s %(cd)s %(yd)s %(gR)s_lok %(gM)s_lok rfl rfl %(n)s_pc %(n)s_h %(n)s_rR %(n)s_rI %(n)s_X %(n)s_Y %(n)s_T %(n)s_ok (by decide +kernel) %(n)s_rect %(n)s_side' % a, '']
    L += ['end ' + BN, ''] + ['#print axioms %s.c%d_tube' % (BN, n) for n in range(len(certs))] + ['']
    return '\n'.join(L)
