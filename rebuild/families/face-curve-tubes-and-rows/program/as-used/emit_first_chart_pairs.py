#!/usr/bin/env python3
# tubes pk_emit_v7.py radii from the exact residual) (= v6 with FCPL.DataV1: centre and inverse written densely (96 bits a coefficient), the check in two halves (env SPLIT=0: in one), magnitudes from the exact twin on GMP integers) (= v5, produced modules in the package FCPX) (= v4 with the light one-lift programs FCPL.One.* and the pair registers written out) (= v3 in the light package FCPL) (= v2 + the norm test of the values the lift theorems need (FCPL.sideB), theorem FCPL.pair_all, kits of 160 or 192 bits): THE PAIR TUBE EMITTER: pair certificates (pk_cert_v2.py: box in (sig, a, b), centre X, inverse Y, radii, for the program FCF.dbl (FCPL.shr rc uc vc prog)) -> Lean modules.
#   FCPX/Curve/<NAME>V1.lean : rc uc vc, the pair program and its outputs written out, D : FCPL.PairData .. (one Boolean, decided once per curve)
#   FCPX/Box/<NAME>/<MOD>.lean : per certificate c<i>_ok : MixTMS.checkE .. = true (decide +kernel) and c<i>_tube : the continuous family of pairs over the box, unique in its tube, both members solutions
#                               of the one-lift program at the true parameters (FCPL.pair_tube)
# usage: CERTS.json NAME MOD OUTSRC [i,j,..]      (certificate numbers; default all)     prints the module names and the data shas
import sys, os, json, hashlib, math
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__))
A = './certificates'
sys.dont_write_bytecode = True
sys.path[:0] = [HERE, A + '/py']
import pk_prog_v2 as PP  # noqa: E402
import a2fc_twin_v2 as TW  # noqa: E402
import mixcore_twin_v4 as C4  # noqa: E402
import mixcheckE_twin_v1 as E4  # noqa: E402
T = TW.T
sys.set_int_max_str_digits(0)
CF, NAME, MOD, OS = sys.argv[1:5]
D = json.load(open(CF))
SEL = [int(v) for v in sys.argv[5].split(',')] if len(sys.argv) > 5 else list(range(len(D['certs'])))
CH = D['chart']                                     # e.g. C_G4_cj_v3
sec, fam = CH.split('_')[:2]
TAG = 'F1%s%st' % (sec, fam)                        # WCDF1.SEAM.K1.F1CG4t
J = json.load(open('%s/data/foldcore/prog/prog_mix1_fold1%s_K1_struct_v2.json' % (A, CH)))
PS, n0 = PP.shr(D['rc'], D['uc'], D['vc'], [tuple(x) for x in J['ins']])
INS, MREG = PP.dbl(PS)
OUT = PP.outs(MREG, [o + n0 for o in J['out']])
assert hashlib.sha256(json.dumps(dict(ins=[list(x) for x in INS], out=OUT), separators=(',', ':')).encode()).hexdigest() == D['prog_sha256'], 'program changed since the certificates'
z = lambda v: str(v) if v >= 0 else '(%d)' % v  # noqa: E731
dc = lambda c: '[' + ', '.join('(%s, %s, %d)' % ((z(int(t[0])), '0', int(t[1])) if len(t) == 2 else (z(int(t[0])), z(int(t[1])), int(t[2]))) for t in c) + ']'  # noqa: E731


def ins(t):
    o = t[0]
    return {'v': lambda: '.var %d' % t[1], 'c': lambda: '.cst %s %s' % (z(t[1]), z(t[2])), 'a': lambda: '.add %d %d' % t[1:], 's': lambda: '.sub %d %d' % t[1:], 'm': lambda: '.mul %d %d' % t[1:],
            'n': lambda: '.neg %d' % t[1], 'k': lambda: '.kmul %d %s %s' % (t[1], z(t[2]), z(t[3])), 'p': lambda: '.pow %d %d' % t[1:], 'd': lambda: '.cstD %s %s %d' % (z(t[1]), z(t[2]), t[3])}[o]()


def write(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'x') as f:
        f.write(text)
    print('wrote', path, hashlib.sha256(text.encode()).hexdigest()[:16], len(text), 'bytes', flush=True)


cur = 'FCPX.Curve.%sV1' % NAME
cp = '%s/FCPX/Curve/%sV1.lean' % (OS, NAME)
ONE_ = '%s%s' % (sec, fam); P = 'FCPL.One.%s' % ONE_
ctext = '''import FCPL.One.%sV1
import FCPL.ProgV2

set_option autoImplicit false
set_option maxRecDepth 100000

/-! tubes pkt/py/pk_emit_v7.py: the pair program of the one-lift program %s.prog along one meeting curve (rho = rc(sig) + a, u = uc(sig) + b, X1 = vc(sig) + v'); %d instructions, sha256 %s -/

namespace FCPX.Curve.%s

open FCPL MixHoTM.V0

def rc : List DC := %s
def uc : List DC := %s
def vc : List DC := %s
noncomputable def prog2 : List Ins := [%s]
def M2 : List (Nat × Option Nat) := [%s]
def out2 : List Nat := [%s]

set_option maxHeartbeats 0 in
theorem D : PairData rc uc vc %s.prog %s.out prog2 out2 := pairData_ofC (M2 := M2) (by decide +kernel)

end FCPX.Curve.%s

#print axioms FCPX.Curve.%s.D
''' % (ONE_, P, len(INS), D['prog_sha256'], NAME, dc(D['rc']), dc(D['uc']), dc(D['vc']), ', '.join(ins(t) for t in INS), ', '.join('(%d, %s)' % (a, 'none' if b is None else 'some %d' % b) for a, b in reversed(MREG)), ', '.join(str(o) for o in OUT), P, P, NAME, NAME)
ONLY = os.environ.get('NOCURVE') == '1'
if os.path.exists(cp):
    cut = lambda t_: t_[t_.index('namespace FCPX.Curve'):]      # everything but the header comment (the name of the emitter)
    assert cut(open(cp).read()) == cut(ctext), 'another curve file of this name exists'
    print('curve file unchanged', cp)
else:
    write(cp, ctext)
S = 64
SPLIT = os.environ.get('SPLIT', '1') == '1'
import flint  # noqa: E402
mpz = flint.fmpz
_low = T.low1
T._memo = lambda key, f, _c={}: _c[key] if key in _c else _c.setdefault(key, mpz(f()))      # the constants of the kits as FLINT integers too
KF = {}


def kitF(g, W):
    if (g, W) not in KF:
        K = TW.kit(g, W); KF[g, W] = K._replace(OL=tuple(mpz(v) for v in K.OL))
    return KF[g, W]


def dense(cs):
    """coefficients -> one number, 96 bits each with offset 2^95, first coefficient lowest"""
    n = 0
    for k, c in enumerate(cs):
        assert -2 ** 95 < c < 2 ** 95, 'coefficient too large'
        n |= (c + 2 ** 95) << (96 * k)
    return n


def pack0(K, c):
    return T.PM(mpz(TW.pack(K, c).v), 0, 0)          # as FCPL.unP: bd = 0


def halves(c):
    """exact magnitudes A (22) and B (22 x 22) of the check: bit-exact twin (mixcheckE_twin_v1.checkE, same steps) on FLINT integers; and the row test"""
    W = c['twinW']; KR, KM, KC, KY = (kitF(c[g], W) for g in ('gR', 'gM', 'c_deg', 'ydeg')); X = [(pack0(KC, x[0]), pack0(KC, x[1])) for x in c['X']]; Y = [[(pack0(KY, y[0]), pack0(KY, y[1])) for y in row] for row in c['Y']]
    nu = 11; pc, h, rR, rI = c['pc'], c['h'], c['rR'], c['rI']; OR, OM = C4.rops(KR), C4.rops(KM); XR, YR = E4.xR(KR, KC, X), E4.yR(KR, KY, Y); V = C4.tvalues(OR, C4.parEnv(KR, pc, h) + XR, INS); Fv = [C4.tget(OR, V, o) for o in OUT]
    YM = [[T.ccast(KR, KM, y) for y in row] for row in YR]; YF = [C4.yfT(OR, YR, Fv, nu, a) for a in range(nu)]; A = [int(T.mag1(KR, YF[a][0])) for a in range(nu)] + [int(T.mag1(KR, YF[a][1])) for a in range(nu)]
    # radii from the EXACT residual (it does not depend on them; the float estimate knows nothing of the rounding at 2^-64), at least the given ones; then up to three steps 5/4 of the image
    rR = [max(rR[j], 3 * max(A[j], A[nu + j]) + 1) for j in range(nu)]; rI = list(rR)
    for step in range(4):
        good, w, B = matrix(rR, rI, A, KR, KM, XR, YM, OM, pc, h)
        if good or step == 3:
            break
        rad = rR + rI; img = [A[a] + sum(x * y for x, y in zip(B[a], rad)) // 2 ** 64 + 1 for a in range(2 * nu)]; rR = [max(rR[j], 5 * max(img[j], img[nu + j]) // 4 + 1) for j in range(nu)]; rI = list(rR)
    c['rR'], c['rI'] = rR, rI
    return good, float(w), A, B


def matrix(rR, rI, A, KR, KM, XR, YM, OM, pc, h):
    nu = 11; st = C4.tslopes(OM, 3, nu, E4.envMof(KR, KM, nu, pc, h, rR, rI, XR), INS); Sm = [C4.tsget(OM, nu, st, o)[1] for o in OUT]
    MM = [[C4.mT(OM, YM, Sm, nu, a, b) for b in range(nu)] for a in range(nu)]; m0 = [[int(T.mag1(KM, z_[0])) for z_ in r] for r in MM]; m1 = [[int(T.mag1(KM, z_[1])) for z_ in r] for r in MM]
    B = [m0[a] + m1[a] for a in range(nu)] + [m1[a] + m0[a] for a in range(nu)]; rad = list(rR) + list(rI); w = 0.0; good = all(r > 0 for r in rad)
    for a in range(2 * nu):
        l_ = A[a] * 2 ** 64 + sum(x * y for x, y in zip(B[a], rad)); good = good and l_ < rad[a] * 2 ** 64; w = max(w, l_ / (rad[a] * 2 ** 64))
    return good, w, B


def polQ(c, x):
    if not c:
        return F(0), F(0)
    a, b = polQ(c[1:], x); n, m, e = (int(c[0][0]), 0, int(c[0][1])) if len(c[0]) == 2 else (int(c[0][0]), int(c[0][1]), int(c[0][2]))
    return a * x + F(n, 2 ** e), b * x + F(m, 2 ** e)


def devQ(c, x, h, M):
    if not c:
        return F(0), F(0)
    a, b = polQ(c[1:], x); d, f = devQ(c[1:], x, h, M)
    return abs(a) * h + d * M, abs(b) * h + f * M


up = lambda v: math.ceil(v)  # noqa: E731


RS = [1, 3, 12] if fam == 'G5b' else [1, 2, 7] if fam in ('G3m', 'G3p') else [1, 2]
LIFTT = [('v', 1), ('v', 4), ('v', 5), ('v', 6), ('c', 1, 0), ('m', 0, 0), ('m', 5, 1), ('a', 4, 6), ('v', 0), ('m', 8, 8), ('m', 9, 9), ('m', 10, 2), ('a', 4, 11)]
SP, sn0 = PP.shr(D['rc'], D['uc'], D['vc'], LIFTT); SD, SM = PP.dbl(SP)


def side(c):
    """twin of FCPL.sideB: the values RS of liftT that pass the test on the whole tube"""
    W = c['twinW']; KR, KM, KC = TW.kit(c['gR'], W), TW.kit(c['gM'], W), TW.kit(c['c_deg'], W); X = [(TW.pack(KC, x[0]), TW.pack(KC, x[1])) for x in c['X']]
    env = E4.envMof(KR, KM, 11, c['pc'], c['h'], c['rR'], c['rI'], E4.xR(KR, KC, X)); O = C4.rops(KM); good = []
    for r in RS:
        a, b = SM[r + sn0]; q = list(SD); L_ = len(q)
        if b is not None:
            q += [('m', a, a), ('m', a, b), ('m', L_ + 1, 0), ('m', b, b), ('m', L_ + 3, 1), ('a', L_, L_ + 2), ('a', L_ + 5, L_ + 4)]; a = L_ + 6
        if E4.nzTest(KM, C4.tget(O, C4.tvalues(O, env, q), a)):
            good.append(r)
    return good


def rects(c):
    """R, w, T of FCPL.rectB, by the same exact arithmetic (rounded outwards), and a repetition of the Boolean"""
    KR, KC = TW.kit(c['gR'], c['twinW']), TW.kit(c['c_deg'], c['twinW']); XR = [T.csan(KR, T.ccast(KC, KR, (TW.pack(KC, x[0]), TW.pack(KC, x[1])))) for x in c['X']]; w_ = KR.L.w; rad = list(c['rR']) + list(c['rI'])
    dig = lambda v: int((v + 2 ** (w_ - 1)) % 2 ** w_) - 2 ** (w_ - 1)  # noqa: E731
    cE = lambda j, b: dig(XR[j][b].v)  # noqa: E731
    rE = lambda j, b: int(XR[j][b].bd) - abs(cE(j, b)) + rad[11 * b + j]  # noqa: E731
    sz = lambda j: abs(cE(j, 0)) + rE(j, 0) + abs(cE(j, 1)) + rE(j, 1)  # noqa: E731
    n0, n1 = sz(0), sz(1); R = (n0 + math.isqrt(n0 * n0 + 4 * n1 * 2 ** S)) // 2 + 2
    assert 0 < R and n0 * R + n1 * 2 ** S < R * R

    def fit(cc, r, e):
        C = (cc * 2 ** 40 + 2 ** (S - 1)) >> S; E = -((-(abs(cc * 2 ** 40 - C * 2 ** S) + (r + e) * 2 ** 40)) >> S); return C, E
    TT, ww = [], []
    TT.append(fit(cE(2, 0), rE(2, 0), 0) + fit(cE(2, 1), rE(2, 1), 0))
    m, h = F(c['pc'][0], 2 ** S), F(c['h'][0], 2 ** S); M = abs(m) + h; q, d = polQ(D['vc'], m), devQ(D['vc'], m, h, M); r1 = ()
    for k in (0, 1):
        C = round(q[k] * 2 ** 40); r1 += (C, up(abs(q[k] * 2 ** 40 - C) + (d[k] + F(R, 2 ** S)) * 2 ** 40))
    TT.append(r1)
    for a_ in (3, 5, 7, 9):
        w = -((-(sz(a_ + 1) * R)) >> S); ww.append(w); TT.append(fit(cE(a_, 0), rE(a_, 0), w) + fit(cE(a_, 1), rE(a_, 1), w))
    return R, ww, TT


pm = lambda x: '⟨%s, %d, %d⟩' % (z(x.v), x.e, x.bd)  # noqa: E731
ct = lambda K, c: '(%s, %s)' % (pm(TW.pack(K, c[0])), pm(TW.pack(K, c[1])))  # noqa: E731
L = (['import MixTMKitLok192V1'] if any(D['certs'][i]['cert'].get('twinW', 160) == 192 for i in SEL) else []) + ['import MixTMKitLok160V1', 'import MixTMCheckV1', 'import FCPL.LiftV1', 'import FCPL.DataV1', 'import %s' % cur, '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option Elab.async false', '',
     '/-! tubes pkt/py/pk_emit_v7.py: pair tubes (two solutions that meet) of the curve %s, certificates %s (%s); 11 unknowns S1 S2 X0 c0_2 c1_2 .. c0_5 c1_5 -/' % (
         NAME, os.path.basename(CF), hashlib.sha256(open(CF, 'rb').read()).hexdigest()[:16]), '',
     'namespace FCPX.Box.%s.%s' % (NAME, MOD), '', 'open MixTM5 MixTMC6 MixTMS MixTMKits5 FCF FCPL FCPX.Curve.%s' % NAME, '']
def HALF(a):
    return ['theorem %(n)s_hA : (List.range (2 * 11)).map (aN %(gR)s %(gR)s_lok 11 (yR %(gR)s %(yd)s %(n)s_Y) (MixHoTM.ChkE.resOuts (kops %(gR)s %(gR)s_lok).toCheckOps (envRof %(gR)s %(n)s_pc %(n)s_h (xR %(gR)s %(cd)s %(n)s_X)) prog2 out2)) = %(n)s_A := by decide +kernel' % a,
            'set_option maxHeartbeats 0 in',
            'theorem %(n)s_hB : (List.range (2 * 11)).map (fun a => (List.range (2 * 11)).map (bN %(gM)s %(gM)s_lok 11 (yMof %(gR)s %(gM)s (yR %(gR)s %(yd)s %(n)s_Y)) (MixHoTM.ChkE.slopeOuts (kops %(gM)s %(gM)s_lok).toCheckOps 3 11 (envMof %(gR)s %(gM)s 11 %(n)s_pc %(n)s_h %(n)s_rR %(n)s_rI (xR %(gR)s %(cd)s %(n)s_X)) prog2 out2) a)) = %(n)s_B := by decide +kernel' % a,
            'theorem %(n)s_ok : checkE %(gR)s %(gM)s %(cd)s %(yd)s %(gR)s_lok %(gM)s_lok 3 11 prog2 out2 %(n)s_pc %(n)s_h %(n)s_rR %(n)s_rI %(n)s_X %(n)s_Y = true :=' % a,
            '  checkE_of %(gR)s %(gM)s %(cd)s %(yd)s %(gR)s_lok %(gM)s_lok 3 11 prog2 out2 %(n)s_pc %(n)s_h %(n)s_rR %(n)s_rI %(n)s_X %(n)s_Y %(n)s_A %(n)s_B %(n)s_hA %(n)s_hB (by decide +kernel)' % a]


idx = []; BAD = []; n = -1
for i in SEL:
    n += 1
    q = D['certs'][i]; c = q['cert']; W = c.setdefault('twinW', 160); assert W in (160, 192); NS = '' if W == 160 else 'MixTMKitsW192.'
    cd, yd, gR, gM = c['c_deg'], c['ydeg'], c['gR'], c['gM']; KC, KY = TW.kit(cd, W), TW.kit(yd, W); nm = 'c%d' % n
    if SPLIT:
        good, worst, AA, BB = halves(c); q['exact'] = worst
        if not good:
            print('REFUSED certificate %d exact ratio %.4f' % (i, worst), flush=True); BAD.append([i, worst]); n -= 1; continue
    data = ['noncomputable def %s_pc : List Int := [%s]' % (nm, ', '.join(z(v) for v in c['pc'])), 'noncomputable def %s_h : List Int := [%s]' % (nm, ', '.join(z(v) for v in c['h'])),
            'noncomputable def %s_rR : List Nat := [%s]' % (nm, ', '.join(str(v) for v in c['rR'])), 'noncomputable def %s_rI : List Nat := [%s]' % (nm, ', '.join(str(v) for v in c['rI'])),
            'noncomputable def %s_X : List CT := unL %sK%d pos%d_%d [%s]' % (nm, NS, cd, cd, W, ', '.join('(%d, %d)' % (dense(x[0]), dense(x[1])) for x in c['X'])),
            'noncomputable def %s_Y : List (List CT) := unM %sK%d pos%d_%d [%s]' % (nm, NS, yd, yd, W, ', '.join('[' + ', '.join('(%d, %d)' % (dense(y[0]), dense(y[1])) for y in row) + ']' for row in c['Y']))]
    R, ww, TT = rects(c)
    if SPLIT:
        data += ['def %s_A : List Nat := %s' % (nm, AA), 'def %s_B : List (List Nat) := %s' % (nm, BB)]
    data += ['def %s_R : Int := %s' % (nm, z(R)), 'def %s_w : List Int := [%s]' % (nm, ', '.join(z(v) for v in ww)), '/-- rectangles of X0 .. X5 (both members), scale 2^40: centre and half width of the real part, of the imaginary part -/',
             'def %s_T : List (Int × Int × Int × Int) := [%s]' % (nm, ', '.join('(%s)' % ', '.join(z(v) for v in t) for t in TT))]
    rs = side(c); data += ['def %s_rs : List Nat := %s' % (nm, rs)]
    a = dict(n=nm, gR=NS + 'K%d' % gR, gM=NS + 'K%d' % gM, cd=NS + 'K%d' % cd, yd=NS + 'K%d' % yd, P=P)
    L += data + ['set_option maxHeartbeats 0 in',
                 *(HALF(a) if SPLIT else ['theorem %(n)s_ok : checkE %(gR)s %(gM)s %(cd)s %(yd)s %(gR)s_lok %(gM)s_lok 3 11 prog2 out2 %(n)s_pc %(n)s_h %(n)s_rR %(n)s_rI %(n)s_X %(n)s_Y = true := by decide +kernel' % a]),
                 'set_option maxHeartbeats 0 in', 'theorem %(n)s_rect : rectB vc %(gR)s %(cd)s %(n)s_pc %(n)s_h %(n)s_rR %(n)s_rI %(n)s_X %(n)s_R %(n)s_w %(n)s_T = true := by decide +kernel' % a,
                 'set_option maxHeartbeats 0 in', 'theorem %(n)s_side : sideB rc uc vc %(gR)s %(gM)s %(cd)s %(gM)s_lok %(n)s_pc %(n)s_h %(n)s_rR %(n)s_rI %(n)s_X liftT %(n)s_rs = true := by decide +kernel' % a,
                 '/-- box %s, degrees %s, twin ratio %.4f -/' % (q['box_q'], q['cfg'], q['exact']),
                 'theorem %(n)s_tube : ∃ f : (Fin 3 → ℝ) → (Fin 11 → ℂ), ZFam (PZ 11 prog2 out2) (boxP %(gR)s.S %(n)s_pc %(n)s_h) f ∧' % a,
                 '    (∀ p ∈ boxP %(gR)s.S %(n)s_pc %(n)s_h, (p, f p) ∈ tubeP %(gR)s %(cd)s 11 %(n)s_pc %(n)s_h %(n)s_rR %(n)s_rI %(n)s_X) ∧' % a,
                 '    (∀ p ∈ boxP %(gR)s.S %(n)s_pc %(n)s_h, ∀ x, (p, x) ∈ tubeP %(gR)s %(cd)s 11 %(n)s_pc %(n)s_h %(n)s_rR %(n)s_rI %(n)s_X → PZ 11 prog2 out2 p x → x = f p) ∧' % a,
                 '    ∀ p ∈ boxP %(gR)s.S %(n)s_pc %(n)s_h, ∀ v : ℂ, v ^ 2 = f p 0 * v - f p 1 → PZ 6 %(P)s.prog %(P)s.out (truP rc uc p) (linX vc p (f p) v) ∧ (∀ j : Fin 6, InR (tG %(n)s_T j) (linX vc p (f p) v j)) ∧ NZ %(n)s_rs (truP rc uc p) (linX vc p (f p) v) :=' % a,
                 '  pair_all D %(gR)s %(gM)s %(cd)s %(yd)s %(gR)s_lok %(gM)s_lok rfl rfl %(n)s_pc %(n)s_h %(n)s_rR %(n)s_rI %(n)s_X %(n)s_Y %(n)s_R %(n)s_w %(n)s_T %(n)s_rs %(n)s_ok (by decide +kernel) %(n)s_rect %(n)s_side' % a, '']
    idx.append(dict(i=n, thm='FCPX.Box.%s.%s.%s_tube' % (NAME, MOD, nm), cert=i, path=q['path'], box_q=q['box_q'], cfg=q['cfg'], exact=q['exact'], rect40=TT, side=rs, side_wanted=RS, W=W, data_sha16=hashlib.sha256('\n'.join(data).encode()).hexdigest()[:16]))
L += ['end FCPX.Box.%s.%s' % (NAME, MOD), ''] + ['#print axioms FCPX.Box.%s.%s.c%d_tube' % (NAME, MOD, n) for n in range(len(idx))] + ['']
write('%s/FCPX/Box/%s/%s.lean' % (OS, NAME, MOD), '\n'.join(L))
write('%s/FCPX/Box/%s/%s__index.json' % (OS, NAME, MOD), json.dumps(dict(module='FCPX.Box.%s.%s' % (NAME, MOD), curve=cur, certs_file=CF, certs=idx, refused=BAD), indent=1))
