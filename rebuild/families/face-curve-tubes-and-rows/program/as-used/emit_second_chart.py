#!/usr/bin/env python3
"""tubes pole_emit_v2.py (= v1, env PKG = package of the new meeting curves and box modules; a frame that the delivered root FCPY holds (env OLDROOT) is imported from there, a new one is written into PKG) (from pk_emit_v7.py): THE TUBE EMITTER OF THE SECOND CHART (t = 1 / d25 as an unknown), single tubes and pair tubes, for one frame.
  usage: CERTS.json MOD OUTSRC [i,j,..]
  CERTS.json = dict(name, rc, ra, rb, meet = null or dict(name, rc, uc, vc), prog_sha256, certs = [dict(box_q, cfg, cert)])
  FCPY/Frame/<name>V1.lean            : rc ra rb, the scaled program written out, D : FCPO.FrameData (one Boolean)
  FCPY/Meet/<name>/<meet name>V1.lean : rcm ucm vcm, the pair program written out, D2 : FCPL.PairData
  FCPY/Box/<name>[/<meet name>]/<MOD>.lean : per certificate the data (dense), the check in two halves, rectangles, side test, theorem c<i>_tube (FCPO.one_pole / FCPO.pair_pole)"""
import sys, os, json, hashlib, math
from fractions import Fraction as F
H = '.'; A = H + '/certificates'
sys.dont_write_bytecode = True; sys.set_int_max_str_digits(0)
sys.path[:0] = [os.path.dirname(os.path.abspath(__file__)), H + '/tubes/pkt/py', A + '/py']
import pk_prog_v2 as PP  # noqa: E402
import pole_prog_v1 as P1  # noqa: E402
import a2fc_twin_v2 as TW  # noqa: E402
import mixcore_twin_v4 as C4  # noqa: E402
import mixcheckE_twin_v1 as E4  # noqa: E402
import flint  # noqa: E402
T = TW.T; mpz = flint.fmpz; S = 64
T._memo = lambda key, f, _c={}: _c[key] if key in _c else _c.setdefault(key, mpz(f()))
CF, MOD, OS = sys.argv[1:4]; D = json.load(open(CF)); NAME = D['name']; ME = D.get('meet'); SEL = [int(v) for v in sys.argv[4].split(',')] if len(sys.argv) > 4 else list(range(len(D['certs'])))
PS, OUT1, N0 = P1.sca(D['rc'], D['ra'], D['rb']); RS = [3 + N0, 5 + N0, 17 + N0]
if ME: SH, n1 = PP.shr(ME['rc'], ME['uc'], ME['vc'], PS); INS, MREG = PP.dbl(SH); OUT = PP.outs(MREG, [o + n1 for o in OUT1]); NU = 11
else: INS, OUT, NU = PS, OUT1, 6
SHA = hashlib.sha256(json.dumps(dict(ins=[list(x) for x in INS], out=OUT), separators=(',', ':')).encode()).hexdigest(); assert SHA == D['prog_sha256'], 'program changed since the certificates'
z = lambda v: str(v) if v >= 0 else '(%d)' % v  # noqa: E731
dc = lambda c: '[' + ', '.join('(%s, %s, %d)' % ((z(int(t[0])), '0', int(t[1])) if len(t) == 2 else (z(int(t[0])), z(int(t[1])), int(t[2]))) for t in c) + ']'  # noqa: E731


def ins(t):
    o = t[0]
    return {'v': lambda: '.var %d' % t[1], 'c': lambda: '.cst %s %s' % (z(t[1]), z(t[2])), 'a': lambda: '.add %d %d' % t[1:], 's': lambda: '.sub %d %d' % t[1:], 'm': lambda: '.mul %d %d' % t[1:],
            'n': lambda: '.neg %d' % t[1], 'k': lambda: '.kmul %d %s %s' % (t[1], z(t[2]), z(t[3])), 'p': lambda: '.pow %d %d' % t[1:], 'd': lambda: '.cstD %s %s %d' % (z(t[1]), z(t[2]), t[3])}[o]()


def write(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'x') as f: f.write(text)
    print('wrote', path, hashlib.sha256(text.encode()).hexdigest()[:16], len(text), 'bytes', flush=True)


def once(path, text, key):
    """written once; a second call must find the same text (without the head comment)"""
    if os.path.exists(path):
        c = lambda t: t[t.index(key):]  # noqa: E731
        assert c(open(path).read()) == c(text), 'another file of this name exists: ' + path
    else: write(path, text)


PK = os.environ['PKG']; OLDF = os.path.exists('%s/FCPY/Frame/%sV1.olean' % (os.environ['OLDROOT'], NAME)); FN = '%s.Frame.%s' % ('FCPY' if OLDF else PK, NAME)
if not OLDF: once('%s/%s/Frame/%sV1.lean' % (OS, PK, NAME), '''import FCPO.PoleV1

set_option autoImplicit false
set_option maxRecDepth 100000

/-! tubes pole2/py/pole_emit_v1.py: one frame of the chart with t = 1 / d25: rho3 = rc(rho2) + x ra(rho2), s = 1 - y rb(rho2); the scaled program written out (%d instructions) -/

namespace %s

open FCF FCPL FCPO MixHoTM.V0

def rc : List DC := %s
def ra : List DC := %s
def rb : List DC := %s
noncomputable def prog1 : List Ins := [%s]
def out1 : List Nat := [%s]

set_option maxHeartbeats 0 in
theorem D : FrameData rc ra rb prog1 out1 %d := frameData_of (by decide +kernel)

end %s

#print axioms %s.D
''' % (len(PS), FN, dc(D['rc']), dc(D['ra']), dc(D['rb']), ', '.join(ins(t) for t in PS), ', '.join(str(o) for o in OUT1), N0, FN, FN), 'namespace')
if ME:
    MN = '%s.Meet.%s.%s' % (PK, NAME, ME['name'])
    once('%s/%s/Meet/%s/%sV1.lean' % (OS, PK, NAME, ME['name']), '''import %sV1
import FCPL.ProgV2

set_option autoImplicit false
set_option maxRecDepth 100000

/-! tubes pole2/py/pole_emit_v1.py: a curve of the frame %s on which two solutions meet: x = rcm(rho2) + a, y = ucm(rho2) + b, 1 / d25 = vcm(rho2) + v; the pair program written out (%d instructions) -/

namespace %s

open FCF FCPL FCPO MixHoTM.V0 %s

def rcm : List DC := %s
def ucm : List DC := %s
def vcm : List DC := %s
noncomputable def prog2 : List Ins := [%s]
def M2 : List (Nat × Option Nat) := [%s]
def out2 : List Nat := [%s]

set_option maxHeartbeats 0 in
theorem D2 : PairData rcm ucm vcm prog1 out1 prog2 out2 := pairData_ofC (M2 := M2) (by decide +kernel)

end %s

#print axioms %s.D2
''' % (FN, NAME, len(INS), MN, FN, dc(ME['rc']), dc(ME['uc']), dc(ME['vc']), ', '.join(ins(t) for t in INS), ', '.join('(%d, %s)' % (a, 'none' if b is None else 'some %d' % b) for a, b in reversed(MREG)), ', '.join(str(o) for o in OUT), MN, MN), 'namespace')
KF = {}


def kitF(g, W):
    if (g, W) not in KF: K = TW.kit(g, W); KF[g, W] = K._replace(OL=tuple(mpz(v) for v in K.OL))
    return KF[g, W]


def dense(cs):
    n = 0
    for k, c in enumerate(cs):
        assert -2 ** 95 < c < 2 ** 95, 'coefficient too large'
        n |= (c + 2 ** 95) << (96 * k)
    return n


pack0 = lambda K, c: T.PM(mpz(TW.pack(K, c).v), 0, 0)  # noqa: E731


def halves(c):
    """exact magnitudes A (2 nu), B (2 nu x 2 nu) of the check; radii from the exact residual"""
    W = c['twinW']; KR, KM, KC, KY = (kitF(c[g], W) for g in ('gR', 'gM', 'c_deg', 'ydeg')); X = [(pack0(KC, x[0]), pack0(KC, x[1])) for x in c['X']]; Y = [[(pack0(KY, y[0]), pack0(KY, y[1])) for y in row] for row in c['Y']]
    nu = NU; pc, h, rR, rI = c['pc'], c['h'], c['rR'], c['rI']; OR, OM = C4.rops(KR), C4.rops(KM); XR, YR = E4.xR(KR, KC, X), E4.yR(KR, KY, Y); V = C4.tvalues(OR, C4.parEnv(KR, pc, h) + XR, INS); Fv = [C4.tget(OR, V, o) for o in OUT]
    YM = [[T.ccast(KR, KM, y) for y in row] for row in YR]; YF = [C4.yfT(OR, YR, Fv, nu, a) for a in range(nu)]; A_ = [int(T.mag1(KR, YF[a][0])) for a in range(nu)] + [int(T.mag1(KR, YF[a][1])) for a in range(nu)]
    rR = [max(rR[j], 3 * max(A_[j], A_[nu + j]) + 1) for j in range(nu)]; rI = list(rR)
    for step in range(4):
        good, w, B = matrix(rR, rI, A_, KR, KM, XR, YM, OM, pc, h)
        if good or step == 3: break
        rad = rR + rI; img = [A_[a] + sum(x * y for x, y in zip(B[a], rad)) // 2 ** 64 + 1 for a in range(2 * nu)]; rR = [max(rR[j], 5 * max(img[j], img[nu + j]) // 4 + 1) for j in range(nu)]; rI = list(rR)
    c['rR'], c['rI'] = rR, rI
    return good, float(w), A_, B


def matrix(rR, rI, A_, KR, KM, XR, YM, OM, pc, h):
    nu = NU; st = C4.tslopes(OM, 3, nu, E4.envMof(KR, KM, nu, pc, h, rR, rI, XR), INS); Sm = [C4.tsget(OM, nu, st, o)[1] for o in OUT]
    MM = [[C4.mT(OM, YM, Sm, nu, a, b) for b in range(nu)] for a in range(nu)]; m0 = [[int(T.mag1(KM, z_[0])) for z_ in r] for r in MM]; m1 = [[int(T.mag1(KM, z_[1])) for z_ in r] for r in MM]
    B = [m0[a] + m1[a] for a in range(nu)] + [m1[a] + m0[a] for a in range(nu)]; rad = list(rR) + list(rI); w = 0.0; good = all(r > 0 for r in rad)
    for a in range(2 * nu):
        l_ = A_[a] * 2 ** 64 + sum(x * y for x, y in zip(B[a], rad)); good = good and l_ < rad[a] * 2 ** 64; w = max(w, l_ / (rad[a] * 2 ** 64))
    return good, w, B


def polQ(c, x):
    if not c: return F(0), F(0)
    a, b = polQ(c[1:], x); n, m, e = (int(c[0][0]), 0, int(c[0][1])) if len(c[0]) == 2 else (int(c[0][0]), int(c[0][1]), int(c[0][2]))
    return a * x + F(n, 2 ** e), b * x + F(m, 2 ** e)


def devQ(c, x, h, M):
    if not c: return F(0), F(0)
    a, b = polQ(c[1:], x); d, f = devQ(c[1:], x, h, M)
    return abs(a) * h + d * M, abs(b) * h + f * M


if ME: SP, sn0 = PP.shr(ME['rc'], ME['uc'], ME['vc'], PS); SD, SM = PP.dbl(SP)


def side(c):
    """twin of FCPO.side1B / FCPL.sideB on the registers a2, d35 / d25, P of the scaled program"""
    W = c['twinW']; KR, KM, KC = TW.kit(c['gR'], W), TW.kit(c['gM'], W), TW.kit(c['c_deg'], W); X = [(TW.pack(KC, x[0]), TW.pack(KC, x[1])) for x in c['X']]
    env = E4.envMof(KR, KM, NU, c['pc'], c['h'], c['rR'], c['rI'], E4.xR(KR, KC, X)); O = C4.rops(KM); good = []
    if not ME: V = C4.tvalues(O, env, PS); return [r for r in RS if E4.nzTest(KM, C4.tget(O, V, r))]
    for r in RS:
        a, b = SM[r + sn0]; q = list(SD); L_ = len(q)
        if b is not None: q += [('m', a, a), ('m', a, b), ('m', L_ + 1, 0), ('m', b, b), ('m', L_ + 3, 1), ('a', L_, L_ + 2), ('a', L_ + 5, L_ + 4)]; a = L_ + 6
        if E4.nzTest(KM, C4.tget(O, C4.tvalues(O, env, q), a)): good.append(r)
    return good


def rects(c):
    """rectangles (scale 2^40, rounded outwards) by the exact arithmetic of FCPO.rect1B / FCPL.rectB"""
    KR, KC = TW.kit(c['gR'], c['twinW']), TW.kit(c['c_deg'], c['twinW']); XR = [T.csan(KR, T.ccast(KC, KR, (TW.pack(KC, x[0]), TW.pack(KC, x[1])))) for x in c['X']]; w_ = KR.L.w; rad = list(c['rR']) + list(c['rI'])
    dig = lambda v: int((v + 2 ** (w_ - 1)) % 2 ** w_) - 2 ** (w_ - 1)  # noqa: E731
    cE = lambda j, b: dig(XR[j][b].v)  # noqa: E731
    rE = lambda j, b: int(XR[j][b].bd) - abs(cE(j, b)) + rad[NU * b + j]  # noqa: E731
    sz = lambda j: abs(cE(j, 0)) + rE(j, 0) + abs(cE(j, 1)) + rE(j, 1)  # noqa: E731

    def fit(cc, r, e): C = (cc * 2 ** 40 + 2 ** (S - 1)) >> S; return C, -((-(abs(cc * 2 ** 40 - C * 2 ** S) + (r + e) * 2 ** 40)) >> S)
    if not ME: return 0, [], [fit(cE(j, 0), rE(j, 0), 0) + fit(cE(j, 1), rE(j, 1), 0) for j in range(6)]
    n0, n1 = sz(0), sz(1); R = (n0 + math.isqrt(n0 * n0 + 4 * n1 * 2 ** S)) // 2 + 2; assert 0 < R and n0 * R + n1 * 2 ** S < R * R; TT, ww = [], []
    TT.append(fit(cE(2, 0), rE(2, 0), 0) + fit(cE(2, 1), rE(2, 1), 0)); m, h = F(c['pc'][0], 2 ** S), F(c['h'][0], 2 ** S); M = abs(m) + h; q, d = polQ(ME['vc'], m), devQ(ME['vc'], m, h, M); r1 = ()
    for k in (0, 1): C = round(q[k] * 2 ** 40); r1 += (C, math.ceil(abs(q[k] * 2 ** 40 - C) + (d[k] + F(R, 2 ** S)) * 2 ** 40))
    TT.append(r1)
    for a_ in (3, 5, 7, 9): w = -((-(sz(a_ + 1) * R)) >> S); ww.append(w); TT.append(fit(cE(a_, 0), rE(a_, 0), w) + fit(cE(a_, 1), rE(a_, 1), w))
    return R, ww, TT


BN = PK + '.Box.%s%s.%s' % (NAME, '.' + ME['name'] if ME else '', MOD); TP = 'tubeP %(gR)s %(cd)s ' + str(NU) + ' %(n)s_pc %(n)s_h %(n)s_rR %(n)s_rI %(n)s_X'; pr, ou = ('prog2', 'out2') if ME else ('prog1', 'out1'); RSL = '[' + ', '.join('%d + %d' % (r - N0, N0) for r in RS) + ']'
L = (['import MixTMKitLok192V1'] if any(D['certs'][i]['cert'].get('twinW', 160) == 192 for i in SEL) else []) + ['import MixTMKitLok160V1', 'import MixTMCheckV1', 'import FCPO.PoleV1', 'import FCPL.DataV1', 'import %sV1' % (MN if ME else FN), '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option Elab.async false', '',
     '/-! tubes pole2/py/pole_emit_v1.py: %s of the frame %s, certificates %s (%s) -/' % ('pair tubes round the curve ' + ME['name'] if ME else 'single tubes', NAME, os.path.basename(CF), hashlib.sha256(open(CF, 'rb').read()).hexdigest()[:16]), '',
     'namespace ' + BN, '', 'open MixTM5 MixTMC6 MixTMS MixTMKits5 FCF FCPL FCPO %s%s' % (FN, ' ' + MN if ME else ''), '']
idx = []; BAD = []; n = -1
for i in SEL:
    n += 1; q = D['certs'][i]; c = q['cert']; W = c.setdefault('twinW', 160); assert W in (160, 192); NS = '' if W == 160 else 'MixTMKitsW192.'
    cd, yd, gR, gM = c['c_deg'], c['ydeg'], c['gR'], c['gM']; nm = 'c%d' % n; good, worst, AA, BB = halves(c)
    if not good: print('REFUSED certificate %d exact ratio %.4f' % (i, worst), flush=True); BAD.append([i, worst]); n -= 1; continue
    R, ww, TT = rects(c); rs = side(c)
    if rs != RS: print('SIDE TEST FAILS certificate %d: %s of %s' % (i, rs, RS), flush=True); BAD.append([i, 9.0]); n -= 1; continue
    data = ['noncomputable def %s_pc : List Int := [%s]' % (nm, ', '.join(z(v) for v in c['pc'])), 'noncomputable def %s_h : List Int := [%s]' % (nm, ', '.join(z(v) for v in c['h'])),
            'noncomputable def %s_rR : List Nat := [%s]' % (nm, ', '.join(str(v) for v in c['rR'])), 'noncomputable def %s_rI : List Nat := [%s]' % (nm, ', '.join(str(v) for v in c['rI'])),
            'noncomputable def %s_X : List CT := unL %sK%d pos%d_%d [%s]' % (nm, NS, cd, cd, W, ', '.join('(%d, %d)' % (dense(x[0]), dense(x[1])) for x in c['X'])),
            'noncomputable def %s_Y : List (List CT) := unM %sK%d pos%d_%d [%s]' % (nm, NS, yd, yd, W, ', '.join('[' + ', '.join('(%d, %d)' % (dense(y[0]), dense(y[1])) for y in row) + ']' for row in c['Y'])),
            'def %s_A : List Nat := %s' % (nm, AA), 'def %s_B : List (List Nat) := %s' % (nm, BB)]
    if ME: data += ['def %s_R : Int := %s' % (nm, z(R)), 'def %s_w : List Int := [%s]' % (nm, ', '.join(z(v) for v in ww))]
    data += ['/-- rectangles of a2, 1/d25, d35/d25, d12, d13, d23/d25, scale 2^40: centre and half width of the real part, of the imaginary part -/', 'def %s_T : List (Int × Int × Int × Int) := [%s]' % (nm, ', '.join('(%s)' % ', '.join(z(v) for v in t) for t in TT))]
    a = dict(n=nm, gR=NS + 'K%d' % gR, gM=NS + 'K%d' % gM, cd=NS + 'K%d' % cd, yd=NS + 'K%d' % yd, nu=NU, pr=pr, ou=ou, rs=RSL); a['tp'] = TP % a; a['ck'] = '%(gR)s %(gM)s %(cd)s %(yd)s %(gR)s_lok %(gM)s_lok 3 %(nu)d %(pr)s %(ou)s %(n)s_pc %(n)s_h %(n)s_rR %(n)s_rI %(n)s_X %(n)s_Y' % a
    L += data + ['set_option maxHeartbeats 0 in',
                 'theorem %(n)s_hA : (List.range (2 * %(nu)d)).map (aN %(gR)s %(gR)s_lok %(nu)d (yR %(gR)s %(yd)s %(n)s_Y) (MixHoTM.ChkE.resOuts (kops %(gR)s %(gR)s_lok).toCheckOps (envRof %(gR)s %(n)s_pc %(n)s_h (xR %(gR)s %(cd)s %(n)s_X)) %(pr)s %(ou)s)) = %(n)s_A := by decide +kernel' % a,
                 'set_option maxHeartbeats 0 in',
                 'theorem %(n)s_hB : (List.range (2 * %(nu)d)).map (fun a => (List.range (2 * %(nu)d)).map (bN %(gM)s %(gM)s_lok %(nu)d (yMof %(gR)s %(gM)s (yR %(gR)s %(yd)s %(n)s_Y)) (MixHoTM.ChkE.slopeOuts (kops %(gM)s %(gM)s_lok).toCheckOps 3 %(nu)d (envMof %(gR)s %(gM)s %(nu)d %(n)s_pc %(n)s_h %(n)s_rR %(n)s_rI (xR %(gR)s %(cd)s %(n)s_X)) %(pr)s %(ou)s) a)) = %(n)s_B := by decide +kernel' % a,
                 'theorem %(n)s_ok : checkE %(ck)s = true :=' % a, '  checkE_of %(ck)s %(n)s_A %(n)s_B %(n)s_hA %(n)s_hB (by decide +kernel)' % a]
    box = 'boxP %(gR)s.S %(n)s_pc %(n)s_h' % a
    head = ['/-- box %s, degrees %s, ratio %.4f -/' % (q['box_q'], q['cfg'], worst), 'theorem %(n)s_tube : ∃ f : (Fin 3 → ℝ) → (Fin %(nu)d → ℂ), ZFam (PZ %(nu)d %(pr)s %(ou)s) (%(bx)s) f ∧' % dict(a, bx=box), '    (∀ p ∈ %s, (p, f p) ∈ %s) ∧' % (box, a['tp'])]
    tr = lambda e: ' '.join('(truQ rc ra rb %s %d)' % (e, k) for k in range(3)); trc = lambda e: ' '.join('((truQ rc ra rb %s %d : ℝ) : ℂ)' % (e, k) for k in range(3))  # noqa: E731
    if ME:
        L += ['set_option maxHeartbeats 0 in', 'theorem %(n)s_rect : rectB vcm %(gR)s %(cd)s %(n)s_pc %(n)s_h %(n)s_rR %(n)s_rI %(n)s_X %(n)s_R %(n)s_w %(n)s_T = true := by decide +kernel' % a,
              'set_option maxHeartbeats 0 in', 'theorem %(n)s_side : sideB rcm ucm vcm %(gR)s %(gM)s %(cd)s %(gM)s_lok %(n)s_pc %(n)s_h %(n)s_rR %(n)s_rI %(n)s_X prog1 %(rs)s = true := by decide +kernel' % a] + head + [
              '    (∀ p ∈ %s, ∀ x, (p, x) ∈ %s → PZ 11 prog2 out2 p x → x = f p) ∧' % (box, a['tp']),
              '    ∀ p ∈ %s, ∀ v : ℂ, v ^ 2 = f p 0 * v - f p 1 → PSol %s %s_T (linX vcm p (f p) v) :=' % (box, tr('(truP rcm ucm p)'), nm),
              '  pair_pole D D2 %(gR)s %(gM)s %(cd)s %(yd)s %(gR)s_lok %(gM)s_lok rfl rfl %(n)s_pc %(n)s_h %(n)s_rR %(n)s_rI %(n)s_X %(n)s_Y %(n)s_R %(n)s_w %(n)s_T %(n)s_ok (by decide +kernel) %(n)s_rect %(n)s_side' % a, '']
    else:
        L += ['set_option maxHeartbeats 0 in', 'theorem %(n)s_rect : rect1B %(gR)s %(cd)s %(n)s_rR %(n)s_rI %(n)s_X %(n)s_T = true := by decide +kernel' % a,
              'set_option maxHeartbeats 0 in', 'theorem %(n)s_side : side1B %(gR)s %(gM)s %(cd)s %(gM)s_lok %(n)s_pc %(n)s_h %(n)s_rR %(n)s_rI %(n)s_X prog1 %(rs)s = true := by decide +kernel' % a] + head + [
              '    (∀ p ∈ %s, ∀ x, (p, x) ∈ %s → Rows %s (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) → x = f p) ∧' % (box, a['tp'], trc('p')),
              '    ∀ p ∈ %s, PSol %s %s_T (f p) :=' % (box, tr('p'), nm),
              '  one_pole D %(gR)s %(gM)s %(cd)s %(yd)s %(gR)s_lok %(gM)s_lok rfl rfl %(n)s_pc %(n)s_h %(n)s_rR %(n)s_rI %(n)s_X %(n)s_Y %(n)s_T %(n)s_ok (by decide +kernel) %(n)s_rect %(n)s_side' % a, '']
    idx.append(dict(i=n, thm='%s.%s_tube' % (BN, nm), cert=i, box_q=q['box_q'], cfg=q['cfg'], exact=worst, rect40=TT, W=W, data_sha16=hashlib.sha256('\n'.join(data).encode()).hexdigest()[:16]))
L += ['end ' + BN, ''] + ['#print axioms %s.c%d_tube' % (BN, n) for n in range(len(idx))] + ['']
rel = BN.replace('.', '/'); write('%s/%s.lean' % (OS, rel), '\n'.join(L)); write('%s/%s__index.json' % (OS, rel), json.dumps(dict(module=BN, frame=FN, meet=MN if ME else None, certs_file=CF, certs=idx, refused=BAD), indent=1))
