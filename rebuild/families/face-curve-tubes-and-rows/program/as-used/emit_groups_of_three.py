#!/usr/bin/env python3
"""tubes tri/tri_emit_v2.py (= v1 with the bounds n of S1, S2, S3 by the diagonal) CERTS.json OUTSRC [i,j,..|frame] : THE TUBE EMITTER FOR GROUPS OF THREE (after pole2/py/pole_emit_v2.py, whose exact twins are used):
  FCPC/Frame/<name>V1.lean : rc ra rb, the scaled program, D : FCPO.FrameData, the program for three, its triple registers, D3 : FCPC.TriData;   FCPC/Tub/<name>/C<i>.lean : data, the check in two halves, rectangles, theorem tube : FCPC.Tub3 (one tube a module)"""
import sys, os, json, hashlib, math
H = '.'; HP = H + '/tubes/pole2/py'; sys.dont_write_bytecode = True; sys.set_int_max_str_digits(0); sys.path[:0] = [H + '/tubes/tri', HP, H + '/tubes/pkt/py', H + '/certificates/py']
import pole_prog_v1 as P1, tri_prog_v1 as T3, a2fc_twin_v2 as TW, mixcore_twin_v4 as C4, mixcheckE_twin_v1 as E4, flint  # noqa: E402,E401
T = TW.T; mpz = flint.fmpz; S = 64; T._memo = lambda key, f, _c={}: _c[key] if key in _c else _c.setdefault(key, mpz(f())); CF, OS = sys.argv[1:3]; D = json.load(open(CF)); NAME = D['name']; WH = sys.argv[3] if len(sys.argv) > 3 else 'frame'; NU = 16
PS, OUT1, N0 = P1.sca(D['rc'], D['ra'], D['rb']); INS, MREG = T3.tpl(PS); OUT = T3.outs(MREG, OUT1); SHA = hashlib.sha256(json.dumps(dict(ins=[list(x) for x in INS], out=OUT), separators=(',', ':')).encode()).hexdigest(); assert SHA == D['prog_sha256'], 'program changed since the certificates'
src = open(HP + '/pole_emit_v2.py').read(); a = src.index('z = lambda v:'); b = src.index("PK = os.environ['PKG']"); exec(compile(src[a:b], 'emit_a', 'exec')); a = src.index('KF = {}'); b = src.index('def polQ('); exec(compile(src[a:b], 'emit_b', 'exec'))
FN = 'FCPC.Frame.%s' % NAME
if WH == 'frame':
    once('%s/FCPC/Frame/%sV1.lean' % (OS, NAME), '''import FCPC.TriV1

set_option autoImplicit false
set_option maxRecDepth 1000000

/-! tubes tri/tri_emit_v1.py: a frame of the chart with t = 1 / d25 along the pole curve: rho3 = rc(rho2) + x ra(rho2), s = 1 - y rb(rho2); the scaled program (%d instructions) and the program for a group of three (%d instructions) -/

namespace %s

open FCF FCPL FCPO MixHoTM.V0 FCPC

def rc : List DC := %s
def ra : List DC := %s
def rb : List DC := %s
noncomputable def prog1 : List Ins := [%s]
def out1 : List Nat := [%s]

set_option maxHeartbeats 0 in
theorem D : FrameData rc ra rb prog1 out1 %d := frameData_of (by decide +kernel)

noncomputable def prog3 : List Ins := [%s]
def M3 : List TR := [%s]
def out3 : List Nat := [%s]

set_option maxHeartbeats 0 in
theorem D3 : TriData rc ra rb prog1 out1 prog3 out3 := triData_of (M3 := M3) (by decide +kernel)

end %s

#print axioms %s.D
#print axioms %s.D3
''' % (len(PS), len(INS), FN, dc(D['rc']), dc(D['ra']), dc(D['rb']), ', '.join(ins(t) for t in PS), ', '.join(map(str, OUT1)), N0, ', '.join(ins(t) for t in INS), ', '.join('(%d, %s)' % (q[0], 'none' if q[1] is None else 'some (%d, %d)' % q[1]) for q in reversed(MREG)), ', '.join(map(str, OUT)), FN, FN, FN), 'namespace'); sys.exit(0)


def rects3(c):
    """rectangles of the 16 numbers (scale 2^40), bound of the roots, rectangles of the three solutions: twins of FCPC.rect16B, rootT, curB"""
    KR, KC = TW.kit(c['gR'], c['twinW']), TW.kit(c['c_deg'], c['twinW']); XR = [T.csan(KR, T.ccast(KC, KR, (TW.pack(KC, x[0]), TW.pack(KC, x[1])))) for x in c['X']]; w_ = KR.L.w; rad = list(c['rR']) + list(c['rI'])
    dig = lambda v: int((v + 2 ** (w_ - 1)) % 2 ** w_) - 2 ** (w_ - 1); cE = lambda j, b: dig(XR[j][b].v); rE = lambda j, b: int(XR[j][b].bd) - abs(cE(j, b)) + rad[NU * b + j]  # noqa: E731
    def fit(cc, r): C = (cc * 2 ** 40 + 2 ** (S - 1)) >> S; return C, -((-(abs(cc * 2 ** 40 - C * 2 ** S) + r * 2 ** 40)) >> S)
    B = [fit(cE(j, 0), rE(j, 0)) + fit(cE(j, 1), rE(j, 1)) for j in range(16)]; sz = lambda t: abs(t[0]) + t[1] + abs(t[2]) + t[3]; ns = [math.isqrt((abs(t[0]) + t[1]) ** 2 + (abs(t[2]) + t[3]) ** 2) + 1 for t in B[:3]]; f = lambda G: ns[0] * G ** 2 + ns[1] * 2 ** 40 * G + ns[2] * 2 ** 80 < G ** 3; lo, hi = 1, 2 ** 42  # noqa: E731
    assert f(hi)
    while hi - lo > 1: m = (lo + hi) // 2; lo, hi = (lo, m) if f(m) else (m, hi)
    G = hi; w = lambda a: -((-(sz(B[a + 1]) * G * 2 ** 40 + sz(B[a + 2]) * G ** 2)) >> 80); TT = [B[3], (0, G, 0, G)] + [(B[a][0], B[a][1] + w(a), B[a][2], B[a][3] + w(a)) for a in (4, 7, 10, 13)]  # noqa: E731
    lo_ = max(abs(B[1][0]) - B[1][1], abs(B[1][2]) - B[1][3]); return B, ns, G, TT, sz(B[0]) ** 2 < 3 * lo_ * 2 ** 40


q4 = lambda t: '(%s)' % ', '.join(z(v) for v in t)  # noqa: E731
for i in [int(v) for v in WH.split(',')]:
    q = D['certs'][i - D.get('first', 0)]; c = q['cert']; W = c.setdefault('twinW', 160); cd, yd, gR, gM = c['c_deg'], c['ydeg'], c['gR'], c['gM']; good, worst, AA, BB = halves(c); BN = 'FCPC.Tub.%s.C%d' % (NAME, i)
    if not good: print('REFUSED certificate %d exact ratio %.4f' % (i, worst), flush=True); continue
    B, ns, G, TT, tr = rects3(c)
    if not tr: print('THREEFOLD ROOT NOT EXCLUDED certificate %d' % i, flush=True); continue
    a = dict(gR='K%d' % gR, gM='K%d' % gM, cd='K%d' % cd, yd='K%d' % yd); a['ck'] = '%(gR)s %(gM)s %(cd)s %(yd)s %(gR)s_lok %(gM)s_lok 3 16 prog3 out3 pc h rR rI X Y' % a
    L = ['import MixTMKitLok160V1', 'import MixTMCheckV1', 'import FCPC.TubV1', 'import FCPL.DataV1', 'import %sV1' % FN, '', 'set_option autoImplicit false', 'set_option maxRecDepth 1000000', 'set_option Elab.async false', '',
         '/-! tubes tri/tri_emit_v2.py: a tube for the group of three %s along the pole curve, frame %s, box %s, degrees %s, exact ratio %.4f, certificates %s (%s) -/' % (q.get('group'), NAME, q['box_q'], q['cfg'], worst, os.path.basename(CF), hashlib.sha256(open(CF, 'rb').read()).hexdigest()[:16]), '',
         'namespace ' + BN, '', 'open MixTM5 MixTMC6 MixTMS MixTMKits5 FCF FCPL FCPO FCPC %s' % FN, '',
         'def pc : List Int := [%s]' % ', '.join(z(v) for v in c['pc']), 'def h : List Int := [%s]' % ', '.join(z(v) for v in c['h']), 'noncomputable def rR : List Nat := [%s]' % ', '.join(map(str, c['rR'])), 'noncomputable def rI : List Nat := [%s]' % ', '.join(map(str, c['rI'])),
         'noncomputable def X : List MixTM5.CT := unL K%d pos%d_%d [%s]' % (cd, cd, W, ', '.join('(%d, %d)' % (dense(x[0]), dense(x[1])) for x in c['X'])), 'noncomputable def Y : List (List MixTM5.CT) := unM K%d pos%d_%d [%s]' % (yd, yd, W, ', '.join('[' + ', '.join('(%d, %d)' % (dense(y[0]), dense(y[1])) for y in row) + ']' for row in c['Y'])),
         'def A : List Nat := %s' % AA, 'def B0 : List (List Nat) := %s' % BB, '/-- rectangles of S1 S2 S3 a2 and of the four polynomials, scale 2^40 -/', 'def B : List R4 := [%s]' % ', '.join(q4(t) for t in B), 'def n : Int × Int × Int := (%d, %d, %d)' % tuple(ns), 'def G : Int := %d' % G,
         '/-- rectangles of a2, 1/d25, d35/d25, d12, d13, d23/d25, scale 2^40: centre and half width of the real part, of the imaginary part -/', 'def T : List R4 := [%s]' % ', '.join(q4(t) for t in TT), 'set_option maxHeartbeats 0 in',
         'theorem hA : (List.range (2 * 16)).map (aN %(gR)s %(gR)s_lok 16 (yR %(gR)s %(yd)s Y) (MixHoTM.ChkE.resOuts (kops %(gR)s %(gR)s_lok).toCheckOps (envRof %(gR)s pc h (xR %(gR)s %(cd)s X)) prog3 out3)) = A := by decide +kernel' % a, 'set_option maxHeartbeats 0 in',
         'theorem hB : (List.range (2 * 16)).map (fun a => (List.range (2 * 16)).map (bN %(gM)s %(gM)s_lok 16 (yMof %(gR)s %(gM)s (yR %(gR)s %(yd)s Y)) (MixHoTM.ChkE.slopeOuts (kops %(gM)s %(gM)s_lok).toCheckOps 3 16 (envMof %(gR)s %(gM)s 16 pc h rR rI (xR %(gR)s %(cd)s X)) prog3 out3) a)) = B0 := by decide +kernel' % a,
         'theorem ok : checkE %(ck)s = true :=' % a, '  checkE_of %(ck)s A B0 hA hB (by decide +kernel)' % a, 'set_option maxHeartbeats 0 in', 'theorem rect : rect16B %(gR)s %(cd)s rR rI X B = true := by decide +kernel' % a,
         'theorem tube : Tub3 rc ra rb prog3 out3 pc h T :=', '  tub3_of D D3 %(gR)s %(gM)s %(cd)s %(yd)s %(gR)s_lok %(gM)s_lok rfl rfl rfl pc h rR rI X Y B n G T ok (by decide +kernel) rect (by decide +kernel)' % a, '', 'end ' + BN, '', '#print axioms %s.tube' % BN, '']
    write('%s/%s.lean' % (OS, BN.replace('.', '/')), '\n'.join(L)); print(json.dumps(dict(i=i, thm=BN + '.tube', group=q.get('group'), pc=c['pc'], h=c['h'], T=TT, G=G, exact=worst)), flush=True)
