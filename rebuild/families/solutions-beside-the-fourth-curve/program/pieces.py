"""pieces.py: the 36 special solutions as roots: the files SPG.H<cell> and SPG.Q<cell>_z<label>.

For every box of a special solution (special.py) a second, small certificate with the two unknowns a2 and g = x2 - x3 (rows.rows_two), the test that |g|^(1/2) stays below the ball radius qe of the box (ball), and the numbers u2 .. u6 of the solution as rectangles (record), computed from the rectangles of the seven unknowns.
SPG.H<cell>: one rectangle H for a2 that holds the branch rectangle Rb of the count and the rectangles of a2 of all boxes of all special solutions of the cell, 2^56 units wider; at every place of the cell the equation for a2 has at most one root in it.
data/hulls.tsv: cell, number of labels, the box of the count (six ends), H, Rb."""
from fractions import Fraction
from math import copysign, sqrt
import rows
from library_hypot import cabs
from cert import S, System, lines, zl, z, bx, HEAD
PROG, OUT = rows.rows_two()
# rectangles (lower and upper end of the real part, of the imaginary part) with ends rounded outwards, the operations of the Lean module SPG.NumV1
fl = lambda n: n // S; ce = lambda n: -((-n) // S); lo4 = lambda a, b, c, d: min(a * c, a * d, b * c, b * d); hi4 = lambda a, b, c, d: max(a * c, a * d, b * c, b * d)
of = lambda b: (b[0] - b[2], b[0] + b[2], b[1] - b[3], b[1] + b[3]); neg = lambda r: (-r[1], -r[0], -r[3], -r[2]); add = lambda r, s: tuple(x + y for x, y in zip(r, s)); sub = lambda r, s: add(r, neg(s)); one = (S, S, 0, 0); sign = lambda b, r: r if b else neg(r); rz = lambda r: '⟨%s⟩' % ', '.join(z(v) for v in r)
def mul(a, b): return (fl(lo4(a[0], a[1], b[0], b[1]) - hi4(a[2], a[3], b[2], b[3])), ce(hi4(a[0], a[1], b[0], b[1]) - lo4(a[2], a[3], b[2], b[3])), fl(lo4(a[0], a[1], b[2], b[3]) + lo4(a[2], a[3], b[0], b[1])), ce(hi4(a[0], a[1], b[2], b[3]) + hi4(a[2], a[3], b[0], b[1])))
mx = lambda r: max(abs(r[0]), abs(r[1])) + max(abs(r[2]), abs(r[3])); lo = lambda r: max(r[0], -r[1], r[2], -r[3])
def div(x, y): xr, xi, yr, yi = x[0] + x[1], x[2] + x[3], y[0] + y[1], y[2] + y[3]; n = yr * yr + yi * yi; c = ((xr * yr + xi * yi) * S // n, (xi * yr - xr * yi) * S // n); assert lo(y) > 0; r = mx(sub(x, mul((c[0], c[0], c[1], c[1]), y))) * S // lo(y) + 1; return (c[0] - r, c[0] + r, c[1] - r, c[1] + r)
def record(kind, b, B):
    R = [of(x) for x in B]; G = sub(mul(R[1], R[1]), one); Gh = add(mul(G, R[3]), one); ka = mul(R[1], R[0]); ka2 = mul(ka, ka)
    if kind == 'E': G2 = mul(G, G); m = mul(mul(G2, G), R[3]); d2 = mul(add(R[1], mul(R[1], m)), R[2]); d3 = mul(R[2], add(one, m)); n3 = mul(mul(ka2, mul(R[0], R[0])), add(div(one, add(R[1], one)), mul(R[1], mul(G2, R[3])))); return [div(R[0], d2), neg(div(n3, d3)), R[4], R[5], div(R[6], ka2)]
    d = mul(sign(b, Gh), add(R[2], one))
    if kind == 'Da': return [div(R[0], d), div(mul(mul(sign(b, mul(ka2, ka)), R[3]), one), Gh), R[4], R[5], R[6]]
    return [neg(div(mul(sign(b, mul(ka2, R[0])), R[3]), Gh)), div(neg(ka), d), R[4], R[5], R[6]]


# Double precision in single real steps. Complex numbers are pairs. Products, quotients, powers, the absolute value and the square root of complex numbers are written out here,
# so that the last digit does not depend on the compiler or on the mathematical library of a machine; + - * / and the real square root are the same everywhere.
def cadd(a, b): return a[0] + b[0], a[1] + b[1]
def csub(a, b): return a[0] - b[0], a[1] - b[1]
def cmul(a, *f):
    """the product from left to right; a factor may be a real number"""
    for b in f: a = (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]) if isinstance(b, tuple) else (a[0] * b, a[1] * b)
    return a
def cdiv(a, b):
    """quotient by the method of R. L. Smith (Algorithm 116, Communications of the ACM, 1962)"""
    if abs(b[0]) >= abs(b[1]): r = b[1] / b[0]; d = b[0] + b[1] * r; return (a[0] + a[1] * r) / d, (a[1] - a[0] * r) / d
    r = b[0] / b[1]; d = b[0] * r + b[1]; return (a[0] * r + a[1]) / d, (a[1] * r - a[0]) / d
def csqrt(a):
    """the root with positive real part, s = ((|x| + |a|) / 2)^(1/2) and |y| / (2 s) for a = x + i y; cabs, the absolute value, is the one of the C library that wrote the files first"""
    s = sqrt((abs(a[0]) + cabs(a)) / 2.0); d = abs(a[1]) / (2.0 * s); return (s, copysign(d, a[1])) if a[0] >= 0 else (d, copysign(s, a[1]))
def seed(pc, a):
    """approximate a2 and g at the centre and the inverse of the derivative, in double precision"""
    r2, d, s = [v / S for v in pc]; r3 = r2 + d; t = float(Fraction(s) ** 3); cc = (1.0, -t); one_ = (1.0, 0.0); two = lambda x: (2.0 * x[0], 2.0 * x[1]); plus = lambda r, x: (r + x[0], x[1])
    P_ = lambda a: cadd((1.0, t), cmul(cc, r2, a)); k3 = cmul(cc, r3); k3 = cmul(k3, k3); slope = lambda a, P: cadd(cadd(cmul(two(a), P, P), cmul(two(plus(r2, cmul(a, a))), P, cc, r2)), cmul(two(a), r3, k3))
    for _ in range(40):
        P = P_(a); F = cadd(cmul(plus(r2, cmul(a, a)), P, P), cmul(a, a, r3, k3)); da = cdiv(F, slope(a, P)); a = csub(a, da)
        if cabs(da) < 1e-16 * cabs(a): break
    P = P_(a); Hg = cmul(a, a, P, P); g = cdiv(csub(cmul(P, P), cmul(a, a, k3)), Hg); Ha = csub(cadd(cmul(two(g), a, P, P), cmul(two(g), a, a, P, cc, r2)), csub(cmul(two(P), cc, r2), cmul(two(a), k3))); Fa = slope(a, P)
    return a, g, [[cdiv(one_, Fa), (0.0, 0.0)], [cdiv((-Ha[0], -Ha[1]), cmul(Fa, Hg)), cdiv(one_, Hg)]]
def small(c):
    """the certificate with two unknowns on the box of c"""
    a, g, Y = seed(c['pc'], (c['B'][0][0] / S, c['B'][0][1] / S)); I_ = lambda x: (round(x[0] * S), round(x[1] * S)); x0 = [I_(a), I_(g)]; y0 = [[I_(y) for y in r] for r in Y]
    s = System(PROG, OUT, c['pc'], c['h'], x0, y0); rad = s.radii(); assert rad is not None, 'no radii'; return dict(pc=c['pc'], h=c['h'], qe=c['qe'], x0=x0, y0=y0, rad=rad, B=s.rectangles(rad), s=s, ball=False)
def ball(g, qe):
    """1 the simple test, 2 the sharper one of SPG.Ball2V1, 0 none holds"""
    X, Y = abs(g[0]) + g[2], abs(g[1]) + g[3]
    if (X ** 2 + Y ** 2) * S * S <= qe ** 4: return 1
    return 2 if X * S <= qe ** 2 and Y ** 2 * S * S <= 4 * qe ** 2 * (qe ** 2 - X * S) else 0


def hull_text(cell, n, box, H, Rb):
    c = cell.replace('-', 'm'); w = ' '.join(z(v) for v in box)
    return '\n'.join(['import SPG.UniqV1', '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', '', "/-! written by spg_emit_v2.py (degB2f1h1b): core cell %s, branch 2: one rectangle `H` with the branch rectangle and all rectangles of `a2` of the pieces of the %s inside; at every place of the cell the quartic has at most one root in it. Box = the count's box minus 2^100 -/" % (cell, n), '', 'namespace SPG.H%s' % c, '', 'open FE1S GCHS GCHN', '', 'def H : RZ := %s' % rz(H), '/-- the branch rectangle `Rb` minus the offset -/', 'def Rb0 : RZ := %s' % rz(Rb), 'theorem hRb : leB Rb0 H = true := by decide +kernel', 'theorem ok : uniqB %s H = true := by decide +kernel' % w,
        'theorem uniq {r2 r3 s : ℝ} (a2 : ((%d : ℤ) : ℝ) ≤ r2 * 18446744073709551616) (b2 : r2 * 18446744073709551616 ≤ ((%d : ℤ) : ℝ)) (a3 : ((%d : ℤ) : ℝ) ≤ r3 * 18446744073709551616) (b3 : r3 * 18446744073709551616 ≤ ((%d : ℤ) : ℝ))' % tuple(box[:4]), '    (as : ((%d : ℤ) : ℝ) ≤ s * 18446744073709551616) (bs : s * 18446744073709551616 ≤ ((%d : ℤ) : ℝ)) (a b : ℂ) (ha : H.mem a) (hb : H.mem b)' % tuple(box[4:]), '    (fa : rG0 r2 ((r3 : ℂ) - r2) s a = 0) (fb : rG0 r2 ((r3 : ℂ) - r2) s b = 0) : a = b := uniq_of ok a2 b2 a3 b3 as bs ha hb fa fb', '', 'end SPG.H%s' % c, '', '#print axioms SPG.H%s.uniq' % c]) + '\n'
def text(module, cell, label, source, certs, partner, isdense):
    """certs = the certificates of this label, partner = those of the label with the other sign of d12 (needed for the kinds Fa, Fb only), source = the module whose boxes these are"""
    kd = {'Fa': 'Da', 'Fb': 'Db'}.get(certs[0]['kind'], certs[0]['kind']); sg = certs[0]['sg']; b = sg > 0 or kd == 'E'; bo = 'true' if b else 'false'; cl = cell.replace('-', 'm'); KD = {'E': '.D1 true', 'Da': '.D2 %s' % bo, 'Db': '.C %s' % bo}[kd]; U = {'E': 'uSE', 'Da': 'uSDa %s' % bo, 'Db': 'uSDb %s' % bo}[kd]; OK = {'E': 'okSE', 'Da': 'okSDa %s' % bo, 'Db': 'okSDb %s' % bo}[kd]; HAS = {'E': 'has_SE', 'Da': 'has_SDa', 'Db': 'has_SDb'}[kd]; T = []; sharp = set()
    for k, c in enumerate(certs):
        r = small(c); BA, BG = r['B']; B = c['B']; F = c['kind'][0] == 'F'; p = 'g%d' % k; a = (p,)
        if F:
            BP = partner[k]['B']; c_ = csqrt((BG[0] / S, BG[1] / S)); cx, cy = round(c_[0] * S), round(c_[1] * S); pt = (cx, cx, cy, cy); rq = (mx(sub(of(BG), mul(pt, pt))) * S + lo(pt) - 1) // lo(pt); RQ = (cx - rq, cx + rq, cy - rq, cy + rq)
            half = lambda BB, s_: (lambda R_, z_: ([R_[0], R_[1], z_[4] if s_ > 0 else neg(z_[4]), mul(RQ, z_[5]), mul(RQ, z_[6])] if kd == 'Da' else [R_[0], R_[1], mul(RQ, z_[4]), z_[5] if s_ > 0 else neg(z_[5]), mul(RQ, z_[6])]))(record(kd, b, BB), [of(x) for x in BB])
            hull = lambda u, v: tuple(f(x, y) for f, x, y in zip((min, max, min, max), u, v)); RC = [hull(u, v) for u, v in zip(half(B, 1), half(BP, -1))]; RA = hull(of(B[0]), of(BP[0]))
        else: t = ball(BG, c['qe']); assert t, 'the ball is too small'; sharp |= {k} if t == 2 else set(); RC = record(kd, b, B); RA = of(B[0])
        T += ['/-! piece %d -/' % k] + lines(p, r, 'progG', 'outG', isdense) + ['theorem %s_tube : TubeG %s_pc %s_h %s_BA %s_BG :=' % (a * 5), '  tubeG_of K9 K6 K6 K3 K9_lok K6_lok rfl rfl rfl %s %s (by norm_num) (by norm_num) (by norm_num) %s_rR %s_rI rfl rfl %s_nw.1 %s_nw.2 %s_BA %s_BG %s_ok' % ((' '.join(z(v) for v in c['pc']), ' '.join(z(v) for v in c['h'])) + a * 7)]
        if not F: T += ['theorem %s_ball2 : ballB2 %s_BG %s_qe = true := by decide +kernel' % (a * 3), 'theorem %s_W : WOf %s_BG %s_qe := wOf2 %s_ball2' % (a * 4)] if k in sharp else ['theorem %s_ball : ballB %s_BG %s_qe = true := by decide +kernel' % (a * 3)]
        d = 'noncomputable def' if isdense else 'def'; T += ['%s B%d : List (ℤ × ℤ × ℕ × ℕ) := [%s]' % (d, k, ', '.join(bx(x) for x in B)), '%s rec%d : Rec := ⟨%s, %s⟩' % (d, k, KD, ', '.join(rz(x) for x in RC)), '%s ra%d : RZ := %s' % (d, k, rz(RA)), 'theorem %s_H : (leB (rzOf %s_BA) SPG.H%s.H && leB ra%d SPG.H%s.H) = true := by decide +kernel' % (p, p, cl, k, cl)]
        if F: T += ['/-- one root of `g` (centre, half side) and the partner\'s rectangles (label %d, box %d) -/' % (label ^ 1, k), '%s rq%d : RZ := sqR %s %s %d' % (d, k, z(cx), z(cy), rq), '%s BP%d : List (ℤ × ℤ × ℕ × ℕ) := [%s]' % (d, k, ', '.join(bx(x) for x in BP)), 'theorem %s_rq : rqB %s_BG %s %s %d = true := by decide +kernel' % (p, p, z(cx), z(cy), rq), 'theorem rec%d_ok : okS%s %s B%d BP%d rq%d rec%d = true := by decide +kernel' % (k, c['kind'], bo, k, k, k, k),
            'theorem ra%d_ok : (leB (rz B%d 0) ra%d && leB (rz BP%d 0) ra%d) = true := by decide +kernel' % (k, k, k, k, k), 'theorem hra%d {z : ℕ → ℂ} (hz : InB7 B%d z) : ra%d.mem (z 0) := mem_leB ((Bool.and_eq_true _ _).mp ra%d_ok).1 (mem_ra hz)' % (k, k, k, k), 'theorem hraP%d {z : ℕ → ℂ} (hz : InB7 BP%d z) : ra%d.mem (z 0) := mem_leB ((Bool.and_eq_true _ _).mp ra%d_ok).2 (mem_ra hz)' % (k, k, k, k), '']
        else: T += ['theorem rec%d_ok : %s B%d rec%d = true := by decide +kernel' % (k, OK, k, k), 'theorem hrec%d {z : ℕ → ℂ} (hz : InB7 B%d z) (q : ℂ) : rec%d.Has (%s q z) ∧ ra%d.mem (z 0) := ⟨%s rec%d_ok hz q, mem_ra hz⟩' % (k, k, k, U, k, HAS, k), '']
    n = len(certs); FK = any(c['kind'][0] == 'F' for c in certs); j = lambda f: ', '.join(f % ((k,) * f.count('%d')) for k in range(n)); d = 'noncomputable def' if isdense else 'def'
    head = ['import SPG.H%s' % cl] + (['import SPG.NumFV1'] if FK else []) + (['import SPG.Ball2V1'] if sharp else []) + ['import MixTMKitLok192V1'] + (['import CVF1.LCB.DenseV5', 'import CVF1.LCB.FastEV1'] if isdense else []) + HEAD + ['/-! written by spg_emit_v2.py (degB2f1h1b): core cell %s, special zero %d (kind %s, sign %+d), the %d pieces of %s in the same order: a2, g, ball, record of kind %s -/' % (cell, label, kd, sg, n, source, KD), '', 'namespace %s' % module, '', 'noncomputable section', '', 'open MixTM5 MixTMC6 MixTMS MixTMKitsW192 GCHS GCHN FE1S', '']
    tail = ['/-- the pieces of this zero, in the order of `%s.pieces`: records, rectangles of `a2`, boxes, ball radii, rectangles of `g` -/' % source, d + ' recs : List Rec := [%s]' % j('rec%d'), d + ' ras : List RZ := [%s]' % j('ra%d'), d + ' boxes : List (List ℤ × List ℤ) := [%s]' % j('(g%d_pc, g%d_h)'), d + ' qes : List ℕ := [%s]' % j('g%d_qe'), d + ' BGs : List (ℤ × ℤ × ℕ × ℕ) := [%s]' % j('g%d_BG'), '', 'end', '', 'end %s' % module, '']
    return '\n'.join(head + T + tail + ['#print axioms %s.g%d_tube\n#print axioms %s.g%d_%s\n#print axioms %s.%s%d%s' % (module, k, module, k, 'rq' if certs[k]['kind'][0] == 'F' else 'ball2' if k in sharp else 'ball', module, 'rec' if certs[k]['kind'][0] == 'F' else 'hrec', k, '_ok' if certs[k]['kind'][0] == 'F' else '') for k in range(n)]) + '\n'
