import sys, os, json, cmath
from fractions import Fraction as Q
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import s0ex_twin as S
from s0ex_twin import add, sub, mul, neg, hi, lo, nub, quo, quoOK, cube, rng, P40, ONE
I_ = (0, P40, 0); TWO = (2 * P40, 0, 0)
def rI(d): return (-d[1], d[0], d[2])
def dbl(d): return add(d, d)
def qdr(d): return dbl(dbl(d))
def tpl(d): return add(dbl(d), d)
def mM(B): return rng((B[0] * B[0]) >> 40, ((B[1] * B[1]) >> 40) + 1)
def mA(B): return rng(B[2], B[3])
def mT(B): return rng(B[4], B[5])
def mP(A, T): return (3 * A[0], T[0], nub(3 * A[2], T[2]))
def mkCo(B):
    E, A, T = mM(B), mA(B), mT(B); Pd = mP(A, T); T1 = sub(ONE, mul(E, T)); om = sub(ONE, E); X = mul(E, A)
    g = mul(mul(mul(om, om), om), add(add(dbl(rI(Pd)), mul(E, sub(mul(T, T), rI(dbl(tpl(mul(A, T))))))), mul(mul(X, X), sub(dbl(rI(mul(T1, A))), tpl(mul(T, add(ONE, T1)))))))
    Tp = add(T1, I_); Tm = sub(T1, I_); Tp2 = mul(Tp, Tp); M2 = mul(om, add(ONE, X)); M3 = mul(om, sub(ONE, X))
    return dict(a4=mul(Tp2, mul(M2, M2)), q3=mul(Tp2, mul(E, M2)), a2=add(qdr(mul(Tp2, mul(E, E))), g), ep=dbl(mul(E, Tp)), b2=mul(M2, Tp), b3=mul(M3, Tm))
def evalF(C, u):
    u2 = mul(u, u); return add(add(mul(C['a4'], add(mul(u2, u2), dbl(u))), mul(C['q3'], add(qdr(mul(u2, u)), TWO))), mul(C['a2'], u2))
def dd(C, c, u):
    c2, u2, uc = mul(c, c), mul(u, u), add(u, c)
    return add(add(mul(C['a4'], add(mul(uc, add(u2, c2)), TWO)), qdr(mul(C['q3'], add(add(u2, mul(u, c)), c2)))), mul(C['a2'], uc))
def killOK(C, H): c = (H[0], H[1], 0); return H[2] * hi(dd(C, c, H)) + 1 <= lo(evalF(C, c)) * P40
def exOK(C, cx, cy, r, sl=1.0): return int(2 * hi(evalF(C, (cx, cy, 0))) * P40 * sl) + 1 <= r * lo(dd(C, (cx, cy, 0), (cx, cy, r)))
def inD(H, U, sl=0): dx, dy = H[0] - U[0], H[1] - U[1]; k = U[2] - H[2] - sl; return k >= 0 and dx * dx + dy * dy <= k * k
def subB(B, C): return C[0] <= B[0] and B[1] <= C[1] and C[2] <= B[2] and B[3] <= C[3] and C[4] <= B[4] and B[5] <= C[5]
def cen(d): return complex(d[0], d[1]) / P40
def wit(z): return (round(z.real * P40), round(z.imag * P40))
def nw(C, H):
    c = (H[0], H[1], 0); G = dd(C, c, H)
    if not quoOK(G) or cen(G) == 0: return None
    f = evalF(C, c); w = wit(cen(f) / cen(G)); return sub(c, quo(G, f, w)), w
def to3(C, W, w): return quo(C['b3'], neg(add(mul(C['b2'], W), C['ep'])), w)
def rootnear(B, z):
    s = (B[0] + B[1]) / 2 / P40; e = ((B[0] / P40) ** 2 + (B[1] / P40) ** 2) / 2; A = (B[2] + B[3]) / 2 / P40; T = (B[4] + B[5]) / 2 / P40
    tp = 1 - e * T + 1j; m2 = (1 - e) * (1 + e * A)
    G4 = (1 - e) ** 3 * (2j * (3 * A + 1j * T) + e * (T * T - 6j * A * T) + (e * A) ** 2 * (2j * (1 - e * T) * A - 3 * T * (2 - e * T)))
    a4 = tp * tp * m2 * m2; a3 = tp * tp * e * m2; a2 = 4 * tp * tp * e * e + G4
    F = lambda u: a4 * (u ** 4 + 2 * u) + a3 * (4 * u ** 3 + 2) + a2 * u * u
    D = lambda u: a4 * (4 * u ** 3 + 2) + 12 * a3 * u * u + 2 * a2 * u
    for _ in range(60):
        d = F(z) / D(z); z -= d
        if abs(d) < 1e-15: break
    return z
SL = 1 << 16
class Stuck(Exception): pass
def leaf(B, box, V2, V3):
    U = box['u']; C = mkCo(B); z = rootnear(B, cen(U)); cx, cy = wit(z); g = lo(dd(C, (cx, cy, 0), (cx, cy, 0)))
    if g < 1: return 'G small'
    f = hi(evalF(C, (cx, cy, 0))); r = int(2.04 * f * P40 / g) + 64
    for _ in range(12):
        if exOK(C, cx, cy, r, 1.01): break
        r = int(r * 1.04) + 16
    else: return 'no root test'
    W = (cx, cy, r)
    if not inD(W, V2, SL): return 'root disc not in V2'
    if not quoOK(C['b3']): return 'b3'
    w3 = wit(-(cen(C['b2']) * cen(W) + cen(C['ep'])) / cen(C['b3']))
    if not inD(to3(C, W, w3), V3, SL): return 'u3 disc not in V3'
    t = ('use', box); H = W; ws = []
    for k in range(4):
        if inD(H, U, max(SL, U[2] >> 10)):
            for q in reversed(ws): t = ('nw', q, t)
            return ('lf', cx, cy, r, w3, t)
        n = nw(C, H)
        if n is None: return 'no Newton step'
        if n[0][2] > .98 * H[2] and k: break
        H = n[0]; ws.append(n[1])
    return 'disc %.6f at distance %.6f does not fit in U %.6f' % (H[2] / P40, abs(cen(H) - cen(U)), U[2] / P40)
def overlap(B, C): return B[0] < C[1] and C[0] < B[1] and B[2] < C[3] and C[2] < B[3] and B[4] < C[5] and C[4] < B[5]
def width(B): return ((B[1] ** 2 - B[0] ** 2) / P40 ** 2 * 3, 3 * (B[3] - B[2]) / P40, (B[5] - B[4]) / P40)
def cut(B, k, m):
    a = list(B); b = list(B); a[2 * k + 1] = m; b[2 * k] = m; return tuple(a), tuple(b)
def tree(B, boxes, V2, V3, dep=0, bad=None):
    c = [b for b in boxes if overlap(B, b['bx'])]
    if not c: raise Stuck(('no base box', B))
    full = [b for b in c if subB(B, b['bx'])]; why = None
    for b in full:
        t = leaf(B, b, V2, V3)
        if not isinstance(t, str): return t
        why = t
    if full:
        if dep > 26: raise Stuck((why, B))
        w = width(B); k = max(range(3), key=lambda i: w[i]); m = (B[2 * k] + B[2 * k + 1]) // 2
        if not B[2 * k] < m < B[2 * k + 1]: raise Stuck((why, B))
    else:
        best = None
        for k in range(3):
            for m in {b['bx'][2 * k + j] for b in c for j in (0, 1)}:
                if B[2 * k] < m < B[2 * k + 1]:
                    cr = sum(1 for b in c if b['bx'][2 * k] < m < b['bx'][2 * k + 1]); l = sum(1 for b in c if b['bx'][2 * k + 1] <= m); bal = abs(2 * l - len(c)); v = (cr, bal, k, m)
                    if best is None or v < best: best = v
        if best is None: raise Stuck(('no cut plane', B))
        k, m = best[2], best[3]
    l, r = cut(B, k, m); d = dep + (1 if full else 0)
    return ('c' + 'sat'[k], m, tree(l, c, V2, V3, d), tree(r, c, V2, V3, d))
def fl(q): return q.numerator // q.denominator
def ce(q): return -((-q.numerator) // q.denominator)
def disc_in(d):
    x, y = round(d[0] * P40), round(d[1] * P40); return (x, y, fl(d[2] * P40 - abs(x - d[0] * P40) - abs(y - d[1] * P40)))
def pinB(p): return (fl(p[0] * P40), ce(p[1] * P40), fl(p[2] * P40), ce(p[3] * P40), fl(p[4] * P40), ce(p[5] * P40))
def build(f, boxes): return tree(pinB(f['pins']), boxes, disc_in(f['d2']), disc_in(f['d3']))
def z(n): return '(%d)' % n if n < 0 else str(n)
def lbx(b): return '⟨' + ', '.join(z(v) for v in b) + '⟩'
def txt(t):
    k = t[0]
    if k == 'use': return '.use %s %s' % (lbx(t[1]['bx']), lbx(t[1]['u']))
    if k == 'nw': return '.nw %s %s (%s)' % (z(t[1][0]), z(t[1][1]), txt(t[2]))
    if k == 'lf': return '.lf %s %s %d %s %s (%s)' % (z(t[1]), z(t[2]), t[3], z(t[4][0]), z(t[4][1]), txt(t[5]))
    return '.%s %s (%s) (%s)' % (k, z(t[1]), txt(t[2]), txt(t[3]))
def prf(t):
    k = t[0]
    if k == 'use': return '(%s %s)' % (t[1].get('conv', 'ex_of_box'), t[1].get('use', t[1]['thm']))
    if k == 'nw': return prf(t[2])
    if k == 'lf': return prf(t[5])
    return '⟨%s, %s⟩' % (prf(t[2]), prf(t[3]))
def leaves(t):
    k = t[0]
    if k == 'lf':
        q = t[5]; n = 0
        while q[0] == 'nw': q = q[2]; n += 1
        return [(q[1], n)]
    return leaves(t[2]) + leaves(t[3])
def q(v): return '(%s)' % v if v < 0 or v.denominator != 1 else str(v)
def emit(f, t, pkg='CSFRB', hyp=False):
    L = leaves(t); mods = sorted({b['mod'] for b, _ in L}); B = pinB(f['pins']); n = f['name']; hy = ''
    if hyp:
        ub = {b['thm']: b for b, _ in L}; nm = {k: 'h%d' % i for i, k in enumerate(sorted(ub))}; hy = ' '.join('(%s : BoxExcl %s %s)' % (nm[k], lbx(ub[k]['bx']), lbx(ub[k]['u'])) for k in sorted(ub)) + ' '; mods = ['S0EX.MainV1']
        for b, _ in L: b['use'] = nm[b['thm']]
    o = ['import CSFR.FieldV1'] + (['import CSFR.JointV1'] if any(b.get('conv') == 'ex_of_joint' for b, _ in L) else []) + ['import ' + m for m in mods] + ['', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', '',
      '/-! %s.%s (frgen_v1, csLean1 2026-12-23): root %s, %d base boxes, %d pieces. A field of an NP-C cell from the exclusion without classes. -/' % (pkg, n, f['root'], len(mods), len(L)), '', 'noncomputable section', '', 'namespace %s.%s' % (pkg, n), '',
      'open S0EX CSFR D3ASM1.Match D3ASM1.Core NPCOWN1.BoxForm', '', 'def B : BX := ' + lbx(B), 'def V2 : D := ' + lbx(disc_in(f['d2'])), 'def V3 : D := ' + lbx(disc_in(f['d3'])), 'def t : HT := ' + txt(t), '',
      'theorem chk : hchk t B V2 V3 = true := by decide +kernel', '',
      'theorem ok ' + hy + ': HasBox (LeadCoreSU 1) (PinBoxQ %s) (UDiscQ %s %s) :=' % (' '.join(q(v) for v in f['pins']), ' '.join(q(v) for v in f['d2']), ' '.join(q(v) for v in f['d3'])),
      '  hasBoxT t (B := B) (V2 := V2) (V3 := V3) (by decide +kernel) chk %s (by decide +kernel) (by decide +kernel)' % prf(t), '', 'end %s.%s' % (pkg, n), '', '#print axioms %s.%s.ok' % (pkg, n), '']
    return '\n'.join(o)
if __name__ == '__main__':
    boxes = [json.loads(l) for l in open(sys.argv[2])]; out = sys.argv[3]; os.makedirs(out, exist_ok=True)
    for b in boxes: b['bx'] = tuple(b['bx']); b['u'] = tuple(b['u'])
    for l in open(sys.argv[1]):
        p = l.rstrip('\n').split('\t')
        if len(p) < 14 or p[0].startswith('#') or p[0] == 'field': continue
        f = dict(name=p[0], root=p[1], pins=tuple(Q(v) for v in p[2:8]), d2=tuple(Q(v) for v in p[8:11]), d3=tuple(Q(v) for v in p[11:14]))
        bs = [b for b in boxes if b.get('row') in (None, p[0])]
        try: t = build(f, bs)
        except Stuck as x: print('%s\tSTUCK\t%s\t%s' % (p[0], x.args[0][0], ' '.join('%.6f' % (v / P40) for v in x.args[0][1]))); continue
        open('%s/%s.lean' % (out, p[0]), 'w').write(emit(f, t, hyp='hyp' in sys.argv[4:])); L = leaves(t); print('%s\tOK\tboxes %d\tpieces %d' % (p[0], len({b['thm'] for b, _ in L}), len(L)))
