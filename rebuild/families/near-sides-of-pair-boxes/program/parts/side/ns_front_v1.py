0
import sys, os, json, math, cmath
from fractions import Fraction as Fr
sys.dont_write_bytecode = True
B = 'ROOT/'
_a = sys.argv; sys.argv = ['x']
sys.path.insert(0, B + 'forms/py')
import twin_forms_v1 as T
sys.argv = _a
XG, KT, EN, MQ, M, W, inv = T.XG, T.KT, T.EN, T.MQ, T.M, T.W, T.inv
PF = KT.PF; D = 1 << 60
OWN = {0: 'mix2', 1: 'mix1', 2: 'mix3'}


def digs(n, k, wd):
    0
    o = []
    for _ in range(k):
        d = n & ((1 << wd) - 1); n >>= wd; o.append(-(d >> 1) if d & 1 else d >> 1)
    return o


def load(tube):
    f = B + 'tubes/cert_%s.json' % tube
    if not os.path.exists(f):
        import glob
        f = glob.glob(B + 'more_tubes/out_%s_*_h1.0/cert_%s.json' % (tube, tube))[0]
    C = json.load(open(f)); wd = C['wd']; n_ = C['DC']
    ts = [tuple(t) for t in C['ts6']] if 'ts6' in C else sorted([(a, b, c) for a in range(n_ + 1) for b in range(n_ + 1 - a) for c in range(n_ + 1 - a - b)], key=lambda t: (sum(t), tuple(-x for x in t)))
    C.setdefault('bundle', tube.replace('C0000', 'B000'))
    dR = [dict(zip(ts, digs(int(s[0][0]), len(ts), wd))) for s in C['cen_st']]; dI = [dict(zip(ts, digs(int(s[0][1]), len(ts), wd))) for s in C['cen_st']]
    box = [(int(p[0][1]), int(p[1][1])) for p in C['pcs']]
    return dict(tube=tube, cls=C.get('cls', 0), ts=ts, dR=dR, dI=dI, rR=[int(x) for x in C['radN'][:12]], rI=[int(x) for x in C['radN'][12:]], box=box, C=C)


def gq(A, Bq, r): return XG.GQ(0, A, Bq, r)


class Piece:
    def __init__(s, tb, P, cub=False, fold=False):
        s.tb, s.P, s.cub, s.fold = tb, tuple(Fr(x) for x in P), cub, fold
        s.K = [PF.pieceB(XG, 0, 0, 0, tb['dR'][l], tb['dI'][l], tb['rR'][l], tb['rI'][l], s.P) for l in range(12)]
        G = s.K[11]; s.S = XG.cst(0, 0, 0, 0)
        if fold:
            n = XG.uQ(G) * D * D; s.rho = math.isqrt(-((-n.numerator) // n.denominator)) + 1
        else:
            d = [complex(Fr(G.a[i], D), Fr(G.b[i], D)) for i in range(10)]; x0 = cmath.sqrt(d[0]); x = [x0] + [0] * 9
            for i in (1, 2, 3): x[i] = d[i] / (2 * x0)
            for n, (i, j) in zip((4, 5, 6, 7, 8, 9), ((1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3))): x[n] = (d[n] - (x[i] * x[j] * (1 if i == j else 2))) / (2 * x0)
            s.S = gq([round(z.real * D) for z in x], [round(z.imag * D) for z in x], 0)
            l = XG.lQ(s.S); u = XG.uQ(XG.addE(XG.mul(s.S, s.S), XG.neg(G)))
            if l <= 0: raise EN.Fail('root form')
            q = u * D / l; s.rho = -((-q.numerator) // q.denominator)

        (c0, h0), (c1, h1), (c2, h2) = tb['box']; p = s.P; E = KT.evPc(tb['box'], p)
        s.l3 = s.h3 = 0
        if cub:
            lo, hi = (Fr(c2) + Fr(h2) * (p[2] - p[5])) * 2 ** 26, (Fr(c2) + Fr(h2) * (p[2] + p[5])) * 2 ** 26
            r = lambda n: int(round(n ** (1 / 3)))
            def cb(n):
                x = max(0, r(float(n)))
                while x ** 3 > n: x -= 1
                while (x + 1) ** 3 <= n: x += 1
                return x
            s.l3 = 0 if lo <= 0 else cb(lo // 1); s.h3 = cb(-((-hi) // 1)) + 1
            cG = XG.cst(0, (s.l3 + s.h3) << 29, 0, (s.h3 - s.l3) << 29)
            E = KT.EV((E.l[0], E.l[1], s.l3), (E.h[0], E.h[1], s.h3), E.F1, E.F2, XG.mul(cG, cG), cG)
        s.E = E

    def U(s, m):
        if s.fold: return XG.cst(0, 0, 0, s.rho)
        g = gq(list(s.S.a), list(s.S.b), s.S.r + s.rho); return XG.neg(g) if m else g

    def member(s, m):
        z = lambda g: M(MQ((0, 0, 0), g)); K, U = s.K, s.U(m); ad = lambda i, j: z(XG.addE(K[i], XG.mul(K[j], U)))
        return dict(al=z(K[0]), ph=ad(1, 7), ep=z(XG.addE(K[2], U)), ya=ad(3, 8), yb=ad(4, 9), yd=ad(5, 10))

    def IN(s, m, sd):
        0
        T.M.E = s.E; F = s.member(m); cls = OWN[s.tb['cls']]; mono = lambda *e: M(KT.mono(*e))
        td = mono(0, 0, 3) if s.cub else mono(0, 0, 1); one = W(1); it = M(KT.IQ) * td; Pl, Mi = one + it, one - it; Uq, Cq = mono(2, 2, 0), mono(0, 1, 0)
        iAl = inv(F['al']); o0 = mono(1, 1, 0) * iAl; o1 = mono(0, -1, 0) * inv(F['al'] * (F['ph'] * F['ep'])); P2, Cc = chP(cls, Pl, Mi, Uq * o0, one, Cq)
        o2 = -((P2 * inv(Cc)) * inv(Cq * F['ep'])); o3 = (mono(1, 1, 0) * F['ya']) * iAl; o5 = (mono(1, 0, 0) * F['yb']) * inv(F['al'] * F['ep'])
        return dict(E=s.E, O=[o0, o1, o2, o3, F['yd'], o5], U=Uq, Cd=Cq, td=td, sd=sd, cls=cls)


def chP(cls, Pl, Mi, Xu, one, Cd):
    if cls == 'mix2': return Pl * Xu + Mi, Cd * Mi
    if cls == 'mix1': return Mi * Xu + Pl, Cd * Mi
    return (Xu + one) * Mi, Cd * Pl


def bf(I):
    0
    T.M.E = I['E']; O, U, Cd, td, sd, cls = I['O'], I['U'], I['Cd'], I['td'], I['sd'], I['cls']; one = W(1); it = M(KT.IQ) * td; sg = (lambda z: -z) if sd else (lambda z: z); Pl, Mi = one + it, one - it
    P2, Cq = chP(cls, Pl, Mi, U * O[0], one, Cd)
    R = P2 * inv(Cq); x2 = O[0] * O[0]; x3 = x2 * inv(R * R); iy1 = inv(O[1]); d25 = iy1; d35 = O[2] * iy1; d12, d13, d23 = sg(O[3] * iy1), sg(O[5] * iy1), sg(O[4] * iy1); sq = lambda z: z * z; cb = lambda z: (z * z) * z; rho2 = inv(U); rho3 = Cd * rho2
    X2D, X3D = x2 * sq(d25), x3 * sq(d35); FA, FB, FAB = one - X2D, one - X3D, X2D - X3D; Dd = cb(d25) - cb(d35); T1A, T1B, TAB = -((d12 * sq(d25)) * inv(FA)), -((d13 * sq(d35)) * inv(FB)), -((d23 * (sq(d25) * sq(d35))) * inv(FAB)); iD = inv(Dd); inv(FA * Dd)
    R5 = ((T1A - T1B) + TAB) * iD; Im1 = ((cb(d35) * T1A - cb(d25) * T1B) + TAB) * iD
    m1 = inv(Im1); m5 = R5 * m1; m2 = rho2 * m1; m3 = rho3 * m1; c12, c13, c23, c25, c35 = map(cb, (d12, d13, d23, d25, d35)); y2, y3 = inv(X2D), inv(X3D); S4 = (((one + rho2) + rho3) + R5) * m1; Y1 = (m2 * c12) * (x2 - y2) + (m3 * c13) * (x3 - y3); Yc = ((Y1 * S4 + m1) + m2 * y2) + m3 * y3
    B_ = dict(m1=m1, m2=m2, m3=m3, m5=m5, c12=c12, c13=c13, c23=c23, c25=c25, c35=c35, d12=d12, d13=d13, d23=d23, d25=d25, d35=d35, x2=x2, x3=x3, y2=y2, y3=y3, o2=one - x2, o3=one - x3, x23=x2 - x3, A2=one - y2, A3=one - y3, Dy=y2 - y3, Y1=Y1, Yc=Yc,
              z2=-(Cd * x3), a2=inv(O[0]), a3=R * inv(O[0]), dc1=c13 - c12, dc5=-Dd)
    return B_, dict(R5=R5, Im1=Im1, uy0=U * O[0], R=R)


def small(I):
    T.M.E = I['E']; o = []
    for x in (I['td'], I['U'] * I['O'][0]):
        e = x.x.e; o.append(all(k >= 0 for k in e) and Fr(KT.hiQ(I['E'], *e)) * XG.uQ(x.x.g) <= Fr(1, 8))
    return all(o)


def value(m, x):
    0
    g = m.x.g; e = m.x.e; u = x[3:]; mo = [1, u[0], u[1], u[2], u[0] * u[0], u[0] * u[1], u[0] * u[2], u[1] * u[1], u[1] * u[2], u[2] * u[2]]
    v = sum(complex(g.a[i], g.b[i]) * mo[i] for i in range(10)) / D; s = x[0] ** e[0] * x[1] ** e[1] * x[2] ** e[2]; return v * s, g.r / D * s



z_ = PF.z_
def gq_lean(g): return '⟨%s, %s, %d⟩' % (z_(g.o), ', '.join('%s, %s' % (z_(a), z_(b)) for a, b in zip(g.a, g.b)), g.r)
def pl_lean(pc):
    I = PF.ip2_of(pc.P, pc.tb['ts']); b = lambda x: 'true' if x else 'false'
    return '⟨%s, %s,\n  [%s],\n  %s, %d, %s, %s, %d, %d⟩' % (PF.ip_lean(I), PF.tab2_lean(I, pc.tb['ts']), ',\n   '.join(gq_lean(g) for g in pc.K), gq_lean(pc.S), pc.rho, b(pc.fold), b(pc.cub), pc.l3, pc.h3)
def tq_lean(tb):
    f = lambda d: '[%s]' % ', '.join('((%d, %d, %d), %s)' % (t + (z_(d[t]),)) for t in tb['ts']); (c0, h0), (c1, h1), (c2, h2) = tb['box']
    n = lambda L: '(fun l => ([%s] : List ℕ).getD l 0)' % ', '.join(map(str, L)); q = lambda L: '(fun l => ([%s] : List (List ((ℕ × ℕ × ℕ) × ℤ))).getD l [])' % ',\n   '.join(f(d) for d in L)
    return '⟨.%s, false, %d, %d, %d, %d, %s, %d, fun _ => 0, fun _ => 0, fun _ => 0,\n  %s,\n  %s,\n  %s,\n  %s⟩' % (OWN[tb['cls']], c0, h0, c1, h1, z_(c2), h2, q(tb['dR']), q(tb['dI']), n(tb['rR']), n(tb['rI']))


if __name__ == '__main__':
    tube, side = sys.argv[1:3]; P = [Fr(x) for x in sys.argv[3:9]]; opt = sys.argv[9:]
    tb = load(tube); print(tube, 'class', tb['cls'], 'own', OWN[tb['cls']], 'box', [(float(Fr(c, 2 ** 64)), float(Fr(h, 2 ** 64))) for c, h in tb['box']], 'monomials', len(tb['ts']), 'radii', ['%.1e' % (r / 2 ** 64) for r in tb['rR']])
    pc = Piece(tb, P, 'cub' in opt, 'fold' in opt); rr = lambda g: g.r / max(1, math.hypot(g.a[0], g.b[0])); sp = lambda g: sum(math.hypot(g.a[i], g.b[i]) for i in range(1, 10)) / max(1, math.hypot(g.a[0], g.b[0]))
    print('forms: centre, relative radius, relative spread'); [print('  y%-2d %s %.1e %.1e' % (l, complex(g.a[0], g.b[0]) / D, rr(g), sp(g))) for l, g in enumerate(pc.K)]
    print('  root S', complex(pc.S.a[0], pc.S.b[0]) / D, 'rho %.2e' % (pc.rho / D), 'l3 h3', pc.l3 / 2 ** 30, pc.h3 / 2 ** 30)
    for m in (False, True):
        try:
            I = pc.IN(m, side == 'B'); BB, X = bf(I); print('member', m, 'okA True smallOK', small(I)); print('  ' + '  '.join('%s %.1e|%.1e' % (k, rr(v.x.g), sp(v.x.g)) for k, v in BB.items()))
        except EN.Fail as e: print('member', m, 'FAIL', e, T.bad[-1:])
