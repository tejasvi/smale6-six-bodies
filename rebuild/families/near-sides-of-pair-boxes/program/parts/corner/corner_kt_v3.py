
0
import sys, os, json, importlib.util
from fractions import Fraction as Fr
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
def _load(name, path):
    sp = importlib.util.spec_from_file_location(name, path); m = importlib.util.module_from_spec(sp); sp.loader.exec_module(m); return m
XG = _load('xgq3', os.path.join(HERE, 'kit_corner', 'b3py', 'xgq_leaf_v3_copy.py'))
PF = _load('pf2', os.path.join(HERE, 'kit_corner', 'piece_full_v2.py'))
D = XG.D
def fl(x): return x.numerator // x.denominator
class No(Exception): pass


class EV:
    def __init__(s, l, h, F1, F2, F3, G3): s.l, s.h = l, h; s.F1, s.F2, s.F3, s.G3 = F1, F2, F3, G3; s.c = {}
    def powL(s, F, n):
        r = XG.gint(1) if n == 0 else F
        for _ in range(n - 1): r = XG.mul(r, F)
        return r
    def pwF(s, key, F, f, n):
        k = (key, f, n)
        if k in s.c: return s.c[k]
        if f == 0: r = s.powL(F, n)
        elif n <= 1: r = XG.gint(1) if n == 0 else F
        elif n % 2 == 0: x = s.pwF(key, F, f - 1, n // 2); r = XG.mul(x, x)
        else: r = XG.mul(s.pwF(key, F, f - 1, n - 1), F)
        s.c[k] = r; return r
    def pwC(s, n):
        k = ('C', n)
        if k not in s.c: s.c[k] = s.pwF(3, s.F3, 9, n // 2) if n % 2 == 0 else (s.G3 if n == 1 else XG.mul(s.pwF(3, s.F3, 9, n // 2), s.G3))
        return s.c[k]
    def mon(s, i, j, k):
        t = ('m', i, j, k)
        if t in s.c: return s.c[t]
        p1, p2 = lambda: s.pwF(1, s.F1, 9, i), lambda: s.pwF(2, s.F2, 9, j)
        if i == 0: r = s.pwC(k) if j == 0 else (p2() if k == 0 else XG.mul(p2(), s.pwC(k)))
        elif j == 0: r = p1() if k == 0 else XG.mul(p1(), s.pwC(k))
        else: r = XG.mul(p1(), p2()) if k == 0 else XG.mul(XG.mul(p1(), p2()), s.pwC(k))
        s.c[t] = r; return r
    def loN(s, i, j, k): return s.l[0] ** i * s.l[1] ** j * s.l[2] ** k // 2 ** (30 * max(0, i + j + k - 1))
    def hiN(s, i, j, k): return s.h[0] ** i * s.h[1] ** j * s.h[2] ** k // 2 ** (30 * max(0, i + j + k - 1)) + 1
    def scal(s, l, h, g):
        lo, hi = l * D // 2 ** 30, h * D // 2 ** 30 + 1; m = lo + hi
        return XG.GQ(0, [x * m // (2 * D) for x in g.a], [x * m // (2 * D) for x in g.b], (2 * hi * g.r + max(0, hi - lo) * g.U()) // (2 * D) + 21)
    def shN(s, i, j, k, g):
        if i + j + k == 0: return g
        h = s.hiN(i, j, k)
        if h <= 1048576: return s.scal(s.loN(i, j, k), h, g)
        return XG.mul(g, s.mon(i, j, k))
class MQ:
    __slots__ = ('e', 'g')
    def __init__(s, e, g): s.e, s.g = tuple(e), g
def madd(E, x, y):
    m = tuple(min(a, b) for a, b in zip(x.e, y.e)); d = lambda z: tuple(a - b for a, b in zip(z.e, m)); return MQ(m, XG.addE(E.shN(*d(x), x.g), E.shN(*d(y), y.g)))
def mneg(x): return MQ(x.e, XG.neg(x.g))
def msub(E, x, y): return madd(E, x, mneg(y))
def mmul(x, y): return MQ(tuple(a + b for a, b in zip(x.e, y.e)), XG.mul(x.g, y.g))
def minv(x): return MQ(tuple(-a for a in x.e), XG.inv(x.g))
def mint(n): return MQ((0, 0, 0), XG.gint(n))
def mono(i, j, k): return MQ((i, j, k), XG.gint(1))
def mok(x): return bool(XG.ok(x.g))
IQ = MQ((0, 0, 0), XG.cst(0, 0, D, 0))
def gconj(g): return XG.GQ(g.o, list(g.a), [-x for x in g.b], g.r)
def mconj(x): return MQ(x.e, gconj(x.g))
def lQ(g): return XG.lQ(g)
def uQ(g): return XG.uQ(g)


def qaP(c, h, p): A = [0] * 10; A[0], A[1] = fl((Fr(c) + Fr(h) * p[0]) / 16), fl(Fr(h) * p[3] / 16); return XG.GQ(0, A, [0] * 10, 2)
def cdP(c, h, p): A = [0] * 10; A[0], A[2] = fl((Fr(c) + Fr(h) * p[1]) / 16), fl(Fr(h) * p[4] / 16); return XG.GQ(0, A, [0] * 10, 2)
def tdP(c, h, p): A = [0] * 10; A[0], A[3] = fl((Fr(c) + Fr(h) * p[2]) / 16), fl(Fr(h) * p[5] / 16); return XG.GQ(0, A, [0] * 10, 2)
def l30(c, h, m, w): return max(0, fl((Fr(c) + Fr(h) * (m - w)) / 2 ** 34))
def h30(c, h, m, w): return max(0, fl((Fr(c) + Fr(h) * (m + w)) / 2 ** 34) + 1)
def evPc(box, p):
    (c0, h0), (c1, h1), (c2, h2) = box
    return EV((l30(c0, h0, p[0], p[3]), l30(c1, h1, p[1], p[4]), l30(c2, h2, p[2], p[5])), (h30(c0, h0, p[0], p[3]), h30(c1, h1, p[1], p[4]), h30(c2, h2, p[2], p[5])),
              qaP(c0, h0, p), cdP(c1, h1, p), XG.mul(tdP(c2, h2, p), tdP(c2, h2, p)), tdP(c2, h2, p))


def chart_R2em(E, X):
    xq = [MQ((0, 0, 0), X[j]) for j in range(6)]
    UA = madd(E, mmul(mono(3, 6, 0), xq[0]), mint(1))
    ok = mok(xq[1]) and mok(UA) and mok(mmul(xq[1], mono(1, 1, 0))) and mok(mmul(mono(2, 3, 0), xq[1]))
    if not ok: return None
    O = [mmul(mmul(mono(1, 1, 0), minv(UA)), IQ), minv(mmul(xq[1], mono(1, 1, 0))), mmul(minv(mmul(mono(2, 3, 0), xq[1])), xq[2]),
         mmul(mmul(mono(1, 1, 0), minv(xq[1])), xq[3]), mmul(minv(xq[1]), xq[5]), mmul(minv(xq[1]), xq[4])]
    return O, mono(2, 2, 0), mono(1, 2, 0)
SPEC = {
    'R272Appep': (3, 6, -1, [(-1, -1, None), (-2, -3, 2), (1, 1, 3), (0, 0, 5), (0, 0, 4)], (2, 2), (1, 2)),
    'Q24Aem': (6, 0, 1, [(0, 0, None), (5, 3, 2), (1, 1, 3), (7, 3, 5), (8, 4, 4)], (2, 2), (2, 0)),
    'Q24Aep': (6, 0, -1, [(0, 0, None), (5, 3, 2), (1, 1, 3), (7, 3, 5), (8, 4, 4)], (2, 2), (2, 0)),
    'R148Aem': (3, 0, 1, [(-1, 0, None), (-2, 0, 2), (1, 1, 3), (0, 0, 5), (0, 1, 4)], (2, 2), (1, 0)),
    'R148Aep': (3, 0, -1, [(-1, 0, None), (-2, 0, 2), (1, 1, 3), (0, 0, 5), (0, 1, 4)], (2, 2), (1, 0)),
}
def chart_uniform(key):
    aA, bA, sI, own, ue, ce = SPEC[key]
    def f(E, X):
        xq = [MQ((0, 0, 0), X[j]) for j in range(6)]
        UA = madd(E, mmul(mono(aA, bA, 0), xq[0]), mint(1))
        if not (mok(xq[1]) and mok(UA)): return None
        I = IQ if sI > 0 else mneg(IQ)
        O = [mmul(mmul(mono(1, 1, 0), minv(UA)), I)]
        for e0, e1, k in own:
            b = mmul(mono(e0, e1, 0), minv(xq[1]))
            O.append(b if k is None else mmul(b, xq[k]))
        return O, mono(ue[0], ue[1], 0), mono(ce[0], ce[1], 0)
    return f
FAM = {'R272App': (3, 6, [(-1, -1, None), (-2, -3, 2), (1, 1, 3), (0, 0, 5), (0, 0, 4)], (2, 2), (1, 2)),
       'Q24A': (6, 0, [(0, 0, None), (5, 3, 2), (1, 1, 3), (7, 3, 5), (8, 4, 4)], (2, 2), (2, 0)),
       'R148A': (3, 0, [(-1, 0, None), (-2, 0, 2), (1, 1, 3), (0, 0, 5), (0, 1, 4)], (2, 2), (1, 0)),
       'R124App': (3, 0, [(-1, -3, None), (-2, -3, 2), (1, 1, 3), (0, 0, 5), (0, -2, 4)], (2, 2), (1, 0))}
for _mx in ('mx2', 'mx3'):
    for _f, (_a, _b, _own, _ue, _ce) in FAM.items():
        for _e, _sI in (('em', 1), ('ep', -1)):
            SPEC['%s%s%s' % (_mx, _f, _e)] = (_a, _b, _sI, _own, _ue, _ce)
CHARTS = {'ChartSNCmx1R272Appem': chart_R2em}
for _k in SPEC: CHARTS[('ChartSNC' + _k) if _k.startswith('mx') else ('ChartSNCmx1' + _k)] = chart_uniform(_k)


CLS = 'mix2'
CONJ = False
def hiQ(E, i, j, k):
    i, j, k = max(i, 0), max(j, 0), max(k, 0)
    return Fr(1) if i + j + k == 0 else Fr(E.hiN(i, j, k), 2 ** 30)
def chain(E, O, U, Cd, sd):
    one = mint(1); td = mono(0, 0, 1); it = mmul(IQ, td)
    sq = lambda x: mmul(x, x); cb = lambda x: mmul(mmul(x, x), x); sg = (lambda x: mneg(x)) if sd else (lambda x: x)
    Pl, Mi = madd(E, one, it), msub(E, one, it)
    if CLS == 'mix2': P2 = madd(E, mmul(Pl, mmul(U, O[0])), Mi); Cq = mmul(Cd, Mi)
    elif CLS == 'mix1': P2 = madd(E, mmul(Mi, mmul(U, O[0])), Pl); Cq = mmul(Cd, Mi)
    else: P2 = mmul(madd(E, mmul(U, O[0]), one), Mi); Cq = mmul(Cd, Pl)
    n = {}
    n['okCq'] = mok(Cq)
    if not (mok(O[0]) and mok(O[1]) and mok(U) and n['okCq']): return None, 'ok y0/y1/U/Cq'
    R = mmul(P2, minv(Cq)); RR = mmul(R, R)
    if not mok(RR): return None, 'ok RR'
    X2 = mmul(O[0], O[0]); X3 = mmul(X2, minv(RR))
    D25 = minv(O[1]); D35 = mmul(O[2], minv(O[1]))
    D12 = sg(mmul(O[3], minv(O[1]))); D13 = sg(mmul(O[5], minv(O[1]))); D23 = sg(mmul(O[4], minv(O[1])))
    Rho2 = minv(U); Rho3 = mmul(Cd, minv(U))
    FA = msub(E, one, mmul(X2, sq(D25))); FB = msub(E, one, mmul(X3, sq(D35))); FAB = msub(E, mmul(X2, sq(D25)), mmul(X3, sq(D35)))
    Dd = msub(E, cb(D25), cb(D35)); FADd = mmul(FA, Dd)
    for nm, F in (('FA', FA), ('FB', FB), ('FAB', FAB), ('Dd', Dd), ('FADd', FADd)):
        if not mok(F): return None, 'ok ' + nm
    T1A = mneg(mmul(mmul(D12, sq(D25)), minv(FA))); T1B = mneg(mmul(mmul(D13, sq(D35)), minv(FB)))
    TAB = mneg(mmul(mmul(D23, mmul(sq(D25), sq(D35))), minv(FAB)))
    R5 = mmul(madd(E, msub(E, T1A, T1B), TAB), minv(Dd))
    Im1 = mmul(madd(E, msub(E, mmul(cb(D35), T1A), mmul(cb(D25), T1B)), TAB), minv(Dd))
    R5b = mmul(msub(E, TAB, T1B), minv(Dd))
    W = mmul(mneg(mmul(D12, cb(D35))), mmul(madd(E, sq(D25), Rho2), minv(FADd)))
    Em = madd(E, madd(E, madd(E, madd(E, W, mmul(R5b, madd(E, one, mmul(Rho2, D25)))), mmul(Rho3, D13)), mmul(mmul(Rho2, Rho3), D23)), mmul(mmul(Rho3, R5), D35))
    Sf = madd(E, madd(E, madd(E, one, Rho2), Rho3), R5)
    Xu = mmul(U, O[0])
    if CLS == 'mix2': D1 = madd(E, Mi, mmul(it, Xu)); D2 = madd(E, Mi, Xu)
    elif CLS == 'mix1': D1 = madd(E, it, mmul(Mi, Xu)); D2 = madd(E, one, mmul(Mi, Xu))
    else: D1 = msub(E, Xu, it); D2 = msub(E, one, mmul(it, Xu))
    return dict(R5=R5, Im1=Im1, Em=Em, Sf=Sf, D1=D1, D2=D2), ''
def chk_core(E, O, U, Cd, sd, T):
    N, why = chain(E, O, U, Cd, sd)
    if N is None: return None, why
    R5, Im1, Em, Sf, D1, D2 = N['R5'], N['Im1'], N['Em'], N['Sf'], N['D1'], N['D2']
    for nm, F in (('Sf', Sf), ('Im1', Im1), ('D1', D1), ('D2', D2)):
        if not lQ(F.g) > 0: return None, 'lQ ' + nm
    e1 = tuple(a - b for a, b in zip(R5.e, Sf.e)); e3 = tuple(3 * a - 5 * b - c for a, b, c in zip(Em.e, Sf.e, Im1.e))
    if min(e1) < 0: return None, 'exp r5/Sf %s' % (e1,)
    if min(e3) < 0: return None, 'exp Em %s' % (e3,)
    if D1.e != D2.e: return None, 'exp D1 D2'
    R1 = hiQ(E, *e1) * uQ(R5.g) / lQ(Sf.g)
    R3 = hiQ(E, *e3) * uQ(Em.g) ** 3 / (lQ(Sf.g) ** 5 * lQ(Im1.g))
    tlo, thi = Fr(E.l[2], 2 ** 30), Fr(E.h[2], 2 ** 30)
    if tlo <= 0: return None, 'tlo 0'
    def croot_dn(x):
        v = Fr(int(float(x) ** (1 / 3) * 2 ** 24), 2 ** 24)
        while v ** 3 > x: v -= Fr(1, 2 ** 24)
        return v
    def croot_up(x):
        v = Fr(int(float(x) ** (1 / 3) * 2 ** 24) + 1, 2 ** 24)
        while v ** 3 < x: v += Fr(1, 2 ** 24)
        return v
    tl, tau = croot_dn(tlo), croot_up(thi)
    if not tl > 0: return None, 'tl'
    x = (1 - tau ** 2 / 3) - Fr(2, 3) * ((1 + tau ** 2) / tl) * R1
    if not (x > 0 and R3 * (1 + 1 / T) < x ** 3 * T ** 2): return None, 'light5 own x=%.3g R1=%.3g R3=%.3g' % (float(x), float(R1), float(R3))
    lim = min(lQ(D2.g) / uQ(D1.g), lQ(D1.g) / uQ(D2.g), 1 / thi)
    tf = croot_dn(lim)
    if not tf > 0: return None, 'tf'
    xf = (1 - Fr(1, 57)) - Fr(2, 3) * (Fr(20, 19) / tf) * R1
    if not (xf > 0 and R3 * (1 + 1 / T) < xf ** 3 * T ** 2): return None, 'light5 foreign'
    if not (thi * tf ** 3 <= 1 and uQ(D1.g) * tf ** 3 <= lQ(D2.g) and uQ(D2.g) * tf ** 3 <= lQ(D1.g) and tl ** 3 <= tlo and thi <= tau ** 3): return None, 'cert'
    return dict(T=str(T), tl=str(tl), tau=str(tau), tf=str(tf), R1=float(R1), R3=float(R3), x=float(x)), ''

def chk_piece(box, polys, rin, chart, sd, T, p):
    if not (p[3] > 0 and p[4] > 0 and p[5] > 0): return None, 'pc'
    E = evPc(box, p)
    P = tuple(p)
    X = [PF.pieceB(XG, 0, 0, 0, polys[j][0], polys[j][1], rin[j], rin[6 + j], P) for j in range(6)]
    r = CHARTS[chart](E, X)
    if r is None: return None, 'ownOK'
    O, U, Cd = r
    if CONJ: O = [mconj(o) for o in O]
    return chk_core(E, O, U, Cd, sd, T)

def half(p, ax, s):
    m, h = list(p[:3]), list(p[3:])
    m[ax] = m[ax] + h[ax] / 2 * s; h[ax] = h[ax] / 2
    return tuple(m + h)

def main():
    secf, side, outf = sys.argv[1:4]
    TCUT = int(sys.argv[4]) if len(sys.argv) > 4 else 12
    T = Fr(sys.argv[5]) if len(sys.argv) > 5 else Fr(10000)
    DMAX = int(sys.argv[6]) if len(sys.argv) > 6 else 6
    chart = sys.argv[7] if len(sys.argv) > 7 else 'ChartSNCmx1R272Appem'
    sec = open(secf).read()
    polys, rin, box = XG.parse(sec)
    qc = Fr(-1) + Fr(2, 2 ** TCUT)
    root = (Fr(0), Fr(0), (1 + qc) / 2, Fr(1), Fr(1), (1 - qc) / 2)
    sd = side == 'B'
    stats = dict(leaves=0, open=0, why={})
    def solve(p, d):
        c, why = chk_piece(box, polys, rin, chart, sd, T, p)
        if c is not None:
            stats['leaves'] += 1; return ['leaf', c]
        if d >= DMAX:
            stats['open'] += 1; stats['why'][why] = stats['why'].get(why, 0) + 1; return ['open', why]
        best = None
        for ax in (0, 1, 2):
            a, b = solve_try(p, ax, d)
            if a is not None: return ['node', ax, a, b]
        ax = d % 3
        return ['node', ax, solve(half(p, ax, -1), d + 1), solve(half(p, ax, 1), d + 1)]
    def solve_try(p, ax, d):
        ca, wa = chk_piece(box, polys, rin, chart, sd, T, half(p, ax, -1))
        cb, wb = chk_piece(box, polys, rin, chart, sd, T, half(p, ax, 1))
        if ca is not None and cb is not None:
            stats['leaves'] += 2; return ['leaf', ca], ['leaf', cb]
        return None, None
    tree = solve(root, 0)
    res = dict(sec=os.path.basename(secf), side=side, chart=chart, TCUT=TCUT, qc=str(qc), T=str(T), box=[list(map(str, b)) for b in box], tree=tree, **stats)
    json.dump(res, open(outf, 'w'))
    print(json.dumps(dict(side=side, leaves=stats['leaves'], open=stats['open'], why=stats['why'])))

if __name__ == '__main__':
    main()
