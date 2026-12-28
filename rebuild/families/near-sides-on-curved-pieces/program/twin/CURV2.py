import sys
_A = sys.argv[1:]; sys.argv = ['x']; B_ = __import__('near_home').TWIN
exec(compile(open(B_ + 'TREE.py').read().split("\nif __name__ == '__main__':")[0].replace('AA = _TA; N.ORDER[:]', 'AA = ["x"]; N.ORDER[:]'), 'TREE', 'exec'))
import numpy as np
from math import comb
REGS, CUR, D = [], [0], 1 << 60
XG, KT, PF = NS['XG'], NS['KT'], NS['PF']; _ad, _mu, _ng, _iv, _uQ, _lQ = XG.addE, XG.mul, XG.neg, XG.inv, XG.uQ, XG.lQ
_sb = lambda a, b: _ad(a, _ng(b)); _ceil = lambda q: -((-q.numerator) // q.denominator); _gq = lambda a, b, r: XG.GQ(0, a, b, r); _c0 = lambda g: _gq(list(g.a), list(g.b), 0); _grow = lambda g, r: _gq(list(g.a), list(g.b), g.r + r); _disc = lambda r: XG.cst(0, 0, 0, r)
_one, _zero = XG.gint(1), XG.gint(0)
_pc, _md = {}, {}

def loc(P):

    k = (CUR[0],) + tuple(P[1:3]) + tuple(P[4:6]); r = _pc.get(k)
    if r is None:
        c = {}; cC, ct, hC, ht = (Fr(x) for x in k[1:])
        for (a, b), f in REGS[CUR[0]][2].items():
            for i in range(a + 1):
                for j in range(b + 1): c[i, j] = c.get((i, j), 0) + f * comb(a, i) * cC ** (a - i) * hC ** i * comb(b, j) * ct ** (b - j) * ht ** j
        g = lambda i, j: c.get((i, j), Fr(0)); r = (g(0, 0), g(1, 0), g(0, 1), g(2, 0), g(1, 1), g(0, 2), sum(abs(v) for (i, j), v in c.items() if i + j > 2)); len(_pc) > 4000 and _pc.clear(); _pc[k] = r
    return r

class SB:
    __slots__ = ('al', 'be', 'ga', 'a', 'b', 'c', 'ep', 'LL', 'NN')
    def __init__(s, v): s.al, s.be, s.ga, s.a, s.b, s.c, s.ep = v; s.LL = abs(s.al) + abs(s.be) + abs(s.ga); s.NN = abs(s.a) + abs(s.b) + abs(s.c) + s.ep
    def lean(s): return '(some ⟨%s⟩)' % ', '.join('%d' % x if x >= 0 else '(%d)' % x for x in (s.al, s.be, s.ga, s.a, s.b, s.c, s.ep))

def sub(s, g):

    o = []; al, be, ga, a, b, c = s.al, s.be, s.ga, s.a, s.b, s.c; E2 = D * D
    for A in (g.a, g.b):
        _, x1, x2, x3, x4, x5, x6, x7, x8, x9 = A
        o.append([A[0], al * x1 // D, x2 + be * x1 // D, x3 + ga * x1 // D, al * al * x4 // E2, (2 * al * be * x4 + al * x5 * D) // E2, (2 * al * ga * x4 + al * x6 * D) // E2, x7 + (be * be * x4 + (be * x5 + a * x1) * D) // E2,
            x8 + (2 * be * ga * x4 + (ga * x5 + be * x6 + b * x1) * D) // E2, x9 + (ga * ga * x4 + (ga * x6 + c * x1) * D) // E2])
    m = lambda i: abs(g.a[i]) + abs(g.b[i])
    return XG.GQ(g.o, o[0], o[1], g.r + ((m(1) * s.ep + (m(5) + m(6)) * s.NN) // D + m(4) * ((2 * s.LL + s.NN) * s.NN) // E2 + 20))

Q34 = 1 << 28
def mode(P):

    k = (CUR[0],) + tuple(P); r = _md.get(k)
    if r is not None: return r
    lo, hi, _ = REGS[CUR[0]]; f0, s1, s2, a, b, c, R = loc(P); w = abs(s1) + abs(s2) + abs(a) + abs(b) + abs(c) + R; Z, h = f0 + Fr(P[0]), Fr(P[3]) + w; bl, bh = Z - h, Z + h
    if bl > hi or bh < lo: r = ('out',)
    elif bl < lo or bh > hi:
        x, y = max(bl, lo), min(bh, hi); x, y = Fr(math.floor(x * Q34), Q34), Fr(math.ceil(y * Q34), Q34)
        if x == y: y += Fr(1, Q34)
        r = ('flat', ((x + y) / 2, Fr(P[1]), Fr(P[2]), (y - x) / 2, Fr(P[4]), Fr(P[5])), None)
    else:
        m0, h0 = Fr(round(Z * Q34), Q34), Fr(math.ceil(h * Q34) + 1, Q34); v = [round(x / h0 * D) for x in (Fr(P[3]), s1, s2, a, b, c)]; e = abs(Z - m0) + sum(abs(x - Fr(q) * h0 / D) for x, q in zip((Fr(P[3]), s1, s2, a, b, c), v)) + R
        s = SB(v + [_ceil(Fr(e * D / h0))]); assert s.LL + s.NN <= D; r = ('curv', (m0, Fr(P[1]), Fr(P[2]), h0, Fr(P[4]), Fr(P[5])), s)
    len(_md) > 4000 and _md.clear(); _md[k] = r; return r

def fs(m, g): return g if m[0] == 'flat' else sub(m[2], g)

_oB, _oE, _oq, _oc, _ot, INNER = PF.pieceB, KT.evPc, KT.qaP, KT.cdP, KT.tdP, [False]
def _pieceB(XG_, o, ep, en, dR, dI, rR, rI, P):
    m = mode(P)
    if m[0] == 'out': raise EN.Fail('out')
    return fs(m, _oB(XG_, o, ep, en, dR, dI, rR, rI, m[1]))
def _lin(old):
    def f(c, h, p):
        if INNER[0]: return old(c, h, p)
        m = mode(p); return fs(m, old(c, h, m[1]))
    return f
def evB(box, m):
    INNER[0] = True
    try: return _oE(box, m[1])
    finally: INNER[0] = False
PF.pieceB, KT.qaP, KT.cdP, KT.tdP = _pieceB, _lin(_oq), _lin(_oc), _lin(_ot)

def _q27(pc, U):
    P = pc.P; m = mode(P); q = np.array([float(x) for x in P[:3]]) + np.array([float(x) for x in P[3:]]) * U
    if m[0] == 'flat': q[:, 0] = float(m[1][0]) + float(m[1][3]) * U[:, 0]
    else:
        ph = 0.0
        for (i, j), f in REGS[CUR[0]][2].items(): ph = ph + float(f) * q[:, 1] ** i * q[:, 2] ** j
        q[:, 0] = ph + float(P[0]) + float(P[3]) * U[:, 0]
    return q
NS['_Q27'] = _q27

class PN:
    __slots__ = ('x0', 'x1', 'x2', '_l', '_v')
    def __init__(s, a, b, c): s.x0, s.x1, s.x2, s._l, s._v = a, b, c, None, None
class PairStep:

    def lin(s, a):
        if a._l is None: a._l = _ad(a.x0, _mu(a.x1, s.Ud))
        return a._l
    def val(s, a):
        if a._v is None: a._v = _ad(s.lin(a), _mu(a.x2, s.dd))
        return a._v
    def mul(s, a, b): m = _mu(a.x1, b.x1); return PN(_ad(_mu(a.x0, b.x0), _mu(m, s.Dc)), _ad(_mu(a.x0, b.x1), _mu(a.x1, b.x0)), _ad(m, _ad(_mu(a.x2, s.val(b)), _mu(s.lin(a), b.x2))))
    def sm(s, g, a): return PN(_mu(g, a.x0), _mu(g, a.x1), _mu(g, a.x2))
    def add(s, a, b): return PN(_ad(a.x0, b.x0), _ad(a.x1, b.x1), _ad(a.x2, b.x2))
    def sub(s, a, b): return PN(_sb(a.x0, b.x0), _sb(a.x1, b.x1), _sb(a.x2, b.x2))
    def csub(s, g, a): return PN(_sb(g, a.x0), _ng(a.x1), _ng(a.x2))
    def subc(s, a, g): return PN(_sb(a.x0, g), a.x1, a.x2)

    def __init__(s, pc, kS, o):
        X = NS['ctx'](pc, kS[0]); s.kS = kS; R, Nn = NS['row']('al', X, dict(al=kS[0], ph=_zero, ya=_zero, yb=_zero, yd=_zero, ep=_zero), o['al']); l = _lQ(Nn)
        if l <= 0: raise EN.Fail('pair al')
        s.alS, s.alr = o['al'], _ceil(Fr(_uQ(R) * D / l)); al = _grow(s.alS, s.alr); X = NS['ctx'](pc, al); z, C, c, v2, C2, C3, z3, c2, Q, al2, Q2 = (X[k] for k in ('z', 'C', 'c', 'v2', 'C2', 'C3', 'z3', 'c2', 'Q', 'al2', 'Q2'))
        x = _uQ(kS[11]) * D * D; r = math.isqrt(_ceil(Fr(x))); r += r * r < x; s.rt = r; dr = _disc(r); Lph, Lya, Lyb, Lyd = (_ad(kS[i], _mu(kS[j], dr)) for i, j in ((1, 7), (3, 8), (4, 9), (5, 10))); Ap, Dc = o['Ap'], o['Dc']; e2 = _sb(kS[2], Ap)
        s.rU = _ceil(Fr(_uQ(_ad(dr, e2)) * D)); s.r0 = _ceil(Fr(_uQ(_ad(_sb(kS[11], Dc), _ad(_mu(_mu(XG.gint(2), dr), e2), _mu(e2, e2)))) * D)); s.Dc, s.Ud, s.dd = Dc, _disc(s.rU), _disc(s.r0)
        P1 = PN(Ap, _one, _zero); P2 = s.mul(P1, P1); P3 = s.mul(P2, P1); mul, sm = s.mul, s.sm; sq = lambda a: mul(a, a); cb = lambda a: mul(sq(a), a); T = []
        def solve(A, Bf, E, Nv):
            l = _lQ(Nv)
            if l <= 0 or not XG.ok(Nv): raise EN.Fail('pair row')
            t = _ceil(Fr(_uQ(s.lin(E)) * D / l)); T.append(t); return PN(_grow(A, t), Bf, _mu(E.x2, _iv(Nv)))
        Kf = s.csub(Q, sm(_mu(_mu(c, al), C3), P3)); cn = PN(o['Aph'], o['Bph'], _zero); sv = s.val(cn); E1 = s.csub(c, mul(cb(cn), Kf)); N1 = _mu(_ad(_ad(_mu(Lph, Lph), _mu(Lph, sv)), _mu(sv, sv)), s.val(Kf)); Y1 = solve(o['Aph'], o['Bph'], E1, N1); ph2 = sq(Y1)
        Na = sm(_sb(al2, v2), s.subc(sm(_mu(C2, v2), mul(ph2, P2)), _one)); cn = PN(o['Aya'], o['Bya'], _zero); Y2 = solve(o['Aya'], o['Bya'], s.csub(al2, mul(sq(cn), Na)), _mu(_ad(Lya, s.val(cn)), s.val(Na)))
        Nb = sm(_sb(Q2, _mu(_mu(C2, v2), c2)), s.subc(sm(v2, ph2), _one)); cn = PN(o['Ayb'], o['Byb'], _zero); Y3 = solve(o['Ayb'], o['Byb'], s.csub(Q2, mul(sq(cn), Nb)), _mu(_ad(Lyb, s.val(cn)), s.val(Nb)))
        Nd = sm(_sb(Q2, _mu(C2, _mu(c2, al2))), s.csub(_one, sm(C2, P2))); cn = PN(o['Ayd'], o['Byd'], _zero); Y4 = solve(o['Ayd'], o['Byd'], s.csub(Q2, mul(sq(cn), Nd)), _mu(_ad(Lyd, s.val(cn)), s.val(Nd)))
        mm = sm(_mu(v2, v2), ph2); Ya = sm(_mu(z3, _mu(C3, c2)), cb(Y2)); Yd = sm(_mu(al2, al), cb(Y4)); G = mul(sm(z3, s.csub(Q2, sm(_mu(C2, c2), mm))), cb(Y3)); A5 = s.sub(mul(Ya, sm(C2, mm)), sm(Q2, Yd)); B5 = s.sub(sm(_mu(c2, al2), Yd), sm(al2, Ya))
        E5 = s.add(mul(s.add(mul(A5, P2), B5), P1), G); l = _lQ(E5.x2)
        if l <= 0: raise EN.Fail('pair d')
        rd = _ceil(Fr(_uQ(s.lin(E5)) * D / l)); s.T = T; rr = lambda t, Y: _ceil(Fr(t + _uQ(Y.x2) * rd)); K = [None] * 12; K[0] = al; K[1] = _grow(o['Aph'], rr(T[0], Y1)); K[2] = Ap; K[3] = _grow(o['Aya'], rr(T[1], Y2)); K[4] = _grow(o['Ayb'], rr(T[2], Y3))
        K[5] = _grow(o['Ayd'], rr(T[3], Y4)); K[6] = _zero; K[7], K[8], K[9], K[10] = o['Bph'], o['Bya'], o['Byb'], o['Byd']; K[11] = _grow(Dc, rd); s.K = K

def _nodes(pc):

    p, q = [NS['_VAL'](pc, neg) for neg in (False, True)]; u = (p[:, 2] - q[:, 2]) / 2; o = {}
    f = lambda y: (lambda c: _gq([round(float(z.real) * D) for z in c], [round(float(z.imag) * D) for z in c], 0))(NS['AM'] @ y)
    for n, j in (('ph', 1), ('ya', 3), ('yb', 4), ('yd', 5)): o['A' + n] = f((p[:, j] + q[:, j]) / 2); o['B' + n] = f((p[:, j] - q[:, j]) / (2 * u))
    o['Ap'] = f((p[:, 2] + q[:, 2]) / 2); o['Dc'] = f(u * u); o['al'] = f((p[:, 0] + q[:, 0]) / 2); return o

def root_form(G):

    d = [complex(Fr(G.a[i], D), Fr(G.b[i], D)) for i in range(10)]; x0 = cmath.sqrt(d[0]); x = [x0] + [0] * 9
    if x0 == 0: raise EN.Fail('root form')
    for i in (1, 2, 3): x[i] = d[i] / (2 * x0)
    for n, (i, j) in zip((4, 5, 6, 7, 8, 9), ((1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3))): x[n] = (d[n] - (x[i] * x[j] * (1 if i == j else 2))) / (2 * x0)
    S = _gq([round(z.real * D) for z in x], [round(z.imag * D) for z in x], 0); l = _lQ(S); u = _uQ(_ad(_mu(S, S), _ng(G)))
    if l <= 0: raise EN.Fail('root form')
    return S, _ceil(Fr(u * D / l))

_PX0, FOLDNOW, _pcache = NS['Piece'], [False], {}
class PieceC(_PX0):
    def __init__(s, tb, P, cub=True, fold=False):
        s.tb, s.P, s.cub = tb, tuple(Fr(x) for x in P), True; k = (CUR[0],) + s.P; s.fold = FOLDNOW[0]
        if k not in _pcache: len(_pcache) > 60 and _pcache.clear(); _pcache[k] = s._base()
        b = _pcache[k]
        if isinstance(b, EN.Fail): raise EN.Fail(*b.args)
        s.m, s.K0, s.st, s.E, s.g8, s.l3, s.h3 = b; s.K = s.st.K
        if s.fold: n = _uQ(s.K[11]) * D * D; s.S = XG.cst(0, 0, 0, 0); r = math.isqrt(_ceil(Fr(n))); s.rho = r + (r * r < n)
        else: s.S, s.rho = root_form(s.K[11])

    def _base(s):
        try:
            tb, P, m = s.tb, s.P, mode(s.P)
            if m[0] == 'out': raise EN.Fail('out')
            K0 = [_oB(XG, 0, 0, 0, tb['dR'][l], tb['dI'][l], tb['rR'][l], tb['rI'][l], m[1]) for l in range(12)]; kS = [fs(m, g) for g in K0]; (c0, h0), (c1, h1), (c2, h2) = tb['box']; Ev = evB(tb['box'], m)
            lo, hi = (Fr(c2) + Fr(h2) * (P[2] - P[5])) * 2 ** 26, (Fr(c2) + Fr(h2) * (P[2] + P[5])) * 2 ** 26
            def cb(n):
                x = max(0, int(round(float(n) ** (1 / 3))))
                while x ** 3 > n: x -= 1
                while (x + 1) ** 3 <= n: x += 1
                return x
            l3 = 0 if lo <= 0 else cb(lo // 1); h3 = cb(-((-hi) // 1)) + 1; cG = XG.cst(0, (l3 + h3) << 29, 0, (h3 - l3) << 29); F1, F2, G3 = fs(m, Ev.F1), fs(m, Ev.F2), fs(m, cG); t = KT.tdP(c2, h2, P); g8 = None
            if l3 > 0:
                a = [x / D for x in t.a]; x0 = a[0] ** (1 / 3); x3 = a[3] / (3 * x0 * x0); x9 = (a[9] - 3 * x0 * x3 * x3) / (3 * x0 * x0); S = XG.GQ(0, [round(8 * v * D) for v in (x0, 0, 0, x3, 0, 0, 0, 0, 0, x9)], [0] * 10, 0)
                R = _ad(_mu(_mu(S, S), S), _ng(_mu(XG.gint(512), t))); u, l = _uQ(R), _lQ(S); r = _ceil(Fr(4 * u * D / (3 * l * l))); g8 = (S, r); g = XG.GQ(0, list(S.a), [0] * 10, S.r + r)
            else: g = _mu(XG.gint(8), G3)
            E = KT.EV((Ev.l[0], Ev.l[1], 8 * l3), (Ev.h[0], Ev.h[1], 8 * h3), F1, F2, _mu(g, g), g); s.S = XG.cst(0, 0, 0, 0); fo = s.fold; s.fold = True; o = _nodes(s); s.fold = fo; return m, K0, PairStep(s, kS, o), E, g8, l3, h3
        except EN.Fail as ex: return ex
XT, _otd = [False], _PX0.td
def _td(s):
    if not XT[0]: return _otd(s)
    c2, h2 = s.tb['box'][2]; return NS['M'](NS['MQ']((0, 0, 0), KT.tdP(c2, h2, s.P)))
PieceC.td = _td
NS['Piece'] = PieceC

def _CEN(P): m = mode(P); return (m[1][0], Fr(P[1]), Fr(P[2]))
assert _s2.count("zip(P[:3], tb['box'])") == 1
exec(compile(_s2.replace("zip(P[:3], tb['box'])", "zip(_CEN(P), tb['box'])"), 'piece_b_curv', 'exec'))
exec(compile(open(B_ + 'alpha_lean_v1.py').read(), 'alpha_lean', 'exec'))
if os.environ.get('WORDS', '0') in ('1', '2'):
    _pb_old = piece_b; _s2 = _s2.replace("zip(P[:3], tb['box'])", "zip(_CEN(P), tb['box'])"); exec(compile(open(B_ + 'root0_form_v4.py').read(), 'root0_form', 'exec')); _pb_new = piece_b
    if os.environ.get('SEGA', '0') == '1':

        def segA(E, b3, V3, V4, sg):
            tot = Fr(0)
            for f, n in ((b3, 0), (V3, 3), (V4, 4)):
                l = MI.reL(sg['d'], f['g'])
                if not MI.tmOK(E, l, f['i'], f['j'], f['k'], n, sg): return False
                tot += MI.tm(E, l, f['i'], f['j'], f['k'], n, sg)
            return sg['lo'][3] > 0 and sg['hi'][3] > 0 and tot > 0
        _l2 = _lb
        for _o, _n, _c in (
            ("    def chain(test, zs_of, exps, xl, xu, e, depth):\n", "    b3F = G.get('b3')\n    def segAof(p, q, xm):\n        zs = [val(b3F), val(V3) * xm ** 3, val(V4) * xm ** 4]; z = sum(zs)\n        if z == 0: return None\n        u = z.conjugate() / abs(z); nb = max(range(3), key=lambda n: abs(zs[n])); f, w = ((b3F, 0), (V3, 3), (V4, 4))[nb]\n        s_ = dict(lo=p, hi=q, isB=False, d=(round(2 ** 20 * u.real), round(2 ** 20 * u.imag)), R=(f['i'] + w * p[0], f['j'] + w * p[1], f['k'] + w * p[2]))\n        return s_ if segA(E, b3F, V3, V4, s_) else None\n    def chain(test, zs_of, exps, xl, xu, e, depth, first=False):\n", 1),
            ("    def chain2(test, zs_of, exps, xl, xu, e, depth):\n", "    def chain2(test, zs_of, exps, xl, xu, e, depth, first=False):\n", 1),
            ("            if s is not None and test(s): return [s]\n            if k == 0: return None\n            r = math.sqrt", "            if s is not None and test(s): return [s]\n            if first and b3F is not None:\n                s = segAof(p, q, math.sqrt(float(p[3]) * float(q[3])) * mon(e))\n                if s is not None: return [s]\n            if k == 0: return None\n            r = math.sqrt", 1),
            ("            if s is not None and test(s): return [s]\n            if k == 0: return None\n            m = mo_of", "            if s is not None and test(s): return [s]\n            if first and b3F is not None:\n                s = segAof(p, q, math.sqrt(vm(p) * vm(q)))\n                if s is not None: return [s]\n            if k == 0: return None\n            m = mo_of", 1),
            ("zB, eB, J['x1'], J['x4'], e2, 4)", "zB, eB, J['x1'], J['x4'], e2, 4, first=True)", 1),
            ("zB, eB, J['x1'], J['x4'], e2, 5)", "zB, eB, J['x1'], J['x4'], e2, 5, first=True)", 1)):
            assert _l2.count(_o) == _c, (_o[:60], _l2.count(_o)); _l2 = _l2.replace(_o, _n)
        exec(compile(_l2, 'label_b with first-equation segments', 'exec'))
        _o = "cone=cone_forms(A, LL_, Z))"; assert _s4.count(_o) == 1
        exec(compile(_s4.replace(_o, "cone=cone_forms(A, LL_, Z), b3=js((Z['b'] * Z['b']) * Z['b']))"), 'piece_b with b^3', 'exec')); _pb_new = piece_b
        _o = "dict(t0=js(t0), t1=js(t1), T2b=T2b, T3b=T3b)"; assert _s2.count(_o) == 1
        exec(compile(_s2.replace(_o, "dict(t0=js(t0), t1=js(t1), T2b=T2b, T3b=T3b, b3=js((Z['b'] * Z['b']) * Z['b']))"), 'older piece_b with b^3', 'exec')); _pb_old = piece_b
        piece_b = _pb_new
    if os.environ.get('WORDS') == '2':
        def piece_b(tb, P, side, m, first=False, info=None, **k):
            i1 = {}; r = _pb_old(tb, P, side, m, first=first, info=i1, **k)
            if not (r[0] and all(x[2] for x in r[0])):
                i1 = {}; r2 = _pb_new(tb, P, side, m, first=first, info=i1, **k)
                if r2[0] and all(x[2] for x in r2[0]): r = r2
                else: r = r2
            if info is not None: info.update(i1)
            return r
_close, _fm, EXTT = close, {}, os.environ.get('EXTT', '0') == '1'
if os.environ.get('NOREF', '1') == '1':
    for _i in range(len(ORD)): ORD[_i] = []
    N.ORDER[:] = []

def close_fold(P, side, lim=.12):

    FOLDNOW[0] = True; od = list(N.ORDER); N.ORDER[:] = []; rh = 9.
    try:
        pc = NS['Piece'](TB, list(P), True); T.M.E = pc.E; rh = float(pc.rho) / D
        if rh > lim: return False, 'fold radius %.2f' % rh, rh
        F, st = NS['refine'](pc, False, [])
        try:
            if sgn(NS['bfS'](pc, F, side == 'B')[0].x.g): return True, 'FS', 0
        except EN.Fail: pass
        res, fb = piece_b(TB, list(P), side, False, first=True, info={}); op = [x for x in res if not x[2]]
        return (True, 'FL' + fb + ' ' + '/'.join(sorted(set(x[4]['way'] for x in res))), 0) if not op else (False, 'fold open ' + str(op[0][3])[:24], rh)
    except EN.Fail as ex: return False, 'fold fail ' + str(ex), rh
    except (ZeroDivisionError, OverflowError, ValueError, KeyError, IndexError) as ex: return False, 'fold num ' + type(ex).__name__, rh
    finally: FOLDNOW[0] = False; N.ORDER[:] = od

def close(P, side, m):
    if mode(P)[0] == 'out': return True, 'out', 0
    r = _close(P, side, m)
    if r[0] or os.environ.get('FOLD', '1') != '1': return r
    k = (CUR[0], tuple(P), side)
    if k not in _fm: len(_fm) > 300 and _fm.clear(); _fm[k] = close_fold(P, side)
    f = _fm[k]
    if f[0]: return f
    if EXTT:
        XT[0] = True
        try: r2 = _close(P, side, m)
        finally: XT[0] = False
        if r2[0]: return True, 'X' + r2[1], 0
        if r2[2] < r[2]: r = r2
    if r[1] in ('fail root form', 'fail ok', 'fail no network') and f[2] < .12: return (False, r[1] + ' / ' + f[1], 30 + 60 * f[2]) + tuple(r[3:])
    return r

_bc = best_cut
def best_cut(P, op, side, par=()):

    if Fr(P[2]) - Fr(P[5]) <= -1 and any('theta^3' in str(x[1]) for x in par): return (0, 2), 2, [(Q, [close(Q, side, bool(m)) for m in op]) for Q in (half(P, 2, -1), half(P, 2, 1))]
    if os.environ.get('CUTT', '1') != '1': return _bc(P, op, side, par)
    r, w = widths(P), [float(x) for x in P[3:]]; axes = [a for a in range(3) if not GUARD or r[a] * (GUARD if a == 2 else GUARDZ) >= max(w[b] for b in range(3) if b != a)] or [0, 1, 2]
    kids = {ax: [(Q, [close(Q, side, bool(m)) for m in op]) for Q in (half(P, ax, -1), half(P, ax, 1))] for ax in axes}
    ncl = {a: sum(x[0] for _, c in k for x in c) for a, k in kids.items()}; tot = {a: sum(x[2] for _, c in k for x in c) for a, k in kids.items()}; mx = max(ncl.values()); cand = [a for a in axes if ncl[a] == mx]; dr = [x[3] for x in par if len(x) > 3 and x[3]] if DIRC else []
    if mx == 0 and min(x[2] for k in kids.values() for _, c in k for x in c) >= 20: ax = min(axes, key=lambda a: (tot[a], -a))
    elif dr and len(cand) > 1: ax = max(cand, key=lambda a: sum(v[a] for v in dr))
    else: ax = min(cand, key=lambda a: (tot[a], a))
    return (tot[ax], ax), ax, kids[ax]

def dsp(P):
    if mode(P)[0] == 'out': return [0, 0, 0]
    g = PF.pieceB(XG, 0, 0, 0, TB['dR'][11], TB['dI'][11], TB['rR'][11], TB['rI'][11], tuple(Fr(x) for x in P)); return [math.hypot(g.a[i], g.b[i]) for i in (1, 2, 3)]

def fold_phi(dg=4, bits=26):

    ts = np.array(sorted(TB['dR'][11])); c = np.array([complex(TB['dR'][11][tuple(m)], TB['dI'][11][tuple(m)]) for m in ts]) / 2.0 ** 64; pts = []; zg = np.linspace(-1, 1, 1025); pz = np.stack([zg ** int(m[0]) for m in ts], 1)
    for C in np.cos(np.pi * (np.arange(17) + .5) / 17):
        for t in np.cos(np.pi * (np.arange(9) + .5) / 9):
            w = c * C ** ts[:, 1] * t ** ts[:, 2]; d = pz @ w; z = zg[int(np.argmin(abs(d)))]
            for _ in range(30): z = z - (sum(w * z ** ts[:, 0]) / sum(w * ts[:, 0] * z ** np.maximum(ts[:, 0] - 1, 0))).real
            if abs(z) < 1.3: pts.append((C, t, z))
    if len(pts) < 100: return None, len(pts)
    Q = np.array(pts); E = [(a, b) for a in range(dg + 1) for b in range(dg + 1 - a)]; V = np.stack([Q[:, 0] ** a * Q[:, 1] ** b for a, b in E], 1); q, *_ = np.linalg.lstsq(V, Q[:, 2], rcond=None); return {e: Fr(round(float(x) * 2 ** bits), 2 ** bits) for e, x in zip(E, q)}, float(abs(V @ q - Q[:, 2]).max())

def ang_at(z, C, t, side, m, k=Fr(1, 4096)):
    P = (Fr(z), Fr(C), Fr(t), k, k, min(k, (1 + Fr(t)) / 4)); sv = list(REGS); REGS[:] = [(Fr(-2), Fr(2), {(0, 0): Fr(0)})]; cu = CUR[0]; CUR[0] = 0; _pc.clear(); _md.clear(); _pcache.clear()
    try: pc = NS['Piece'](TB, list(P), True); T.M.E = pc.E; F, st = NS['refine'](pc, m, ORD[-1]); g = NS['bfS'](pc, F, side == 'B')[0].x.g; return math.degrees(math.atan2(g.b[0], g.a[0]))
    except EN.Fail: return None
    finally: REGS[:] = sv; CUR[0] = cu; _pc.clear(); _md.clear(); _pcache.clear()

NT_ = int(os.environ.get('NT', '3')); DT_ = int(os.environ.get('DT', '2'))
def phase_phi(side, m, zhi, zlo=-1.0, dg=4, bits=26):

    pts = []; n = 0
    for C in np.cos(np.pi * (np.arange(9) + .5) / 9):
        for t in np.cos(np.pi * (np.arange(NT_) + .5) / NT_):
            n += 1; C, t = Fr(float(C)).limit_denominator(4096), Fr(float(t)).limit_denominator(4096); zs = np.linspace(zlo + 1e-3, zhi(float(C), float(t)), 15); v = [ang_at(Fr(float(z)).limit_denominator(1 << 20), C, t, side, m) for z in zs]
            for a, b, x, y in zip(zs, zs[1:], v, v[1:]):
                if x is None or y is None or (x > 0) == (y > 0) or abs(x) > 60 or abs(y) > 60: continue
                a, b = Fr(float(a)).limit_denominator(1 << 20), Fr(float(b)).limit_denominator(1 << 20)
                for _ in range(24):
                    c = (a + b) / 2; w = ang_at(c, C, t, side, m)
                    if w is None: break
                    if (w > 0) == (x > 0): a = c
                    else: b = c
                pts.append((float(C), float(t), float((a + b) / 2))); break
    if len(pts) < .8 * n: return None, '%d of %d' % (len(pts), n)
    Q = np.array(pts); E = [(a, b) for a in range(dg + 1) for b in range(DT_ + 1) if a + b <= dg]; V = np.stack([Q[:, 0] ** a * Q[:, 1] ** b for a, b in E], 1); q, *_ = np.linalg.lstsq(V, Q[:, 2], rcond=None); return {e: Fr(round(float(x) * 2 ** bits), 2 ** bits) for e, x in zip(E, q)}, float(abs(V @ q - Q[:, 2]).max())

def two_regions(side):

    f, e = fold_phi(); ev = lambda g, C, t: sum(float(c) * C ** i * t ** j for (i, j), c in g.items()); G = [(C, t) for C in np.linspace(-1, 1, 9) for t in np.linspace(-1, 1, 5)]; best = None; info = []
    for m in (False, True):
        g, d = phase_phi(side, m, lambda C, t: min(1.0, ev(f, C, t)) - .02); info.append((m, d))
        if g and (best is None or d < best[1]): best = (g, d, m)
    if best is None: return [(Fr(-1), Fr(1), f)], info
    g = best[0]; hi = max(ev(g, *x) for x in G); lo = min(ev(f, *x) for x in G); zm = Fr(round((hi + lo) / 2 * 256), 256); return [(Fr(-1), zm, g), (zm, Fr(1), f)], info + ['surface up to %.3f, fold from %.3f, cut %.3f' % (hi, lo, float(zm))]

SIDE_ = [None]
def load_regs(f=None):
    REGS[:] = []
    if f:
        for lo, hi, g in json.load(open(f))['regs']: REGS.append((Fr(lo), Fr(hi), {tuple(int(x) for x in k.split(',')): Fr(v) for k, v in g.items()}))
        return None
    if (TB['cls'] == 0 or os.environ.get('REG2') == '1') and SIDE_[0]: r, e = two_regions(SIDE_[0]); REGS[:] = r; return e
    g, e = fold_phi(); zr = [Fr(x) for x in os.environ.get('ZR', '-1,1').split(',')]; REGS.append((zr[0], zr[1], g or {(0, 0): Fr(0)})); return e

def roots():
    o = []; rg = lambda k: [Fr(x) for x in os.environ.get(k, '-1,1').split(',')]; (c0, c1), (t0, t1) = rg('CR'), rg('TR'); C, hC, t, ht = (c0 + c1) / 2, (c1 - c0) / 2, (t0 + t1) / 2, (t1 - t0) / 2
    for r, (lo, hi, f) in enumerate(REGS):
        CUR[0] = r; f0, s1, s2, a, b, c, R = loc((0, C, t, 1, hC, ht)); w = abs(s1) + abs(s2) + abs(a) + abs(b) + abs(c) + R; x, y = lo - f0 - w, hi - f0 + w; x, y = Fr(math.floor(x * 64), 64), Fr(math.ceil(y * 64), 64); o.append(((x + y) / 2, C, t, (y - x) / 2, hC, ht))
    return o

def verify(path, P, how, side, Dp):

    h, bad = list(how), []
    for m in (0, 1):
        r = close(P, side, bool(m))
        if r[0]: h[m] = r[1]
        else: h[m] = None; bad.append(r)
    f = [x for x in h if x and x.lstrip('X').startswith('F')]
    if f: h, bad = [f[0], f[0]], []
    return tuple(h), bad

TBOT, TBR = int(os.environ.get('TBOT', '0')), os.environ.get('TBR', '0')
def bottom(r0, P): return TBOT and r0 in TBR and Fr(P[2]) - Fr(P[5]) == -1
def work_c(job):
    r0 = job[0].split(':')[0]; CUR[0] = int(r0); r = r0 + ':'; path, P, how, side, Dp, c = (job[0].split(':')[1],) + tuple(job[1:])
    if bottom(r0, P):
        P = tuple(Fr(x) for x in P)
        if P[5] <= Fr(1, 2 ** TBOT): return dict(path=r + path, P=[str(x) for x in P], how=['REST', 'REST'], ok=True, why=[], s=0), []
        return dict(path=r + path, P=[str(x) for x in P], how=[None, None], ok=False, why=['bottom cut'], ax=2, s=0), [(r + path + '2%d' % i, half(P, 2, d), (None, None), side, Dp, None) for i, d in ((0, -1), (1, 1))]
    if c == 'verify': rec, ch = dict(path=path, P=[str(x) for x in P], how=list(how), ok=True, why=[], s=0), []
    else: rec, ch = work2((path, P, how, side, Dp, c))
    if not ch and rec['ok'] and mode(P)[0] != 'out':
        h, bad = verify(path, P, rec['how'], side, Dp)
        if bad: rec, ch = work2((path, P, h, side, Dp, bad))
        else: rec['how'] = list(h)
    rec['path'] = r + rec['path']; return rec, [(r + x[0],) + tuple(x[1:]) for x in ch]

def main():
    import multiprocessing as mp
    tube, side, outf, Dp, np_ = _A[0], _A[1], _A[2], int(_A[3]), int(_A[4]); init(tube); SIDE_[0] = side; TL = float(os.environ.get('TLIM', '1e9')); t0 = time.time(); FROM = None
    if os.environ.get('FROM'): fr = os.environ['FROM'] + '/' + os.path.basename(outf); FROM = open(fr).read().split('\n')[:-1]; _A[5:] = [fr + '.phi']
    e = load_regs(_A[5] if len(_A) > 5 else None); print('regions', len(REGS), 'fold fitted within', e)
    json.dump(dict(regs=[[str(lo), str(hi), {'%d,%d' % k: str(v) for k, v in f.items()}] for lo, hi, f in REGS]), open(outf + '.phi', 'w')); rt = roots(); lv = opn = ev = 0; vo = 0.0; tot = collections.Counter(); why = collections.Counter()
    with mp.get_context('fork').Pool(np_, init, (tube,)) as pool, open(outf, 'w') as f:
        if FROM:
            old = [r for r in (json.loads(l) for l in FROM if l.endswith('}'))]; B0 = {r['path']: r['P'] for r in old if r['path'].endswith(':')}
            for i, (lo, hi, _) in enumerate(REGS):
                CUR[0] = i; z, C, t, hz, hC, ht = [Fr(x) for x in B0['%d:' % i]]; f0, s1, s2, a, b, c, R = loc((0, C, t, 1, hC, ht)); w = abs(s1) + abs(s2) + abs(a) + abs(b) + abs(c) + R
                if not (z - hz <= lo - f0 - w and z + hz >= hi - f0 + w): print('ROOT_TOO_SMALL region', i, float(z - hz), float(lo - f0 - w), float(z + hz), float(hi - f0 + w)); sys.exit(7)
            [f.write(json.dumps(r) + '\n') for r in old if 'ax' in r and not os.environ.get('PART')]; ev = sum('ax' in r for r in old)
            if os.environ.get('PART'):
                import zlib
                pi, pn = (int(x) for x in os.environ['PART'].split('/')); have = {r['path'] for r in old}; pend = collections.deque(); lv = ev = 0
                for r in old:
                    if 'ax' in r:
                        for i, d in ((0, -1), (1, 1)):
                            q = r['path'] + '%d%d' % (r['ax'], i)
                            if q not in have and zlib.crc32(q.encode()) % pn == pi: pend.append(pool.apply_async(work_c, ((q, half(tuple(Fr(x) for x in r['P']), r['ax'], d), (None, None), side, Dp, None),)))
                print('PART', pi, 'of', pn, 'left', len(pend), flush=True)
            elif os.environ.get('RESUME') == '1':
                have = {r['path'] for r in old}; lvs = [r for r in old if 'ax' not in r]; wI = lambda r: any(' ' in str(x) and 'I' in str(x).split(' ')[1].split('/') for x in r['how']); sus = [r for r in lvs if r['ok'] and wI(r)]; [f.write(json.dumps(r) + '\n') for r in lvs if r['ok'] and not wI(r)]; lv = sum(r['ok'] and not wI(r) for r in lvs); ev += lv
                pend = collections.deque(pool.apply_async(work_c, ((r['path'], tuple(Fr(x) for x in r['P']), (None, None), side, Dp, None),)) for r in lvs if not r['ok'])
                pend.extend(pool.apply_async(work_c, ((r['path'], tuple(Fr(x) for x in r['P']), tuple(r['how']), side, Dp, 'verify'),)) for r in sus)
                for r in old:
                    if 'ax' in r:
                        for i, d in ((0, -1), (1, 1)):
                            q = r['path'] + '%d%d' % (r['ax'], i)
                            if q not in have: pend.append(pool.apply_async(work_c, ((q, half(tuple(Fr(x) for x in r['P']), r['ax'], d), (None, None), side, Dp, None),)))
                print('RESUME closed', lv, 'left', len(pend), flush=True)
            else: pend = collections.deque(pool.apply_async(work_c, ((r['path'], tuple(Fr(x) for x in r['P']), tuple(r['how']), side, Dp, 'verify' if r['ok'] else None),)) for r in old if 'ax' not in r)
        else: pend = collections.deque(pool.apply_async(work_c, (('%d:' % i, r, (None, None), side, Dp, None),)) for i, r in enumerate(rt))
        while pend and time.time() - t0 < TL:
            r = pend.popleft()
            if not r.ready():
                pend.append(r); idle_ = globals().get('idle_', 0) + 1; globals()['idle_'] = idle_
                if idle_ >= min(len(pend), 4000): time.sleep(.005); globals()['idle_'] = 0
                continue
            globals()['idle_'] = 0
            rec, ch = r.get(); ev += 1; f.write(json.dumps(rec) + '\n')
            if not ch:
                lv += 1; v = float(Fr(rec['P'][3]) * Fr(rec['P'][4]) * Fr(rec['P'][5]))
                if not rec['ok']: opn += 1; vo += v; why[' | '.join(str(x)[:40] for x in rec['why'])] += 1
                tot[' / '.join((x or 'open').split(' ')[0] for x in rec['how'])] += 1
            pend.extend(pool.apply_async(work_c, (j,)) for j in ch)
            if ev % 400 == 0: f.flush(); print('nodes', ev, 'leaves', lv, 'open', opn, 'pending', len(pend), 'sec %.0f' % (time.time() - t0), flush=True)
        left = len(pend); pool.terminate()
    print('DONE nodes', ev, 'leaves', lv, 'open', opn, 'share of volume open %.2e' % vo, 'left', left, 'sec %.0f' % (time.time() - t0)); print(tot.most_common(14)); print(why.most_common(8))

if __name__ == '__main__': main()
