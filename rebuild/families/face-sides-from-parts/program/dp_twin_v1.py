"""one of the programs behind write_sides.py; README.md says what they do"""
import json, math, os, re, sys, time
from fractions import Fraction as Fr
sys.dont_write_bytecode = True; sys.set_int_max_str_digits(0); HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import numpy as np
import pk2_mixtm5_twin_v1 as M
import xgq_leaf_v1 as G
import twin_sx_v1 as TW
DEG = int(os.environ.get('DEG', '6')); SC = 64; K = M.mk_kit(DEG, SC, 192); ONE = 1 << SC; MON = M.monos(DEG)
class No(Exception): pass

def pk(cs):

    bd = sum(abs(v) for v in cs.values()); assert M.guard(K.L, bd); return M.PM(sum(v << (K.L.w * M.pexp(K.L, t)) if v >= 0 else -((-v) << (K.L.w * M.pexp(K.L, t))) for t, v in cs.items()), 0, bd)
mag = lambda a: M.mag1(K, a[0]) + M.mag1(K, a[1])
ceilS = lambda z: (z + ONE - 1) >> SC
def add(a, b): r = M.cadd(K, a[:2], b[:2]); return (r[0], r[1], a[2] + b[2])
def neg(a): return (M.pneg(a[0]), M.pneg(a[1]), a[2])
def sub(a, b): return add(a, neg(b))
def mul(a, b): r = M.cmulC(K, a[:2], b[:2]); return (r[0], r[1], ceilS(a[2] * mag(b) + b[2] * mag(a) + a[2] * b[2]))
def kmul(a, kr, ki=0): r = M.ckmul(K, a[:2], kr, ki); return (r[0], r[1], a[2] * (abs(kr) + abs(ki)))
def cst(v): r = M.ccstD(K, *v) if len(v) == 3 else M.ccst(K, *v); return (r[0], r[1], 0)
gm = lambda a: mag(a) + a[2]

class Prog:
    def __init__(p): p.L = []; p.ix = {}
    def put(p, nm, *op): assert nm not in p.ix, nm; p.ix[nm] = len(p.L); p.L.append((nm,) + op); return nm
def build(c, sd, mv, piv):

    P = Prog(); n = [0]
    def t(*op): n[0] += 1; return P.put('t%d' % n[0], *op)
    A = lambda a, b, nm=None: P.put(nm, 'add', a, b) if nm else t('add', a, b); B = lambda a, b, nm=None: P.put(nm, 'sub', a, b) if nm else t('sub', a, b); X = lambda a, b, nm=None: P.put(nm, 'mul', a, b) if nm else t('mul', a, b)
    N = lambda a, nm=None: P.put(nm, 'neg', a) if nm else t('neg', a); k = lambda a, m, nm=None: P.put(nm, 'k', a, m) if nm else t('k', a, m); C_ = lambda kr, ki=0, e=0, nm=None: P.put(nm, 'c', kr, ki, e) if nm else t('c', kr, ki, e); inv = lambda a, nm: P.put(nm, 'inv', a)
    one = C_(1, nm='one'); iu_ = C_(0, 1, nm='I'); third = C_(24595658764946068821, 0, 66, nm='third')
    inv('s', 'is'); pw = {0: one, 1: 's', -1: 'is'}
    def sp(e):
        if e not in pw: h = e // 2 if e > 0 else -((-e) // 2); pw[e] = X(sp(h), sp(e - h), 's_%s%d' % ('p' if e > 0 else 'm', abs(e)))
        return pw[e]
    yy = []
    for j in range(6):
        v = 'X%d' % j if c['EX'][j] == 0 else X('X%d' % j, sp(c['EX'][j])); e2 = c['E2'][j]
        if e2 > 0: v = k(v, 2 ** e2)
        if e2 < 0: v = X(v, C_(1, 0, -e2))
        yy.append(v)
    y = yy; u, iu = sp(c['MU']), sp(-c['MU']); C = 'c3' if c['MC'] == 0 else A(one, X(sp(c['MC']), 'c3'), 'C'); T_ = 'x' if c['MT'] == 0 else X(sp(c['MT']), 'x', 't'); it = X('I', T_, 'it'); cm, cp = B(one, it, 'cm'), A(one, it, 'cp')
    a2 = inv(y[0], 'a2'); d25 = inv(y[1], 'd25'); iC = inv(C, 'iC'); uy = X(u, y[0], 'uy')
    if c['own'] == 'mix1': p = A(X(cp, inv(cm, 'icm')), uy, 'p')
    elif c['own'] == 'mix2': p = A(one, X(X(cp, inv(cm, 'icm')), uy), 'p')
    else: p = X(A(one, uy), X(cm, inv(cp, 'icp')), 'p')
    ip = inv(p, 'ip'); be = N(X(X(p, a2), iC), 'be'); ib = N(X(X(y[0], C), ip), 'ib'); d35 = X(y[2], d25, 'd35'); sg = (lambda a, nm: N(a, nm)) if sd else (lambda a, nm: k(a, 1, nm)); D1, D2, D3 = sg(X(y[3], d25), 'D1'), sg(X(y[5], d25), 'D2'), sg(X(y[4], d25), 'D3')
    x2, x3 = X(y[0], y[0], 'x2'), X(ib, ib, 'x3'); x23 = X(A(X(C, x2), A(u, x2)), iC, 'x23'); d252 = X(d25, d25, 'd252'); d352 = X(d35, d35, 'd352'); e3 = X(d252, d25, 'e3'); h3 = X(d352, d35, 'h3'); k1 = X(B(one, X(y[2], X(y[2], y[2]))), e3, 'k1')
    o2, o3 = B(one, x2, 'o2'), B(one, x3, 'o3'); io2, io3, ix = inv(o2, 'io2'), inv(o3, 'io3'), inv(x23, 'ix'); s1, sq2, s3 = X(D1, D1, 's1'), X(D2, D2, 'sq2'), X(D3, D3, 's3'); P1, P2, P3 = X(s1, D1, 'P1'), X(sq2, D2, 'P2'), X(s3, D3, 'P3')
    q12, q13, q23 = X(s1, o2, 'q12'), X(sq2, o3, 'q13'), X(s3, x23, 'q23'); A2, A3 = inv(q12, 'A2'), inv(q13, 'A3'); y2, y3 = B(one, A2, 'y2'), B(one, A3, 'y3'); f12, f13, g23 = X(P1, o2, 'f12'), X(P2, o3, 'f13'), X(P3, x23, 'g23'); ex, hx = X(e3, x2, 'ex'), X(h3, x3, 'hx')
    ff2 = A(f12, X(C, f13), 'ff2'); oC = A(one, C, 'oC')
    if mv == 'a': m = X(B(A(X(x2, ff2), X(u, f12)), X(C, g23)), inv(B(ex, x2, 'dm'), 'idm'), 'm')
    elif mv == 'b': m = X(A(A(X(x3, ff2), X(u, f13)), g23), inv(B(hx, x3, 'dm'), 'idm'), 'm')
    else: m = X(B(X(C, B(X(D3, ix), X(P2, A(B(y2, y3), X(A2, x3))))), X(X(D1, io2), A(u, x2))), inv(X(y2, B(one, e3), 'dm'), 'idm'), 'm')
    iM = A(ff2, m, 'iM'); M2 = inv(iM, 'M2'); a1 = X(X(C, B(P2, P1)), third, 'a1'); rB = N(X(X(C, k1), third), 'rB'); rC = N(X(X(C, A(A(X(u, P1), X(m, e3)), A(k(iM, 2), X(oC, P3)))), third), 'rC')
    l12 = X(f12, q12, 'l12'); L13 = X(C, X(f13, q13), 'L13'); k33 = X(C, X(g23, q23), 'k33'); iy2, iy3 = X(d252, x2, 'iy2'), X(d352, x3, 'iy3'); b2 = X(ex, iy2, 'b2'); Cb3 = X(C, X(hx, iy3), 'Cb3'); ub = A(u, A(b2, Cb3), 'ub'); mb2 = X(m, b2, 'mb2'); ul = X(u, l12, 'ul'); kum = A(A(k33, ul), mb2, 'kum')
    cA = {'v2': l12, 'v3': L13, 'V5': m}; xv = ('v2', 'v3', 'V5')[piv]; o = [v for v in ('v2', 'v3', 'V5') if v != xv]; cB = {'v2': b2, 'v3': Cb3, 'V5': N(ub)}; cC = {'v2': kum, 'v3': N(k33), 'V5': N(mb2)}; pi_ = inv(cA[xv], 'ipv'); al = X(a1, pi_, 'al'); c1, c2_ = X(cA[o[0]], pi_, 'c1_'), X(cA[o[1]], pi_, 'c2_')
    a11, a12, r1 = B(cC[o[0]], X(cC[xv], c1), 'a11'), B(cC[o[1]], X(cC[xv], c2_), 'a12'), B(rC, X(cC[xv], al), 'r1'); a21, a22, r2 = B(cB[o[0]], X(cB[xv], c1), 'a21'), B(cB[o[1]], X(cB[xv], c2_), 'a22'), B(rB, X(cB[xv], al), 'r2'); det = B(X(a11, a22), X(a12, a21), 'det'); idt = inv(det, 'id')
    X(B(X(r1, a22), X(a12, r2)), idt, o[0]); X(B(X(a11, r2), X(a21, r1)), idt, o[1]); B(B(al, X(c1, o[0])), X(c2_, o[1]), xv); v2, v3, V5 = 'v2', 'v3', 'V5'; dn = B(v2, v3, 'dn'); w = B(v2, V5, 'w'); w3 = B(v3, V5, 'w3')
    a22_ = X(a2, a2, 'a22_'); be2 = X(be, be, 'be2'); x12 = N(X(C, io2), 'x12'); x13 = io3; x_23 = X(oC, ix, 'x_23'); x25 = X(C, a22_, 'x25'); x35 = N(be2, 'x35'); n12 = N(X(v2, q12), 'n12'); n13 = N(X(v3, q13), 'n13'); n23 = X(dn, q23, 'n23'); n25 = X(w, iy2, 'n25'); n35 = X(w3, iy3, 'n35'); e23 = A(n23, x_23, 'e23')
    K12 = N(A(k(X(C, X(D1, X(io2, io2))), 3), X(v2, P1)), 'K12'); K13 = B(k(X(D2, X(io3, io3)), 3), X(v3, P2), 'K13'); K23 = A(k(X(oC, X(D3, X(ix, ix))), 3), X(dn, P3), 'K23'); K25 = A(k(X(C, X(X(a22_, a22_), d25)), 3), X(w, e3), 'K25')
    Y1z = B(A(K12, X(C, K13)), X(m, V5), 'Y1z'); Y2z = A(A(B(X(C, K23), X(u, K12)), X(m, K25)), k(X(v2, iM), 2), 'Y2z'); H = B(Y1z, Y2z, 'H'); w4 = inv(H, 'w4'); s_ = TW.SIGN[c['can']]; T = k(T_, s_[4], 'T'); W1 = B(T, 'I', 'W1'); a23 = X(a22_, a2, 'a23'); be3 = X(be2, be, 'be3')
    W2 = X(k(a23, s_[0]), B(T, k('I', s_[2])), 'W2'); W3 = X(N(k(be3, s_[1])), B(T, k('I', s_[3])), 'W3'); W12 = B(W1, W2, 'W12'); iw = inv(W12, 'iw'); s = X(W12, w4, 'sq'); c2 = B(W1, X(s, Y1z), 'c2'); sig = X(s, iM, 'sig')
    cub = lambda a, b, nm: X(A(a, b), A(B(k(X(a, a), 5), k(X(a, b), 2)), k(X(b, b), 5)), nm); c12, c13, c25, c35 = cub(x12, n12, 'c12'), cub(x13, n13, 'c13'), cub(x25, n25, 'c25'), cub(x35, n35, 'c35'); c23 = X(e23, A(B(k(X(x_23, x_23), 5), k(X(x_23, n23), 2)), k(X(n23, n23), 5)), 'c23'); V53 = X(X(V5, V5), V5, 'V53')
    TT = A(A(X(u, B(A(X(D1, c12), X(C, X(D2, c13))), k(X(m, V53), 5))), X(C, X(D3, c23))), X(m, A(X(d25, c25), X(C, X(d35, c35)))), 'TT'); Xi = X(X(x3, X(X(iM, iu), w4)), B(k(X(C, A(X(C, X(W2, a22_)), X(W3, be2))), 3), X(s, TT)), 'Xi')
    PY = A(A(X(D1, io2), X(C, X(D2, io3))), m, 'PY'); Y = X(M2, A(B(X(D1, io2), f12), X(C, B(X(D2, io3), f13))), 'Y'); Ab = A(A(k(X(Y, Xi), 12), k(X(sig, V5), 24)), k(c2, 12), 'Ab'); Y1 = A(Y, one, 'Y1'); Yq = A(A(A(X(m, Y), X(u, Y1)), A(Y, y2)), X(C, A(Y, y3)), 'Yq')
    BB = B(A(A(k(X(Yq, Xi), 12), k(X(sig, A(A(X(m, V5), v2), X(C, v3))), 24)), k(X(A(A(A(one, u), C), m), c2), 12)), k(A(A(X(u, W1), W2), X(C, W3)), 4), 'BB'); En = A(A(A(X(X(u, C), D2), X(X(u, m), one)), A(X(u, D1), X(C, D3))), A(X(m, d25), X(X(C, m), d35)), 'En')
    inv(m, 'im'); inv(Ab, 'iAb'); inv(Y, 'iY'); return P
INP = ['s', 'c3', 'x'] + ['X%d' % j for j in range(6)]
def fl(P, V):

    V = dict(V)
    for r in P.L:
        nm, op = r[:2]
        if op == 'add': V[nm] = V[r[2]] + V[r[3]]
        elif op == 'sub': V[nm] = V[r[2]] - V[r[3]]
        elif op == 'mul': V[nm] = V[r[2]] * V[r[3]]
        elif op == 'neg': V[nm] = -V[r[2]]
        elif op == 'k': V[nm] = V[r[2]] * r[3]
        elif op == 'c': V[nm] = complex(r[2], r[3]) / 2. ** r[4]
        elif op == 'inv': V[nm] = 1 / V[r[2]]
    return V
_nd = np.cos(np.pi * (np.arange(DEG + 2) + .5) / (DEG + 2)); NOD = np.array([(a, b, c) for a in _nd for b in _nd for c in _nd]); VAN = np.array([NOD[:, 0] ** t[0] * NOD[:, 1] ** t[1] * NOD[:, 2] ** t[2] for t in MON]).T; PINV = np.linalg.pinv(VAN)
def fit(v): c = PINV @ v; return ({t: int(round(float(z.real) * ONE)) for t, z in zip(MON, c)}, {t: int(round(float(z.imag) * ONE)) for t, z in zip(MON, c)})
def evalpoly(p, Q): return sum(v / float(ONE) * Q[:, 0] ** t[0] * Q[:, 1] ** t[1] * Q[:, 2] ** t[2] for t, v in p.items() if v)
def cutp(p, P):

    R = {}
    for t, v in p.items():
        if not v: continue
        f = {(0, 0, 0): Fr(v)}
        for a in range(3):
            g = {}
            for e, w in f.items():
                for b in range(t[a] + 1): u = list(e); u[a] = b; g[tuple(u)] = g.get(tuple(u), 0) + w * math.comb(t[a], b) * P[a] ** (t[a] - b) * P[3 + a] ** b
            f = g
        for e, w in f.items(): R[e] = R.get(e, 0) + w
    O = {e: int(math.floor(w)) for e, w in R.items()}; return O, len(O)
def side(j):
    tb, sd, ch, seg = j[:4]; t0 = time.time(); pol, rin, box = G.parse(open(seg).read()); c = TW.chart(ch); return solve(pol, rin, box, c, sd == 'B', t0, dict(tube=tb, side=sd, chart=ch))
def test(pol, rin, box, c, sd, Pc, dbg=None):
    bx = [(box[i][0] + int(box[i][1] * Pc[i]), int(box[i][1] * Pc[3 + i])) for i in range(3)]; full = all(Pc[i] == 0 and Pc[3 + i] == 1 for i in range(3)); pl, ex = [], []
    for l in range(6):
        if full: r_, i_ = [{t: v for t, v in p.items() if sum(t) <= DEG} for p in pol[l]]; e_ = sum(abs(v) for p in pol[l] for t, v in p.items() if sum(t) > DEG)
        else: (r_, n1), (i_, n2) = cutp(pol[l][0], Pc), cutp(pol[l][1], Pc); e_ = n1 + n2 + sum(abs(v) + 1 for p in (r_, i_) for t, v in p.items() if sum(t) > DEG); r_, i_ = [{t: v for t, v in p.items() if sum(t) <= DEG} for p in (r_, i_)]
        pl.append((r_, i_)); ex.append(e_)
    F = {'s': (bx[0][0] + bx[0][1] * NOD[:, 0]) / 2. ** 64, 'c3': (bx[1][0] + bx[1][1] * NOD[:, 1]) / 2. ** 64, 'x': (bx[2][0] + bx[2][1] * NOD[:, 2]) / 2. ** 64}
    for l in range(6): F['X%d' % l] = evalpoly(pl[l][0], NOD) + 1j * evalpoly(pl[l][1], NOD)

    best = None
    for mv in 'abc':
        V = fl(build(c, sd, mv, 0), F); cn = {'a': np.abs(V['x2'] * V['ff2']) + np.abs(V['c' if False else 'g23'] * V.get('C', V['c3'])), 'b': np.abs(V['x3'] * V['ff2']) + np.abs(V['g23']), 'c': np.abs(V['D3'] * V['ix']) + np.abs(V['P2']) * (np.abs(V['y2'] - V['y3']) + np.abs(V['A2'] * V['x3'])) + np.abs(V['D1'] * V['io2'] * (V['x2'] + 1))}[mv] / np.abs(V['dm'] * V['m']); s_ = float(np.max(cn))
        if best is None or s_ < best[0]: best = (s_, mv, V)
    V = best[2]; piv = max((0, 1, 2), key=lambda q: float(np.median(np.abs(V[('l12', 'L13', 'm')[q]])))); P = build(c, sd, best[1], piv); V = fl(P, F)
    axis = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]; Z0 = M.pzero; m = {}
    for i, nm in enumerate(('s', 'c3', 'x')): m[nm] = (pk({(0, 0, 0): bx[i][0], axis[i]: bx[i][1]}), Z0, 0)
    for l in range(6): m['X%d' % l] = (pk(pl[l][0]), pk(pl[l][1]), rin[l] + rin[6 + l] + ex[l])
    eps = {}
    for r in P.L:
        nm, op = r[:2]
        if op == 'add': v = add(m[r[2]], m[r[3]])
        elif op == 'sub': v = sub(m[r[2]], m[r[3]])
        elif op == 'mul': v = mul(m[r[2]], m[r[3]])
        elif op == 'neg': v = neg(m[r[2]])
        elif op == 'k': v = kmul(m[r[2]], r[3])
        elif op == 'c': v = (M.pconst(K, r[2] * 2 ** SC // 2 ** r[4]), M.pconst(K, r[3] * 2 ** SC), 2 if r[4] else 0)
        else:
            zr, zi = fit(V[nm]); Z = (pk(zr), pk(zi), 0); e = gm(sub(m['one'], mul(Z, m[r[2]]))); eps[nm] = e / float(ONE)
            if e >= ONE:
                if nm in ('iY',): m[nm] = None; continue
                return dict(ok=False, why=nm, eps=eps, mv=best[1], piv=piv, V=V, m=m)
            v = (Z[0], Z[1], mag(Z) * e // (ONE - e) + 1)
        m[nm] = v
    return dict(ok=True, eps=eps, mv=best[1], piv=piv, V=V, m=m, P=P, bx=bx)
NFX = dict(Bn='BB', iu='s_m4', a2='a2', be='be', x3='x3', mm='m', M2='M2', PY='PY', Y1='Y', Yq='Yq', H='H', iw='iw', iM='iM', A2='A2', A3='A3')
def fin(R, c):
    m = R['m']; U = lambda n: Fr(gm(m[n]), ONE); Lw = lambda iv: (Fr(ONE - int(R['eps'][iv] * ONE * 1.0000001) - 1, gm(m[iv]))) if m.get(iv) is not None else Fr(0); N = {a: U(b) for a, b in NFX.items()}; N['C'] = U('C' if c['MC'] else 'c3'); N['u'] = U('s_p4'); tH = U('t' if c['MT'] else 'x'); th = TW.rootup(tH); N.update(tH=tH, th=th); mL, AL = Lw('im'), Lw('iAb'); N['m'] = mL * AL / 28; N['mL'], N['YL'], N['HL'] = mL, Lw('iY'), Lw('w4')
    S = 1 + mL; T0 = None; E = TW.finX(N, 'E'); XX = TW.finX(N, 'X')

    W, q = 1 + th ** 2, 1 - th ** 4; Kb = (th ** 4 + 1) * (W ** 3 * N['mm'] * N['Y1'] + tH * N['Yq']) * N['x3'] * (N['iu'] * N['H'] * N['iw'] ** 2) / q; Tt = Fr(10 ** 4); mu = 1 / N['iM']

    lhs = (1 + 1 / Tt) * N['M2'] * (U('En') + Kb ** 2 / (mu * Tt * S)) ** 3; e0 = lhs <= Tt ** 2 * S ** 5; return E, XX, (bool(e0), math.log10(float(Tt ** 2 * S ** 5 / lhs))), N
def solve(pol, rin, box, c, sd, t0, o):
    try:
        R = test(pol, rin, box, c, sd, (Fr(0),) * 3 + (Fr(1),) * 3); o.update(mv=R['mv'], piv=R['piv'])
        if not R['ok']: o.update(state='INV', why=R['why'], eps=max(R['eps'].values()))
        else:
            E, XX, e0, N = fin(R, c); o.update(state='EVAL', eq2=[bool(E[0]), E[1], str(E[2]) if isinstance(E[2], str) else ''], cone=[bool(XX[0]), XX[1], str(XX[2]) if isinstance(XX[2], str) else ''], en=e0, epsmax=max(R['eps'].items(), key=lambda z: z[1]))
    except Exception as ex: o.update(state='ERR', why='%s %s' % (type(ex).__name__, str(ex)[:90]))
    o['sec'] = round(time.time() - t0, 2); return o
if __name__ == '__main__':
    import multiprocessing as mp, collections
    SG, SF, OUT, NP = sys.argv[1:5]; J = [(w[0], w[1], w[2], '%s/%s.lean' % (SG, w[0])) for w in (l.rstrip('\n').split('\t') for l in open(SF)) if os.path.exists('%s/%s.lean' % (SG, w[0]))]; g = collections.defaultdict(list)
    with mp.get_context('fork').Pool(int(NP)) as p, open(OUT, 'w') as o:
        for r in p.imap_unordered(side, J, 1): g[r['chart']].append(r); o.write(json.dumps(r) + '\n')
    for c, L in sorted(g.items(), key=lambda x: -len(x[1])):
        ev = [r for r in L if r['state'] == 'EVAL']; md = lambda v: '%.2g' % sorted(v)[len(v) // 2] if v else '-'; print('%-36s %3d whole tube: evaluated %3d | second eq %3d (room %s) cone %3d (room %s) energy %3d (room %s) any %3d | not: %s | sec %.1f' % (c, len(L), len(ev), sum(r['eq2'][0] for r in ev), md([r['eq2'][1] for r in ev]), sum(r['cone'][0] for r in ev), md([r['cone'][1] for r in ev]), sum(r['en'][0] for r in ev), md([r['en'][1] for r in ev]), sum(r['eq2'][0] or r['cone'][0] or r['en'][0] for r in ev), collections.Counter(r.get('why', '')[:40] for r in L if r['state'] != 'EVAL').most_common(4), sum(r['sec'] for r in L) / len(L)))
