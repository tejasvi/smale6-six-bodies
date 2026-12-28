# The square root of a complex number is formed in the order of steps of the function cmath.sqrt of CPython (Modules/cmathmodule.c), written again here for single numbers:
# Copyright (c) 2001-2025 Python Software Foundation, PSF-2.0; the licence text stands in THIRD_PARTY of this release.
"""cell_record.py: the test of one cell of a tube, evaluated in exact integers as the Lean check evaluates it (forms at scale 2^48 in three coordinates, seven more slots), and the record of the numbers
that were found in floating point: root guesses, Newton constants, constants of the inverse square roots, dropped row, scalings, the constant inverse, and one index for every pair of signs.
cell_rec(U, w, st) gives the cell or raises Fail with the reason; tcc writes the record as a Lean literal, ssl and ksl the two further lists (sums that may vanish; one body near the centre of mass)."""
import sys, os, math
from fractions import Fraction
import numpy as np
sys.set_int_max_str_digits(0)

# Length and square root of a complex number, written out: C libraries differ here in the last digit, and the root guesses below are rounded from these numbers.
# The length: C. F. Borges, An Improved Algorithm for hypot(a,b), arXiv:1904.09481 (2019), one fused multiplication and addition below the root, with the digits of the GNU C Library 2.43;
# the square root has the digits of Python's cmath.sqrt.
fma = getattr(math, 'fma', None) or (lambda x, y, z: float(Fraction(x) * Fraction(y) + Fraction(z)))


def length(x, y):
    a, b = max(abs(x), abs(y)), min(abs(x), abs(y))
    if b <= a * 2.0 ** -54:
        return a + b
    s, d = b + b, a - b
    return math.sqrt(fma(s, a, d * d)) if s >= a else math.sqrt(fma(a, a, b * b))


def csqrt(z):
    if z == 0:
        return complex(0.0, z.imag)
    x, y = abs(z.real) / 8.0, abs(z.imag)
    s = 2.0 * math.sqrt(x + length(x, y / 8.0))
    d = y / (2.0 * s)
    return complex(s, math.copysign(d, z.imag)) if z.real >= 0.0 else complex(d, math.copysign(s, z.imag))


S = 2 ** 48
def neg(F): return (-F[0], -F[1], [-x for x in F[2]], [-x for x in F[3]], F[4], F[5])


class Fail(Exception):
    pass
def cc(F): return complex(F[0] / S, F[1] / S)
def ci(z): return int(round(z.real * S)), int(round(z.imag * S))
def sg8(c, k): return 1 if k == 0 or ((c >> (k - 1)) % 2 == 0) else -1
SG8 = [[sg8(c, k) for k in range(4)] for c in range(8)]
PAIRS = [(c, d) for d in range(8) for c in range(d)]
RIDX = {(0, 1): 4, (1, 0): 4, (0, 2): 5, (2, 0): 5, (0, 3): 6, (3, 0): 6, (1, 2): 7, (2, 1): 7, (1, 3): 8, (3, 1): 8,
        (2, 3): 9, (3, 2): 9}
def ng(F): return neg(F)
NG = 21
XP = (0, 1, 3)
Z19 = [0] * NG
def cst(a, b): return (a, b, Z19, Z19, 0, 0)
ZN, ON, MN = cst(0, 0), cst(S, 0), cst(-S, 0)
L88, L94, L90 = 2 ** 88, 2 ** 92, 2 ** 90
def r0(F): return (F[0], F[1], F[2], F[3], F[4], 0)
def wr(F, r): return (F[0], F[1], F[2], F[3], F[4], r)
def nN(F): return abs(F[0]) + abs(F[1]) + F[4] + F[5]
def lN(F): return max(0, abs(F[0]) + abs(F[1]) - F[4] - F[5])
def cdiv(a, b): return -((-a) // b)


def ck(xs, ys, ex=0):
    a = b = 0; r = S * ex
    P = [0] * NG; Q = [0] * NG
    for F, G in zip(xs, ys):
        fa, fb, fp, fq, fg, fr = F
        ga, gb, gp, gq, gg, gr = G
        a += fa * ga - fb * gb; b += fa * gb + fb * ga
        if gg:
            for i in range(NG):
                P[i] += fa * gp[i] - fb * gq[i]; Q[i] += fa * gq[i] + fb * gp[i]
        if fg:
            for i in range(NG):
                P[i] += ga * fp[i] - gb * fq[i]; Q[i] += ga * fq[i] + gb * fp[i]
        cov = 0
        if fg and gg:
            for i in XP:
                for j in XP:
                    q = 14 + i + j
                    P[q] += fp[i] * gp[j] - fq[i] * gq[j]; Q[q] += fp[i] * gq[j] + fq[i] * gp[j]
            cov = sum(abs(fp[i]) + abs(fq[i]) for i in XP) * sum(abs(gp[i]) + abs(gq[i]) for i in XP)
        r += fg * gg - cov + (abs(fa) + abs(fb) + fg) * gr + (abs(ga) + abs(gb) + gg + gr) * fr
    P = [x // S for x in P]; Q = [x // S for x in Q]
    a //= S; b //= S
    g = sum(map(abs, P)) + sum(map(abs, Q))
    if g > L94 or abs(a) + abs(b) > L90 or any(abs(x) >= L88 for x in P) or any(abs(x) >= L88 for x in Q):
        raise Fail('range')
    return (a, b, P, Q, g, cdiv(r + 44 * S, S))


def inv(W, why):
    n = W[0] * W[0] + W[1] * W[1]
    if n == 0:
        raise Fail(why)
    h = cst(W[0] * S * S // n, -(W[1] * S * S) // n)
    Ee = ck([ON, ng(h)], [ON, W]); m = nN(Ee)
    if m >= S:
        raise Fail(why)
    ex = cdiv(nN(h) * m ** 3, S * S * (S - m))
    E2 = ck([Ee], [Ee])
    return (h, ng(h), ex, Ee, E2, ck([h, h, h], [ON, Ee, E2], ex))
def sgK(t): return ON if t == 1 else MN if t == -1 else ZN


def reT(A, Bf):
    ca, cb = cst(A[0], -A[1]), cst(Bf[0], -Bf[1])
    G = ck([cb, ca], [A, Bf])
    R = sum(map(abs, G[2])) + sum(map(abs, G[3][3:])) + G[5]
    return G, S * R + (A[4] + A[5]) * (Bf[4] + Bf[5]) < abs(S * G[0] - (A[0] * Bf[0] + A[1] * Bf[1]))
KS = os.environ.get('KS', '1') != '0'
KSMAX = float(os.environ.get('KSMAX', '0.5'))


def isq_rec(X, why, rec):
    x = cc(X)
    if x == 0:
        raise Fail(why)
    y = 1 / csqrt(x)
    c = cst(8 * int(round(y.real * S / 8)), 8 * int(round(y.imag * S / 8)))
    rec.append((c[0], c[1]))
    hc = cst(-c[0] // 2, -c[1] // 2); hq = cst(3 * c[0] // 8, 3 * c[1] // 8)
    T = ck([c], [X]); Ee = ck([c, MN], [T, ON]); m = nN(Ee)
    if 4 * m > S:
        raise Fail(why)
    ex = cdiv(2 * nN(c) * m ** 3, S ** 3); E2 = ck([Ee], [Ee])
    return (c, hc, hq, ex, T, Ee, E2, ck([c, hc, hq], [ON, Ee, E2], ex))


def slot_rec(U, t, zrec, drec):
    C, D, A = U[5 + t], U[7 + t], U[4]
    Bf = ck([ON, ON, MN], [C, A, D])
    a, b, c = cc(A), cc(Bf), cc(C)
    s = csqrt(b * b - 4 * a * c)
    p, m = b + s, b - s
    q = p / 2 if length(p.real, p.imag) >= length(m.real, m.imag) else m / 2
    if q == 0 or a == 0:
        raise Fail('root0')
    Z = []
    for z in (q / a, c / q):
        zc = cst(*ci(z)); d = 2 * a * z - b
        zrec.append((zc[0], zc[1]))
        if d == 0:
            raise Fail('root0')
        dc = cst(*ci(1 / d))
        drec.append((dc[0], dc[1]))
        for _ in range(2):
            qz = ck([ck([A], [zc]), ng(Bf), C], [zc, zc, ON])
            zc = r0(ck([ON, ng(dc)], [zc, qz]))
        Z.append(zc)
    AZ = [ck([A], [z]) for z in Z]
    qs = [ck([AZ[i], ng(Bf), C], [Z[i], Z[i], ON]) for i in range(2)]
    D1 = ck([ON, MN], AZ); ep = ck([ON, MN, MN], [Bf] + AZ)
    w = 7 * lN(D1) - 20 * nN(ep)
    if w <= 0:
        raise Fail('root%d' % t)
    rho = [cdiv(30 * nN(x) * S, w) for x in qs]
    return {'B': Bf, 'Z': Z, 'rho': rho, 'AZ': AZ, 'q': qs, 'D': D1, 'ep': ep, 'zw': [wr(Z[i], rho[i]) for i in range(2)]}


def combo_rec(U, w, iW, Z2, Z3, st):
    crec = []
    m = [ck([w[k]], [iW]) for k in range(4)]
    pos = [ZN, ON, Z2, Z3]
    dz = [[ck([ON, MN], [pos[i], pos[j]]) for j in range(4)] for i in range(4)]
    X = [ck(m, dz[k]) for k in range(4)]
    sq = []; k0 = None      # k0 = a body near the centre of mass
    for k in range(4):
        n0 = len(crec)
        try: sq.append(isq_rec(X[k], 'Y%d' % k, crec))
        except Fail:
            if k0 is not None or not KS or nN(X[k]) > KSMAX * S: raise
            del crec[n0:]; crec.append((0, 0)); k0 = k; sq.append((ZN,) * 8)
    Y = [s[7] for s in sq]
    WY = [ck([w[k]], [Y[k]]) for k in range(4)]
    A = [ck([sgK(SG8[c][j]) for j in range(4)], WY) for c in range(8)]
    bad = list(range(8)) if k0 is not None else [c for c in range(8) if lN(A[c]) < 1]      # sums that may vanish: same-sign test instead of a refusal
    G = [ZN] * 28; hp = [None] * 28; need = []
    for q, (c, d) in enumerate(PAIRS):
        g, ok = reT(A[c], A[d]) if k0 is None else (None, False)
        if ok:
            G[q] = g; st['RE'] += 1
        else:
            need.append(q)
    cb = {'m': m, 'dz': [x for r in dz for x in r], 'X': X, 'sq': sq, 'WY': WY, 'A': A, 'G': G, 'hp': hp, 'mat': None}
    if not need and not bad:
        cb['cc'] = {'c': crec, 'r': 0, 'dn': [], 'en': [], 'C0': [], 'hp': [None] * 28}
        return cb
    F = {n: [ZN] * 16 for n in ('P0', 'P', 'P2', 'P3', 'P5', 'Q5', 'dw', 'dz2', 'dw2', 'a', 'b', 'd')}
    iv = [(ZN, ZN, 0, ZN, ZN, ZN)] * 16
    C32 = cst(3 * S // 2, 0)
    for i in range(4):
        for j in range(i + 1, 4):
            k = 4 * i + j; uu = U[RIDX[(i, j)]]
            P0 = ck([ON, U[i]], [ON, U[j]]); P = ck([P0], [uu]); P2 = ck([P], [P]); P3 = ck([P2], [P]); P5 = ck([P3], [P2]); Q5 = ck([C32], [P5])
            iv[k] = inv(dz[i][j], 'dz%d%d' % (i, j)); dw = ck([uu], [iv[k][5]])
            dz2 = ck([dz[i][j]], [dz[i][j]]); dw2 = ck([dw], [dw])
            for n, v in (('P0', P0), ('P', P), ('P2', P2), ('P3', P3), ('P5', P5), ('Q5', Q5), ('dw', dw), ('dz2', dz2), ('dw2', dw2),
                         ('a', ck([ON, ng(Q5)], [P3, uu])), ('b', ck([Q5], [dz2])), ('d', ck([Q5], [dw2]))):
                F[n][k] = v

    def od(L, i, j): return L[4 * min(i, j) + max(i, j)]
    def of(L, i): return [ZN if j == i else od(L, i, j) for j in range(4)]
    rA = []; rB = []; rD = []
    for i in range(4):
        for k in range(4):
            rA.append(ck([ON] + [ng(x) for x in m], [ON] + of(F['a'], i)) if k == i else ck([m[k]], [od(F['a'], i, k)]))
            rB.append(ck(m, of(F['b'], i)) if k == i else ck([ng(m[k])], [od(F['b'], i, k)]))
            rD.append(ck(m, of(F['d'], i)) if k == i else ck([ng(m[k])], [od(F['d'], i, k)]))
    rows = [[rA[4 * i + 1], rA[4 * i + 2], rA[4 * i + 3]] + rB[4 * i:4 * i + 4] for i in range(4)] + \
           [[rD[4 * i + 1], rD[4 * i + 2], rD[4 * i + 3]] + rA[4 * i:4 * i + 4] for i in range(4)]
    Y2 = [ck([y], [y]) for y in Y]; Y3 = [ck([Y2[k]], [Y[k]]) for k in range(4)]
    Kc = np.array([[cc(x) for x in r] for r in rows])
    ea = [-int(round(math.log2(max(np.max(np.abs(Kc[i])), 1e-30)))) for i in range(8)]
    Ks = np.array([Kc[i] * 2.0 ** ea[i] for i in range(8)])
    eb = [-int(round(math.log2(max(np.max(np.abs(Ks[:, j])), 1e-30)))) for j in range(7)]
    Ks = Ks * np.array([2.0 ** e for e in eb])
    r = int(np.argmin([np.linalg.cond(np.delete(Ks, q, 0)) for q in range(8)]))
    idx = [q for q in range(8) if q != r]
    a0 = min(ea[q] for q in idx)
    dn = [2 ** (ea[q] - a0) for q in idx]; en = [2 ** (48 + e + a0) for e in eb] if min(eb) + a0 + 48 >= 0 else None
    if en is None or max(dn) > 2 ** 40 or max(en) * max(dn) > L90:
        raise Fail('scale')
    K = [[ck([cst(dn[i] * en[j], 0)], [rows[idx[i]][j]]) for j in range(7)] for i in range(7)]
    K0 = np.array([[cc(x) for x in rw] for rw in K])
    C0 = np.linalg.inv(K0)
    sh = 2 ** max(0, 48 + math.ceil(math.log2(float(np.max(np.abs(C0))))) - 26)
    C = [[cst(int(round(v.real * S / sh)) * sh, int(round(v.imag * S / sh)) * sh) for v in rw] for rw in C0]
    C0rec = [(x[0], x[1]) for rw in C for x in rw]
    kmrec = [None] * 28
    st['var'] = [float(np.max(np.sum(np.abs(C0 @ np.array([[complex(x[2][XP[t]] / S, x[3][XP[t]] / S) for x in rw] for rw in K])), axis=1)))
                 for t in range(3)]
    Ee = [[ck(C[i] + [MN if i == j else ZN], [K[k][j] for k in range(7)] + [ON]) for j in range(7)] for i in range(7)]
    if True:
        # one Newton step with forms: C = (I - Ee) C0, affine part kept, remainder dropped (C is free: any approximate inverse will do)
        C = [[r0(ck([ON] + [ng(x) for x in Ee[i]], [C[i][j]] + [C[k][j] for k in range(7)])) for j in range(7)] for i in range(7)]
        Ee = [[ck(C[i] + [MN if i == j else ZN], [K[k][j] for k in range(7)] + [ON]) for j in range(7)] for i in range(7)]
    eta = max(sum(nN(x) for x in rw) for rw in Ee)
    if eta >= S:
        raise Fail('eta %.3g' % (eta / S))
    CT = [[C[i][j] for i in range(7)] for j in range(7)]; KT = [[K[i][j] for i in range(7)] for j in range(7)]
    ssrec = {}
    if k0 is not None:
        rs_ = math.isqrt(2 * nN(X[k0]) * S) + 1; sB = wr(ZN, rs_); Z3x = [ZN if k == k0 else ck([X[k0]], [Y3[k]]) for k in range(4)]; W3 = [ZN if k == k0 else ck([sB], [Z3x[k]]) for k in range(4)]
    for q in need + [('s', c) for c in bad]:
        same = isinstance(q, tuple); c, d = (q[1], q[1]) if same else PAIRS[q]; sc, sd = SG8[c], SG8[d]
        Tm = ck([sgK((sc[j] - sd[j]) // 2) for j in range(4)], WY); Tp = ck([sgK((sc[j] + sd[j]) // 2) for j in range(4)], WY)
        f = [ck([(ng(Tm) if sc[k] == 1 else Tm) if sc[k] == sd[k] else (Tp if sc[k] == 1 else ng(Tp))], [Y3[k]]) for k in range(4)]
        if same: f = [ck([sgK(sc[k])], [Y3[k]]) for k in range(4)]
        if k0 is not None:
            sel = lambda a, b_, k: (ng(a) if sc[k] == 1 else a) if sc[k] == sd[k] else (b_ if sc[k] == 1 else ng(b_))
            Tms = ck([sgK((sc[k0] - sd[k0]) // 2), Tm], [w[k0], sB]); Tps = ck([sgK((sc[k0] + sd[k0]) // 2), Tp], [w[k0], sB])
            f = [sgK(sc[k]) if k == k0 else ck([sgK(sc[k])], [W3[k]]) for k in range(4)] if same else [sel(Tm, Tp, k) if k == k0 else ck([sel(Tms, Tps, k)], [Z3x[k]]) for k in range(4)]
        km = max(range(4), key=lambda k: length(f[k][0] / S, f[k][1] / S))
        if same: ssrec[c] = km
        else: kmrec[q] = km
        nu = r0(inv(f[km], 'cw')[5])
        if lN(nu) < 1:
            raise Fail('nu')
        bt = [ck([f[k]], [nu]) for k in range(4)]
        mb = [ck([m[k]], [bt[k]]) for k in (1, 2, 3)]
        rf = [ck([cst(dn[i] * S, 0)], [ZN if idx[i] < 4 else bt[idx[i] - 4]]) for i in range(7)]
        hf = [ck([cst(en[j], 0)], [mb[j] if j < 3 else ZN]) for j in range(7)]

        def res(v): return [ck([ON] + [ng(x) for x in K[i]], [rf[i]] + v) for i in range(7)]
        def rez(v): return [ck([ON] + [ng(x) for x in KT[j]], [hf[j]] + v) for j in range(7)]
        s0 = [r0(ck(C[i], rf)) for i in range(7)]; t0 = res(s0)
        shv = [r0(ck([ON] + C[i], [s0[i]] + t0)) for i in range(7)]
        z0 = [r0(ck(CT[i], hf)) for i in range(7)]; q0 = rez(z0)
        zhv = [r0(ck([ON] + CT[i], [z0[i]] + q0)) for i in range(7)]
        rs = res(shv); cr = [ck(C[i], rs) for i in range(7)]; rz = rez(zhv)
        Ht = ck(hf + zhv, shv + rs)
        R = max(nN(x) for x in cr); Zr = sum(nN(x) for x in rz)
        if not Zr * R < lN(Ht) * (S - eta):
            c0 = max(abs(Ht[0]) + abs(Ht[1]), 1)
            raise Fail(('HS' if same else 'H') + ' (%d,%d) rem %.2g dwr %.2g eta %.2g' % (c, d, (Ht[4] + Ht[5]) / c0, Zr * R / (S - eta) / c0, eta / S))
        if same: st['HS'] = st.get('HS', 0) + 1; cb.setdefault('hs', {})[c] = (nu, f, bt, mb, rf, hf, shv, zhv, rs, cr, rz, Ht, R, Zr); continue
        hp[q] = (nu, Tm, Tp, f, bt, mb, rf, hf, shv, zhv, rs, cr, rz, Ht, R, Zr); st['H'] += 1
    cb['cc'] = {'c': crec, 'r': r, 'dn': dn, 'en': en, 'C0': C0rec, 'hp': kmrec if k0 is None else [0] + [None] * 27, 'ss': ssrec if k0 is None else None,
                'ks': None if k0 is None else (k0, rs_, list(kmrec), [ssrec[c] for c in range(8)])}
    if k0 is not None: st['KS'] = st.get('KS', 0) + 1
    cb['mat'] = dict(F, iv=iv, rA=rA, rB=rB, rD=rD, Y2=Y2, Y3=Y3, r=r, dn=dn, en=en, K=[x for rw in K for x in rw], C=[x for rw in C for x in rw],
                     E=[x for rw in Ee for x in rw], eta=eta)
    return cb


def cell_rec(U, w, st):
    zrec, drec = [], []
    st['var'] = None
    s = [slot_rec(U, 0, zrec, drec), slot_rec(U, 1, zrec, drec)]
    W = ck([ON] * 4, w); iW = inv(W, 'W')
    dzz = []; TT = []; rs = []; cm = []
    for i in range(2):
        for j in range(2):
            d = ck([ON, MN], [s[0]['zw'][i], s[1]['zw'][j]])
            t = ck([ON, MN, ng(U[4])], [s[0]['B'], s[1]['B'], d]); r = ck([ON, ng(d)], [U[9], t])
            if lN(r) >= 1:
                dzz.append(d); TT.append(t); rs.append(r); cm.append(None)
            else:
                dzz.append(ZN); TT.append(ZN); rs.append(ZN)
                cm.append(combo_rec(U, w, iW[5], s[0]['zw'][i], s[1]['zw'][j], st))
    return {'U': U, 'w': w, 'W': W, 'iW': iW, 's': s, 'dzz': dzz, 'TT': TT, 'res': rs, 'cmb': cm,
            'cc': {'zc': zrec, 'dc': drec, 'cmb': [None if x is None else x['cc'] for x in cm]}}


def zi(z):
    return '(%d, %d)' % (int(z[0]), int(z[1]))


def tcc(c):
    """the Lean literal of FLHQ1.QC.CellC for a cell computed by cell_rec"""
    x = c['cc']
    def cmb(o):
        if o is None:
            return 'none'
        hp = ', '.join('none' if k is None else 'some ⟨%d⟩' % k for k in o['hp'])
        return 'some ⟨[%s], %d, [%s], [%s], [%s], [%s]⟩' % (', '.join(map(zi, o['c'])), o['r'], ', '.join(map(str, o['dn'])),
                                                          ', '.join(map(str, o['en'])), ', '.join(map(zi, o['C0'])), hp)
    return '⟨[%s], [%s], [%s]⟩' % (', '.join(map(zi, x['zc'])), ', '.join(map(zi, x['dc'])), ', '.join(cmb(o) for o in x['cmb']))


def ssl(c):
    """the Lean literal List (List (Option Nat)) of the same-sign records of a cell, None = the cell has none"""
    x = [None if o is None else o.get('ss') for o in c['cc']['cmb']]
    if not any(x): return None
    return '[' + ', '.join('[]' if not s else '[' + ', '.join('some %d' % s[k] if k in s else 'none' for k in range(8)) + ']' for s in x) + ']'


def ksl(c):
    """the Lean literal List (Option (Nat x Nat x List Nat x List Nat)) for bodies near the centre of mass, None = the cell has none"""
    x = [None if o is None else o.get('ks') for o in c['cc']['cmb']]
    if not any(x): return None
    return '[' + ', '.join('none' if not s else 'some (%d, %d, [%s], [%s])' % (s[0], s[1], ', '.join(map(str, s[2])), ', '.join(map(str, s[3]))) for s in x) + ']'
