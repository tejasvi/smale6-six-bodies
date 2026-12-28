"""The leaves of the trees over boxes. Every number of a leaf follows from its box; what is kept of it is its kind and the few choices that the search made
(which pair of rows gives the multiplier, which body is the reference, which sign patterns are left, which order of the bodies).
leaf_text writes a leaf out of its box and its code, leaf_code reads the choices out of a leaf."""
import math
import re

import floats as F
import whole24 as G
import whole30 as N

# ---------------------------------------------------------------- the arithmetic at the two scales under one set of names
class K24:
    name = '24'; S = G.S; INV = 1.0 / G.S
    coords = staticmethod(G.boxCoordTms); r2 = staticmethod(G.boxR2Tms); ds = staticmethod(G.boxDTms); clamp = staticmethod(G.clampBox); ir3 = staticmethod(G.synthIr3); ir5 = staticmethod(G.synthIr5)
    es = staticmethod(G.mkETms); det = staticmethod(G.mkDzDetTm); div = staticmethod(G.synthDivTm); inv = staticmethod(G.synthInvTm); cdiv = staticmethod(G.synthCTmDiv)
    add = staticmethod(G.tmAdd); sub = staticmethod(G.tmSub); mul = staticmethod(G.tmMul); neg = staticmethod(G.tmNeg); lo = staticmethod(G.tmLo); hi = staticmethod(G.tmHi); scaleS = staticmethod(G.tmScaleS); const = staticmethod(G.tmConst)
    cmul = staticmethod(G.ctmMul); cadd = staticmethod(G.ctmAdd); real = staticmethod(G.ctmReal); ip10 = staticmethod(G.mkPairIP10); qp = staticmethod(G.comboQP); p2 = staticmethod(G.comboP2); B8 = staticmethod(G.buildB8CTm); least = 1e-13
    pos = staticmethod(G.rowEpsIsPos); normhi = staticmethod(G.ctmNormHi); normlo = staticmethod(G.ctmNormLo)
    @staticmethod
    def sqrt(z, old=None): return G.synthCTmInvSqrt(z)
    @staticmethod
    def contract(b, t): r = G.synthContractBox(b, t); return r if isinstance(r, tuple) else None
class K30:
    name = '30'; S = N.S; INV = 1.0 / N.S
    coords = staticmethod(N.box_coord_tms); r2 = staticmethod(N.box_r2_tms); ds = staticmethod(N.box_d_tms); clamp = staticmethod(N.clamp_box); ir3 = staticmethod(N.synth_ir3_wit6); ir5 = staticmethod(N.synth_ir5_wit6)
    es = staticmethod(N.mk_e_tms); det = staticmethod(N.mk_dzdet_tm); div = staticmethod(N.synth_div_tm); inv = staticmethod(N.synth_inv_tm); cdiv = staticmethod(N.synth_ctm_div)
    add = staticmethod(N.tm_add); sub = staticmethod(N.tm_sub); mul = staticmethod(N.tm_mul); neg = staticmethod(N.tm_neg); lo = staticmethod(N.tm_lo); hi = staticmethod(N.tm_hi); scaleS = staticmethod(N.tm_scale_S); const = staticmethod(N.tm_const)
    cmul = staticmethod(N.ctm_mul); cadd = staticmethod(N.ctm_add); real = staticmethod(N.ctm_real); ip10 = staticmethod(N.mk_pair_ip10); qp = staticmethod(N.combo_qp); p2 = staticmethod(N.combo_p2); B8 = staticmethod(N.build_B8_ctm); least = 1e-18
    pos = staticmethod(N.row_eps_is_pos)
    @staticmethod
    def sqrt(z, old=None): return N.synth_ctm_inv_sqrt(z, align_old=old)
    @staticmethod
    def contract(b, t): r = N.synth_contract_box(b, t); return r[0] if r else None
Z = (0, 0, 0, 0, 0, 0); CZ = (Z, Z); PAIR = N.PAIR_IDX; PERMS = N.PERMS; SIGNS = N.COMBO_SIGNS; M0 = tuple(tuple((0, 0) for _ in range(8)) for _ in range(8))
class No(Exception): pass
def ok(x):
    if x is None: raise No
    return x

# ---------------------------------------------------------------- the numbers of a leaf
class Leaf:
    """what follows from a box alone, computed when it is asked for"""
    def __init__(s, K, row, bc):
        s.K, s.row, s.bc = K, row, bc; s.xy = K.coords(bc); s.r2s = K.r2(*s.xy); s._ir3 = s._ds = None
    def ir3(s):
        if s._ir3 is None: s._ir3 = ok(s.K.ir3(s.r2s)); s.e = s.K.es(s.row, s._ir3)
        return s._ir3
    def det(s): s.ir3(); return s.K.det(s.e)
    def lam(s, eq):
        K, e = s.K, (s.ir3(), s.e)[1]; a = [K.add(e[i], e[5 - i]) for i in range(3)]; p = [K.mul(e[i], e[5 - i]) for i in range(3)]; i, j = ((0, 1), (0, 2), (1, 2))[eq]
        return ok(K.div(K.sub(p[i], p[j]), K.sub(a[i], a[j])))
    def masses(s, eq, k, ix):
        K = s.K; s.lm = lam = s.lam(eq); s.d = d = K.ds(*s.xy); ss = [K.sub(x, lam) for x in s.e]; r = []
        for l in range(4): r.append((K.S, 0, 0, 0, 0, 0) if l == k else ok(K.div(K.mul(d[l], ss[PAIR[ix[l], k]]), K.mul(d[k], ss[PAIR[ix[l], l]]))))
        m = ok(K.inv(K.add(K.add(r[0], r[1]), K.add(r[2], r[3])))); s.ms = tuple(K.mul(x, m) for x in r); s.rmw = ((s._ir3, eq, lam), k, ix, r, m)
        x3, y3, x4, y4 = s.xy; ms = s.ms; cx = K.add(K.add(ms[1], K.mul(ms[2], x3)), K.mul(ms[3], x4)); cy = K.add(K.mul(ms[2], y3), K.mul(ms[3], y4)); one = (K.S, 0, 0, 0, 0, 0)
        s.zt = ((K.neg(cx), K.neg(cy)), (K.sub(one, cx), K.neg(cy)), (K.sub(x3, cx), K.sub(y3, cy)), (K.sub(x4, cx), K.sub(y4, cy)))
        s.qs = (CZ, (one, Z), (x3, y3), (x4, y4)); return s.rmw
    def roots(s, old=None):
        K = s.K; s.ys = tuple(ok(K.sqrt(s.zt[k], old[k] if old else None)) for k in range(4)); s.ip = K.ip10([K.cmul(K.real(s.ms[k]), s.ys[k]) for k in range(4)])
    def matrix(s):
        K = s.K; s.il = ok(K.inv(s.lm)); s.i5 = ok(K.ir5(s.r2s)); s.yz = tuple(ok(K.cdiv(s.ys[k], s.zt[k])) for k in range(4))
    def rump(s, idx, pt, bns, cb):
        K = s.K; a, b = PERMS[pt][:2]; m1, m2 = K.real(s.ms[a]), K.real(s.ms[b]); m = K.cadd(m1, m2); w1, w2 = ok(K.cdiv(m1, m)), ok(K.cdiv(m2, m)); I = K.INV
        if cb is None: cb = s.scale(pt, bns, w1, w2)
        B = K.B8(pt, s.ms, s.qs, s.row, s.il, s._ir3, s.i5, w1, w2, bns, cb); P, Q = ok(F.inverse([[x[0][0] * I for x in r] for r in B], [[x[1][0] * I for x in r] for r in B], K.least)); S = K.S
        return cb, w1, w2, tuple(tuple((round(x * S), round(y * S)) for x, y in zip(p, q)) for p, q in zip(P, Q))
    def scale(s, pt, bns, w1, w2):
        K, I = s.K, s.K.INV; c = lambda z: (z[0][0] * I, z[1][0] * I)
        if K is K24:
            a, b, _, h = PERMS[pt]; b1, b2, bh = c(bns[a]), c(bns[b]), c(bns[h]); w1, w2 = c(w1), c(w2); p, q = F.times(w1, b1), F.times(w2, b2); u5 = b1[0] - b2[0], b1[1] - b2[1]; m = s.ms[h][0] * I
            return max(1, min(K.S * 64, round(K.S / max(F.length(p[0] + q[0], p[1] + q[1]), F.length(*u5), F.length(m * bh[0], m * bh[1]), F.length(*F.times(F.times(w1, w2), u5)), 1e-6))))
        return max(1, round(K.S / max(1e-3, max(F.length(*c(x)) for x in bns))))
    def surv(s, idx, pt, lin):
        K, I, S = s.K, s.K.INV, s.K.S; r = ok(K.div(K.qp(s.ip, idx)[1], K.p2(s.ip, idx)))
        if K.hi(r) <= 0: u = 1 if K is K24 else S; return idx, 0, r, u, u, CZ, CZ, M0, False
        sc = max(1, round(S / F.length(1.0, r[0] * I))) if K is K24 else max(1, round(S / max(1.0, max(0.0, r[0] * I)))); a, b = SIGNS[idx]
        bns = [K.cmul((K.const(b[k] * sc), K.scaleS(-a[k] * sc, r)), s.yz[k]) for k in range(4)]; cb, w1, w2, P = s.rump(idx, pt, bns, None); return idx, pt, r, sc, cb, w1, w2, P, lin
    def dom(s, k, pt):
        K, S = s.K, s.K.S; h = K.normhi(s.zt[k]); es = [0] * 4
        for m in range(4):
            if m != k:
                den = ok(K.normlo(s.zt[m]) or None) ** 3; num = h ** 3 * S * S; e = math.isqrt((num + den - 1) // den)
                while e * e * den < num: e += 1
                es[m] = e
        s.il = ok(K.inv(s.lm)); s.i5 = ok(K.ir5(s.r2s)); bns = [((S, 0, 0, 0, 0, 0), Z) if m == k else ((0, 0, 0, 0, 0, es[m]),) * 2 for m in range(4)]; cb, w1, w2, P = s.rump(0, pt, bns, S); return k, pt, cb, w1, w2, P, es
    def reft1(s, j):
        K, S = s.K, s.K.S; us = []; vs = []
        for z in s.zt:
            q = K.add(K.mul(z[0], z[0]), K.mul(z[1], z[1])); a, b = max(0, K.lo(q)), K.hi(q)
            if b < 0: raise No
            lo, hi = math.isqrt(a * S), up(b * S); us += [lo, hi]; vs += [math.isqrt(lo * S), up(hi * S)]
        if vs[2 * j + 1] <= 0 or any(vs[2 * k] <= 0 for k in range(4) if k != j): raise No
        return us + vs + [K.lo(s.ms[j]) * S // vs[2 * j + 1]] + [0 if k == j else -(-max(0, K.hi(s.ms[k])) * S // vs[2 * k]) for k in range(4)]
    def phi(s, eq):
        K, S = s.K, s.K.S; lam = s.lm = s.lam(eq); S2 = S * S; a, b = max(S, K.lo(lam)), K.hi(lam); slo, shi = max(S, cb_lo(a * S2)), cb_hi(b * S2); rs = []; ws = []
        for p in range(6):
            q = s.r2s[p]; lo, hi = math.isqrt(max(0, K.lo(q)) * S), up(min(S, K.hi(q)) * S); rs += [lo, hi]
            if K.pos(s.row, p):
                dh = S2 * S2 + shi * lo * S2 + shi * shi * lo * lo; dl = S2 * S2 + slo * hi * S2 + slo * slo * hi * hi; ws += [lo * lo * S2 * S // dh, -(-hi * hi * S2 * S // dl)]
            else:
                ul, uh = slo * lo // S, -(-shi * hi // S); d1, d2 = S2 - ul * S + ul * ul, S2 - uh * S + uh * uh; dl = 3 * (S2 // 4) if 2 * ul <= S <= 2 * uh else min(d1, d2); ws += [lo * lo * S // max(d1, d2), -(-hi * hi * S // dl)]
        return rs + [slo, shi] + ws
def up(n): r = math.isqrt(n); return r if r * r == n else r + 1
def cb_lo(n):
    x = int(round(n ** (1.0 / 3.0)))
    while (x + 1) ** 3 <= n: x += 1
    while x > 0 and x ** 3 > n: x -= 1
    return x
def cb_hi(n): x = cb_lo(n); return x if x ** 3 == n else x + 1

# ---------------------------------------------------------------- the ways to write the numbers
fi = lambda x: '(%d)' % x if x < 0 else '%d' % x
class Plain:
    t = 'c'; opt = 'Option.'
    def tm(s, t): return '(Tm4.mk %s)' % ' '.join(map(fi, t))
    def ctm(s, z): return '(CTm4.mk %s %s)' % (s.tm(z[0]), s.tm(z[1]))
    def box(s, b): return '(Box4.mk %s)' % ' '.join('(IIvl.mk %s %s)' % (fi(a), fi(c)) for a, c in b)
    def ir3(s, w): return '(Ir3Wit6.mk %s)' % ' '.join(map(s.tm, w))
    def ir5(s, w): return '(Ir5Wit6.mk %s)' % ' '.join(map(s.tm, w))
    def mat(s, m): return '(Mat8.mk %s)' % ' '.join('(Vec8.mk %s)' % ' '.join('(CInt.mk %s %s)' % (fi(a), fi(b)) for a, b in r) for r in m)
class Packed(Plain):
    def __init__(s, u, w): s.t, s.u, s.z, s.w, s.L = ('a' if w == 48 else 'b'), u, u.replace('u', 'z'), w, (1 << (w - 1)) - 1
    def n(s, v):
        r = 0
        for i, x in enumerate(v): r |= (2 * x if x >= 0 else -2 * x - 1) << (s.w * i)
        return r
    def fits(s, v): return all(-s.L <= x <= s.L for x in v)
    def tm(s, t): return s.z + 'Tm4' if tuple(t) == Z else '(%sTm4 %d)' % (s.u, s.n(t)) if s.fits(t) else Plain.tm(s, t)
    def ctm(s, z): return s.z + 'CTm4' if z == CZ else '(%sCTm4 %d %d)' % (s.u, s.n(z[0]), s.n(z[1])) if s.fits(z[0]) and s.fits(z[1]) else '(CTm4.mk %s %s)' % (s.tm(z[0]), s.tm(z[1]))
    def box(s, b): v = [x for i in b for x in i]; return '(%sBox4 %d)' % (s.u, s.n(v)) if s.fits(v) else Plain.box(s, b)
    def ir3(s, w): return '(%sIr3 %s)' % (s.u, ' '.join(str(s.n(t)) for t in w)) if all(map(s.fits, w)) else '(Ir3Wit6.mk %s)' % ' '.join(map(s.tm, w))
    def ir5(s, w): return s.z + 'Ir5' if all(tuple(t) == Z for t in w) else '(%sIr5 %s)' % (s.u, ' '.join(str(s.n(t)) for t in w)) if all(map(s.fits, w)) else '(Ir5Wit6.mk %s)' % ' '.join(map(s.tm, w))
    def mat(s, m):
        if m == M0: return s.z + 'Mat8'
        v = [[x for c in h for x in c] for r in m for h in (r[:4], r[4:])]
        return '(%sMat8 %s)' % (s.u, ' '.join(str(s.n(x)) for x in v)) if all(map(s.fits, v)) else Plain.mat(s, m)
class Short(Plain): t = 'd'; opt = ''
WAYS = {'a': Packed('u', 48), 'b': Packed('u9', 56), 'c': Plain(), 'd': Short()}
def lw(W, x): return '(LamWit.mk %s %d %s)' % (W.ir3(x[0]), x[1], W.tm(x[2]))
def rm(W, x): return '(RefMassWit.mk %s %d %d %d %d %d %s %s)' % (lw(W, x[0]), x[1], *x[2], ' '.join(map(W.tm, x[3])), W.tm(x[4]))
def sw(W, x): return '(SurvRumpWit.mk %d %d %s %s %s %s %s %s %s)' % (x[0], x[1], W.tm(x[2]), fi(x[3]), fi(x[4]), W.ctm(x[5]), W.ctm(x[6]), W.mat(x[7]), 'true' if x[8] else 'false')
def cw(W, x):
    o = W.opt + 'none' if x[7] is None else '(%ssome %s)' % (W.opt, sw(W, x[7]))
    return '(SurvContractWit.mk %d %s %s %s %s %s %s %s)' % (x[0], W.box(x[1]), rm(W, x[2]), W.tm(x[3]), W.ir5(x[4]), ' '.join(map(W.ctm, x[5])), ' '.join(map(W.ctm, x[6])), o)
def write(W, x):
    """a leaf with its numbers x as a term"""
    k, v = x[0], x[1]
    if k == 'O': return '(Det8Tree.leafO %d)' % v
    if k == 'D': return '(Det8Tree.leafDzDet %s)' % W.ir3(v)
    if k == 'L': return '(Det8Tree.leafDzLam %s)' % lw(W, v)
    if k == 'G': return '(Det8Tree.leafDzSign %s %d)' % (lw(W, v), x[2])
    if k == 'P': return '(Det8Tree.leafPhiRef (PhiRefWit.mk %s %s))' % (lw(W, v), ' '.join(map(fi, x[2])))
    if k == 'T': return '(Det8Tree.leafRefT1 (RefT1Wit.mk %s %d %s))' % (rm(W, v), x[2], ' '.join(map(fi, x[3])))
    if k == 'M': return '(DomTree.leafDomDet8 (DomDet8Wit.mk %s %s %s %d %d %s %s %s %s %s))' % (rm(W, v), W.tm(x[2]), W.ir5(x[3]), x[4], x[5], fi(x[6]), W.ctm(x[7]), W.ctm(x[8]), W.mat(x[9]), ' '.join(map(fi, x[10])))
    ys, il, i5, yz, r, q = x[2:]; r = [sw(W, y) for y in r]; q = [cw(W, y) for y in q]
    if W.t == 'd': r = [y[1:-1] for y in r]; q = [y[1:-1] for y in q]
    return '(Det8Tree.leafDet8 (Det8LeafWit.mk %s %s %s %s %s [%s] [%s]))' % (rm(W, v), ' '.join(map(W.ctm, ys)), W.tm(il), W.ir5(i5), ' '.join(map(W.ctm, yz)), ', '.join(r), ', '.join(q))

# ---------------------------------------------------------------- a leaf out of its choices, and the choices out of a leaf
def numbers(K, row, box, c):
    """the numbers of a leaf out of its code c = [letter, choices]; a survivor of the sign patterns is ('r', pattern, order, linear test) or ('c', pattern, choices of the smaller box, None or (order, linear test))"""
    k = c[0]
    if k == 'O': return k, c[1]
    bc = K.clamp(row, box); L = Leaf(K, row, bc)
    if k == 'D': return k, L.ir3()
    if k in 'LG': L.lm = L.lam(c[1]); return (k, (L._ir3, c[1], L.lm), *c[2:])
    if k == 'P': v = L.phi(c[1]); return k, (L._ir3, c[1], L.lm), v
    L.masses(*c[1:4])
    if k == 'T': return k, L.rmw, c[4], L.reft1(c[4])
    if k == 'M': d = L.dom(c[4], c[5]); return (k, L.rmw, L.il, L.i5, *d)
    L.roots(); r = [x for x in c[4] if x[0] == 'r']; q = [x for x in c[4] if x[0] == 'c']; none = Z, (Z,) * 6, (CZ,) * 4
    if r: L.matrix()
    il, i5, yz = (L.il, L.i5, L.yz) if r else none; R = [L.surv(*x[1:]) for x in r]; Q = []
    for x in q:
        sb = ok(K.contract(bc, K.qp(L.ip, x[1])[0])); T = Leaf(K, row, sb); T.masses(*x[2:5]); T.roots(L.ys)
        if x[5] is not None: T.matrix()
        jl, j5, jz = (T.il, T.i5, T.yz) if x[5] is not None else none; Q.append((x[1], sb, T.rmw, jl, j5, T.ys, jz, None if x[5] is None else T.surv(x[1], *x[5])))
    return k, L.rmw, L.ys, il, i5, yz, R, Q
def leaf_text(W, K, row, box, c): return write(W, numbers(K, row, box, c))

# ---------------------------------------------------------------- trees packed into words of at most 4096 bits
class Bits:
    """the writer; an entry never goes over the end of a word, a word ends with a 1 above its last bit"""
    def __init__(s): s.v = s.n = 0; s.w = []
    def end(s):
        if s.n: s.w.append(s.v | 1 << s.n); s.v = s.n = 0
    def put(s, v, k):
        if s.n + k > 4096: s.end()
        s.v |= v << s.n; s.n += k
    def int(s, z):
        u = 2 * z if z >= 0 else -2 * z - 1
        if u: b = 0 if u < 1 << 8 else 1 if u < 1 << 16 else 2 if u < 1 << 32 else 3; s.put(1 | b << 1 | u << 3, (11, 19, 35, 67)[b])
        else: s.put(0, 1)
    def some(s, x, zero, f):
        if x == zero: s.put(0, 1)
        else: s.put(1, 1); f(x)
    def ints(s, x): [s.int(y) for y in x]
    def tm(s, x): s.some(tuple(x), Z, s.ints)
    def ctm(s, x): s.some((tuple(x[0]), tuple(x[1])), CZ, lambda z: (s.tm(z[0]), s.tm(z[1])))
    def ir(s, x): s.some(tuple(map(tuple, x)), (Z,) * 6, lambda w: [s.tm(y) for y in w])
    def box(s, x): [s.ints(i) for i in x]
    def mat(s, x): s.some(x, M0, lambda m: [s.some(r, M0[0], lambda r: [s.some(c, (0, 0), s.ints) for c in r]) for r in m])
    def lw(s, x): s.ir(x[0]); s.put(x[1], 4); s.tm(x[2])
    def rm(s, x): s.lw(x[0]); [s.put(y, 4) for y in (x[1], *x[2])]; [s.tm(y) for y in (*x[3], x[4])]
    def sw(s, x): s.put(x[0], 8); s.put(x[1], 4); s.tm(x[2]); s.ints(x[3:5]); s.ctm(x[5]); s.ctm(x[6]); s.mat(x[7]); s.put(int(x[8]), 1)
    def cw(s, x):
        s.put(x[0], 8); s.box(x[1]); s.rm(x[2]); s.tm(x[3]); s.ir(x[4]); [s.ctm(y) for y in (*x[5], *x[6])]
        if x[7] is None: s.put(0, 1)
        else: s.put(1, 1); s.sw(x[7])
    def leaf(s, x):
        k, v = x[0], x[1]; s.put({'O': 2, 'D': 3, 'L': 4, 'G': 5, 'P': 6, 'T': 7, 'E': 8, 'M': 9}[k], 4)
        if k == 'O': s.put(v, 4)
        elif k == 'D': s.ir(v)
        elif k in 'LG': s.lw(v); [s.put(y, 4) for y in x[2:]]
        elif k == 'P': s.lw(v); s.ints(x[2])
        elif k == 'T': s.rm(v); s.put(x[2], 4); s.ints(x[3])
        elif k == 'M': s.rm(v); s.tm(x[2]); s.ir(x[3]); s.put(x[4], 4); s.put(x[5], 4); s.int(x[6]); s.ctm(x[7]); s.ctm(x[8]); s.mat(x[9]); s.ints(x[10])
        else: s.rm(v); [s.ctm(y) for y in x[2]]; s.tm(x[3]); s.ir(x[4]); [s.ctm(y) for y in x[5]]; s.put(len(x[6]), 8); [s.sw(y) for y in x[6]]; s.put(len(x[7]), 8); [s.cw(y) for y in x[7]]
class Read:
    """the reader of such words"""
    def __init__(s, w): s.w = w; s.i = -1; s.p = s.n = 0
    def get(s, k):
        if s.p == s.n: s.i += 1; s.v = s.w[s.i]; s.n = s.v.bit_length() - 1; s.p = 0
        r = s.v >> s.p & (1 << k) - 1; s.p += k
        if s.p > s.n: raise No
        return r
    def int(s):
        if not s.get(1): return 0
        u = s.get((8, 16, 32, 64)[s.get(2)]); return -(u + 1 >> 1) if u & 1 else u >> 1
    def ints(s, n): return tuple(s.int() for _ in range(n))
    def tm(s): return s.ints(6) if s.get(1) else Z
    def ctm(s): return (s.tm(), s.tm()) if s.get(1) else CZ
    def ir(s): return tuple(s.tm() for _ in range(6)) if s.get(1) else (Z,) * 6
    def box(s): return tuple(s.ints(2) for _ in range(4))
    def mat(s): return tuple(tuple(s.ints(2) if s.get(1) else (0, 0) for _ in range(8)) if s.get(1) else M0[0] for _ in range(8)) if s.get(1) else M0
    def lw(s): return s.ir(), s.get(4), s.tm()
    def rm(s): l = s.lw(); k = s.get(4); ix = tuple(s.get(4) for _ in range(4)); r = [s.tm() for _ in range(4)]; return l, k, ix, r, s.tm()
    def sw(s): return s.get(8), s.get(4), s.tm(), s.int(), s.int(), s.ctm(), s.ctm(), s.mat(), bool(s.get(1))
    def cw(s): i = s.get(8); b = s.box(); m = s.rm(); jl = s.tm(); j5 = s.ir(); y = tuple(s.ctm() for _ in range(4)); z = tuple(s.ctm() for _ in range(4)); return i, b, m, jl, j5, y, z, s.sw() if s.get(1) else None
    def tree(s):
        """the whole tree out of its commands, leaves first: ('S', axis, tree, tree), ('C', numbers, box, tree) or a leaf"""
        st = []
        for _ in range(s.get(16)):
            k = s.get(4)
            if k == 0: ax = s.get(2); b = st.pop(); a = st.pop(); st.append(('S', ax, a, b))
            elif k == 1: w = s.ir(); b = s.box(); st.append(('C', w, b, st.pop()))
            elif k == 2: st.append(('O', s.get(4)))
            elif k == 3: st.append(('D', s.ir()))
            elif k == 4: st.append(('L', s.lw()))
            elif k == 5: l = s.lw(); st.append(('G', l, s.get(4)))
            elif k == 6: l = s.lw(); st.append(('P', l, list(s.ints(26))))
            elif k == 7: m = s.rm(); j = s.get(4); st.append(('T', m, j, list(s.ints(21))))
            elif k == 9: m = s.rm(); st.append(('M', m, s.tm(), s.ir(), s.get(4), s.get(4), s.int(), s.ctm(), s.ctm(), s.mat(), list(s.ints(4))))
            elif k == 8: m = s.rm(); y = tuple(s.ctm() for _ in range(4)); il = s.tm(); i5 = s.ir(); z = tuple(s.ctm() for _ in range(4)); r = [s.sw() for _ in range(s.get(8))]; st.append(('E', m, y, il, i5, z, r, [s.cw() for _ in range(s.get(8))]))
            else: raise No
        if len(st) != 1 or s.i != len(s.w) - 1 or s.p != s.n: raise No
        return st[0]
def size(t): return 1 + size(t[2]) + size(t[3]) if t[0] == 'S' else 1 + size(t[3]) if t[0] == 'C' else 1
def words(t):
    b = Bits(); b.put(size(t), 16)
    def go(t):
        if t[0] == 'S': go(t[2]); go(t[3]); b.put(0, 4); b.put(t[1], 2)
        elif t[0] == 'C': go(t[3]); b.put(1, 4); b.ir(t[1]); b.box(t[2])
        else: b.leaf(t)
    go(t); b.end(); w = b.w; return '([' + ', '.join('[' + ', '.join(map(hex, w[i:i + 16])) + ']' for i in range(0, len(w), 16)) + '] : List (List Nat))'
def code_of(x):
    """the choices in the numbers of a leaf"""
    k = x[0]; m = lambda r: (r[0][1], r[1], tuple(r[2]))
    if k == 'O': return [k, x[1]]
    if k == 'D': return [k]
    if k in 'LP': return [k, x[1][1]]
    if k == 'G': return [k, x[1][1], x[2]]
    if k == 'T': return [k, *m(x[1]), x[2]]
    if k == 'M': return [k, *m(x[1]), x[4], x[5]]
    return [k, *m(x[1]), [('r', y[0], y[1], y[8]) for y in x[6]] + [('c', y[0], *m(y[2]), None if y[7] is None else (y[7][1], y[7][8])) for y in x[7]]]
TOK = re.compile(r'[()\[\],]|[^\s()\[\],]+')
def parse(t, p):
    """the term at p: [start, end, items]; an item is a word or a term; a list stands as a term whose first item is '[', its elements may stand without brackets"""
    st = []
    def close(x, e):
        """the items behind the last comma of a list become one element"""
        k = x[3]; g = x[2][k:]
        if len(g) > 1: x[2][k:] = [[x[4], e, g]]
        x[3] = len(x[2])
    for m in TOK.finditer(t, p):
        c = m.group()
        if c == '(': st.append([m.start(), 0, []])
        elif c == '[': st.append([m.start(), 0, ['['], 1, m.end()])
        elif c in ')]':
            x = st.pop()
            if c == ']': close(x, m.start())
            x[1] = m.end()
            if not st: return x
            st[-1][2].append(x)
        elif c == ',': close(st[-1], m.start()); st[-1][4] = m.end() + 1
        else:
            if not st: return [m.start(), m.end(), [c]]
            st[-1][2].append(c)
    raise ValueError('open term')
def choices_rm(x): a = x[2]; l = a[1][2]; return int(l[2]), int(a[2]), tuple(int(v) for v in a[3:7])
def choices_det8(x):
    a = x[2]; o = []; q = a[1]; sv = a[-2][2][1:]; cv = a[-1][2][1:]
    for s in sv: s = s[2]; o.append(('r', int(s[1]), int(s[2]), s[-1] == 'true'))
    for s in cv:
        s = s[2]; e = s[-1]; o.append(('c', int(s[1]), *choices_rm(s[3]), None if isinstance(e, str) else (int(e[2][1][2][2]), e[2][1][2][-1] == 'true')))
    return (*choices_rm(q), o)
def leaf_code(x):
    a = x[2]; h = a[0]
    if h == 'Det8Tree.leafO': return ['O', int(a[1])]
    if h == 'Det8Tree.leafDzDet': return ['D']
    if h == 'Det8Tree.leafDzLam': return ['L', int(a[1][2][2])]
    if h == 'Det8Tree.leafDzSign': return ['G', int(a[1][2][2]), int(a[2])]
    if h == 'Det8Tree.leafPhiRef': return ['P', int(a[1][2][1][2][2])]
    if h == 'Det8Tree.leafRefT1': return ['T', *choices_rm(a[1][2][1]), int(a[1][2][2])]
    if h == 'Det8Tree.leafDet8': return ['E', *choices_det8(a[1])]
    if h == 'DomTree.leafDomDet8': w = a[1][2]; return ['M', *choices_rm(w[1]), int(w[4]), int(w[5])]
    return None
