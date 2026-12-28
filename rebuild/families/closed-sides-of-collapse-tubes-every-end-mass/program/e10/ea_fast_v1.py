import sys, math; sys.dont_write_bytecode = True
import pk2_mixtm5_twin_v1 as M
import pk2_xg_twin_v1 as X1
from collections import OrderedDict
from fractions import Fraction as Q
try: from flint import fmpz
except ImportError: fmpz = int
OLD = dict(cmulC=M.cmulC, hiB=M.hiB, n1=M.n1, decMixGo=X1.decMixGo)
MEM = OrderedDict(); CAP = 3000; FP = {}
def rec(K, v):
    k = (id(K.L), id(v)); r = MEM.get(k)
    if r is not None and r[0] is v: return r
    r = MEM[k] = [v, None, None]
    if len(MEM) > CAP: MEM.popitem(last=False)
    return r
def fz(K, v):
    r = rec(K, v)
    if r[1] is None: r[1] = fmpz(v)
    return r[1]
def norms(K, v):
    r = rec(K, v)
    if r[2] is not None: return r[2]
    D = K.L.D; w = M.digit1(K.L); a = M.absdV(K, v); fp = FP.get(id(K.L))
    if fp is None: assert K.L.w % 8 == 0; w8 = K.L.w // 8; fp = FP[id(K.L)] = (w8, [(w8 * M.pexp(K.L, m), sum(m)) for m in M.monos(D)], K.L)
    w8, ps, _ = fp; ba = a.to_bytes((a.bit_length() + 7) // 8 + w8, 'little'); d = [0] * (D + 1); fb = int.from_bytes
    for q, g in ps: d[g] += fb(ba[q:q + w8], 'little')
    d = [x % w for x in d]; t = [0] * (D + 2); s = 0
    for i in range(D, -1, -1): s += d[i]; t[i] = s % w
    r[2] = (a % w, d, t); return r[2]
def n1(K, x): return norms(K, x.v)[0]
def hiB(K, x, y):
    D = K.L.D; dx, ty = norms(K, x.v)[1], norms(K, y.v)[2]; return sum(dx[i + 1] * ty[D - i] for i in range(D))
def cmulC(K, x, y):
    a, b, c, d = x[0], x[1], y[0], y[1]
    if M.guard(K.L, 2 * ((a.bd + b.bd) * (c.bd + d.bd))):
        A, B, C, E = fz(K, a.v), fz(K, b.v), fz(K, c.v), fz(K, d.v); k1 = M.keep(K, int(C * (A + B))); na, nb, nc, nd = n1(K, a), n1(K, b), n1(K, c), n1(K, d)
        ere = M.ceilS(K, na * c.e + nc * a.e + nb * d.e + nd * b.e + a.e * c.e + b.e * d.e + hiB(K, a, c) + hiB(K, b, d)) + 2 * M.nmon(K.L.D)
        eim = M.ceilS(K, na * d.e + nd * a.e + nb * c.e + nc * b.e + a.e * d.e + b.e * c.e + hiB(K, a, d) + hiB(K, b, c)) + 2 * M.nmon(K.L.D)
        return (M.mkTM(K, k1 - M.keep(K, int(B * (C + E))), ere), M.mkTM(K, k1 + M.keep(K, int(A * (E - C))), eim))
    E = M.ceilS(K, (M.mag1(K, a) + M.mag1(K, b)) * (M.mag1(K, c) + M.mag1(K, d))); return (M.pfail(E), M.pfail(E))
POS = {}
def decMixGo(K, wd, ts, cur):
    k = (id(K.L), len(ts), tuple(ts[-1]), tuple(ts[min(5, len(ts) - 1)])); p = POS.get(k)
    if p is None or p[2] != [tuple(t) for t in ts]: assert K.L.w % 8 == 0; p = POS[k] = ([K.L.w // 8 * M.pexp(K.L, t) for t in ts], K.L.w // 8, [tuple(t) for t in ts])
    w8 = p[1]; n = max(p[0]) + w8 + 16; P, N = bytearray(n), bytearray(n); m = (1 << wd) - 1; i = 0
    for q in p[0]:
        f = cur & m; cur >>= wd
        if f: v = f >> 1; (N if f & 1 else P)[q:q + 16] = v.to_bytes(16, 'little')
    return int.from_bytes(P, 'little') - int.from_bytes(N, 'little')
def reexp(cs, ts, al, be):
    r = exact_reexp(cs, ts, al, be); den, d = r; o, e = [], 0
    for t in ts:
        v = d.get(t, 0); w = round(Q(v, den)) if den != 1 else v; o.append(w); e += abs(v - w * den)
    return o, -(-e // den)
def exact_reexp(cs, ts, al, be):
    d = {tuple(t): v for t, v in zip(ts, cs) if v}; D = max(max(t) for t in ts); den = 1
    for ax in range(3):
        H = math.lcm(al[ax].denominator, be[ax].denominator); a, b = al[ax].numerator * (H // al[ax].denominator), be[ax].numerator * (H // be[ax].denominator); pa, pb, ph = [1], [1], [1]
        for _ in range(D): pa.append(pa[-1] * a); pb.append(pb[-1] * b); ph.append(ph[-1] * H)
        T = [[math.comb(n, k) * pa[n - k] * pb[k] * ph[D - n] for k in range(n + 1)] for n in range(D + 1)]; o = {}
        for t, v in d.items():
            n = t[ax]; q = T[n]
            for k in range(n + 1):
                c = q[k]
                if c: s = t[:ax] + (k,) + t[ax + 1:]; o[s] = o.get(s, 0) + v * c
        d = o; den *= ph[D]
    return den, d
def on():
    M.cmulC, M.hiB, M.n1 = cmulC, hiB, n1; X1.decMixGo = decMixGo
    import ea_piece_v1 as P; P.reexp = reexp
def off():
    M.cmulC, M.hiB, M.n1 = OLD['cmulC'], OLD['hiB'], OLD['n1']; X1.decMixGo = OLD['decMixGo']
on()
