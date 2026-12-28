import sys, math; sys.dont_write_bytecode = True
import pk2_xg_twin_v1 as X1
import pk2_mixtm5_twin_v1 as M
from fractions import Fraction as Q
OLD = X1.decMixGo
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
    X1.decMixGo = decMixGo
    import ea_piece_v1 as P; P.reexp = reexp
def off(): X1.decMixGo = OLD
on()
