"""mid_lists_v1.py (maker09, 2026-12-24): digit lists of a certificate in the letters of the kill programs, also for maker01's ratio kinds:
A2 = [a, g, E, f, X12, d13, X23] -> kind A with u4 = X12 E, u6 = X23 E;   B2 = [a, g, e, F, d12, X13, X23] -> kind B with u5 = X13 F, u6 = X23 F.
lists(d) -> (d in the kill letters, Y) with Y[j] = (real digits, imaginary digits, radius), units 2^-64: |re u - re poly| <= rad and the same for im, over the whole box, for every point of the tube.
Product of two enclosed numbers x = p + dp, y = r + dr (|re dp|, |im dp| <= rp and so on): x y - p r = p dr + r dp + dp dr; with l1 norms n(p) >= |re p| + |im p| :  |re|, |im| of it <= n(p) rr + n(r) rp + 2 rp rr.  Digits of p r are exact integers, divided by 2^64 and rounded (error below 1 a digit), monomials of degree above 6 go into the radius."""
import gen_cert_v1 as G1
S = 64
def l1(P): return sum(abs(v) for v in P.values())
def mulr(p, r):
    o = {}
    for m, a in p.items():
        for n, b in r.items(): k = (m[0] + n[0], m[1] + n[1], m[2] + n[2]); o[k] = o.get(k, 0) + a * b
    return o
def prod(P, rp, R, rr):
    """P, R = (re dict, im dict); -> ((re, im), radius) of the product"""
    re, im = mulr(P[0], R[0]), mulr(P[0], R[1])
    for k, v in mulr(P[1], R[1]).items(): re[k] = re.get(k, 0) - v
    for k, v in mulr(P[1], R[0]).items(): im[k] = im.get(k, 0) + v
    np, nr = l1(P[0]) + l1(P[1]), l1(R[0]) + l1(R[1]); extra = (np * rr + nr * rp + 2 * rp * rr >> S) + 2; out = []
    ex = []
    for Q in (re, im):
        o, e = {}, 0
        for k, v in Q.items():
            if sum(k) > 6: e += abs(v)
            else:
                w = (v + (1 << S - 1)) >> S
                if w: o[k] = w
                e += 1 << S
        out.append(o); ex.append((e >> S) + 1)
    return tuple(out), extra + max(ex)
def lists(d):
    P = G1.polys(d); P = [({tuple(int(t) for t in m): int(v) for m, v in a.items()}, {tuple(int(t) for t in m): int(v) for m, v in b.items()}) for a, b in P]; rad = [max(int(x), int(y)) for x, y in zip(d['rR'], d['rI'])]; k = d['kind']
    if k in ('A2', 'B2'):
        c, js = (2, (4, 6)) if k == 'A2' else (3, (5, 6))
        for j in js: P[j], rad[j] = prod(P[j], rad[j], P[c], rad[c])
        d = dict(d, kind=k[0], ratio_kind=k)
    return d, [G1.entry(P[j], rad[j], rad[j]) for j in range(7)]
