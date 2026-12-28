from c0_lean1 import *
cN = lambda m: abs(m.x.g.a[0]) + abs(m.x.g.b[0])
def bstL(x, y): return x if x.x.g.r * cN(y) <= y.x.g.r * cN(x) else y
def cenF(F): g = F.x.g; return M(MQ(F.x.e, XG.GQ(g.o, list(g.a), list(g.b), 0)))
okm = lambda m: mok(m.x)
invL = lambda m: M(minv(m.x))
def sqS(N, D, w):
    c = cenF(w); cc = c + c
    if not (okm(D) and okm(cc)): return w
    i = invL(cc); return bstL(w, ((N * invL(D)) + c * c) * i - ((w - c) * (w - c)) * i)
def cuS(N, D, w):
    c = cenF(w); t = W(3) * (c * c)
    if not (okm(D) and okm(t)): return w
    i = invL(t); return bstL(w, (c + ((N * invL(D)) - (c * c) * c) * i) - (((w - c) * (w - c)) * (w + (c + c))) * i)
def e2S(A, B, C_, w):
    c = cenF(w); D = (W(3) * (A * (c * c))) - (W(2) * (B * c))
    if not okm(D): return w
    return bstL(w, c - ((((A * ((c * c) * c)) - (B * (c * c))) - C_) + ((w - c) * (w - c)) * ((A * (w + (c + c))) - B)) * invL(D))
cbL = lambda x: (x * x) * x
def refIx(O, x2, x3, rho2, rho3, n=3):

    one = W(1); a, o3, o4, v5, d = O[2], O[3], O[4], O[5] * invL(O[2]), invL(O[1])
    for _ in range(n):
        xa = x3 * (a * a); dd = d * d; n3 = sqS(x2, (one - x2) * ((x2 * dd) - one), o3); n4 = sqS(x2, (x2 - x3) * (one - x2 * invL(xa)), o4) if okm(xa) else o4; n5 = sqS(x3, (one - x3) * ((xa * dd) - one), v5)
        A = (x2 * cbL(n5)) * (invL(x3) - xa * dd); B = ((x3 * cbL(n3)) * (invL(x2) - x2 * dd)) - cbL(n4) * (x3 * invL(x2)); C_ = cbL(n4) * (x2 * invL(x3)); na = e2S(A, B, C_, a) if okm(x2) and okm(x3) else a
        nd = cuS(W(-1), (rho2 * x2) + ((rho3 * x3) * cbL(na)), d); a, o3, o4, v5, d = na, n3, n4, n5, nd
    return [O[0], bstL(O[1], invL(d)) if okm(d) else O[1], a, o3, o4, bstL(O[5], v5 * a)]
