import sys, os, cmath, math
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H); sys.dont_write_bytecode = True
from c0_w3 import *
def cst3(k): z = cmath.exp(2j * math.pi * k / 3); return W(1) if k == 0 else M(MQ((0, 0, 0), XG.GQ(0, [round(z.real * Dn)] + [0] * 9, [round(z.imag * Dn)] + [0] * 9, 2)))
W3 = [cst3(k) for k in range(3)]
def cj(z): g = z.x.g; return M(MQ(z.x.e, XG.GQ(g.o, list(g.a), [-y for y in g.b], g.r)))
def star(z, k): return cj(z) if k == 0 else W3[k] * cj(z)
class Tr:
    __slots__ = ('f', 'g', 'a', 'b')
    def __init__(s, f, g, a=None, b=None): s.f, s.g, s.a, s.b = f, g, a, b
def oadd(x, y): return y if x is None else x if y is None else x + y
def osub(x, y): return x if y is None else -y if x is None else x - y
def omul(x, f): return None if x is None else x * f
def tadd(x, y): return Tr(x.f + y.f, x.g + y.g, oadd(x.a, y.a), oadd(x.b, y.b))
def tsub(x, y): return Tr(x.f - y.f, x.g - y.g, osub(x.a, y.a), osub(x.b, y.b))
def tmul(x, y): return Tr(x.f * y.f, x.g * y.g, oadd(omul(x.a, y.f), omul(y.a, x.g)), oadd(omul(x.b, y.f), omul(y.b, x.g)))
def tsq(x): return tmul(x, x)
def tcb(x): return tmul(tmul(x, x), x)
def rr(m): g = m.x.g; c = math.hypot(g.a[0], g.b[0]); return ((g.linL() + g.linQ() + g.r) / c) if c else 9e9
def chain(X, O0, Cd, td, E, rho2, rho3, full=False):

    M.E = E; one = W(1); ph = lambda m: int(round(math.atan2(m.x.g.b[0], m.x.g.a[0]) * 2 / (2 * math.pi / 3))) % 3; k = ph(X['d25']); assert all(ph(X[n]) == k for n in ('d12', 'd13', 'd23')), 'phases'
    kz = (2 * k) % 3; q, a3, x2, x3, d25 = O0, X['a3'], X['x2'], X['x3'], X['d25']; q_, a3_ = -cj(q), -cj(a3); x2_, x3_ = cj(x2), cj(x3); sq_, ab = q + q_, a3 + a3_; t2 = td * td; UU = W(2) * ((one - t2) * inv(one + t2))
    xx = (x3 * x3_) * ab; Dq = (xx * UU) * inv(rho2 * (sq_ + xx * inv(q * q_))); Dx2 = Dq * sq_; Dx3 = -((rho2 * inv(rho3)) * Dx2)
    T1, e = Tr(one, one), Tr(one, W3[k], None if k == 0 else one - W3[k]); tx2, tx3 = Tr(x2, x2_, Dx2), Tr(x3, x3_, Dx3); r2, r3 = Tr(rho2, rho2), Tr(rho3, rho3)
    td25 = Tr(d25, star(d25, k), None, one); tc25 = tcb(td25); tw = tadd(T1, tmul(tmul(r2, tx2), tc25)); tz2 = tmul(tx2, tsq(td25))
    z3 = X['x3'] * (X['d35'] * X['d35']); z3_ = star(z3, kz); ir3 = inv(rho3); n3 = tmul(tmul(tx3, tsq(tw)), Tr(ir3 * ir3, ir3 * ir3)); i3 = inv((z3 * z3 + z3 * z3_) + z3_ * z3_); tz3 = Tr(z3, z3_, omul(n3.a, i3), omul(n3.b, i3))
    def root2(d, P, n):
        d_ = star(d, k); s2 = d_ * d_; i = inv(P.f * (d + d_)); return Tr(d, d_, omul(osub(n.a, omul(P.a, s2)), i), omul(osub(n.b, omul(P.b, s2)), i))
    t12 = root2(X['d12'], tmul(tsub(T1, tx2), tsub(tmul(tz2, e), T1)), tz2); t13 = root2(X['d13'], tmul(tsub(T1, tx3), tsub(tmul(tz3, e), T1)), tz3); tz32 = tsub(tz3, tz2); t23 = root2(X['d23'], tmul(tsub(tx2, tx3), tz32), tmul(tz2, tz3))
    c12, c13, c23 = tcb(t12), tcb(t13), tcb(t23); X2, X3 = tmul(tx2, tz2), tmul(tx3, tz3)
    tq = tadd(tsub(tmul(tmul(X2, c13), tsub(T1, tmul(X3, e))), tmul(tmul(X3, c12), tsub(T1, tmul(X2, e)))), tmul(c23, tsub(X3, X2))); beta = -(tq.a * inv(tq.b))
    n5 = tmul(tmul(r3, tx3), tsub(tmul(tsub(c23, c12), tz32), tmul(tmul(X2, tsub(c13, c12)), tsub(tmul(tz3, e), T1)))); a5 = tmul(X2, tsub(T1, tc25)); i5 = inv(a5.f); r5 = n5.f * i5; r5_ = cj(r5); V0, V1 = (n5.a - a5.a * r5_) * i5, (n5.b - a5.b * r5_) * i5; D = V0 + V1 * beta
    osb = lambda x, y: osub(x, y); omu2 = lambda x, y: None if x is None or y is None else x * y; B0, B1 = osb(n5.a, omul(a5.a, r5_)), osb(n5.b, omul(a5.b, r5_)); D3 = osb(omu2(B0, tq.b), omu2(B1, tq.a))

    D2 = V0 * tq.b - V1 * tq.a
    return dict(k=k, r5=r5, D=D, D2=D2, D3=D3, V0=V0, V1=V1, beta=beta, A0=tq.a, A1=tq.b, Dx3=Dx3, tz3=tz3, t12=t12, t13=t13, t23=t23)
