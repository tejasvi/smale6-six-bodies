"""Base tables over one slab of s and one square of u2: affine discs z = z0 + z1 e + z2 w + z3 conj(w) with e real in [-1, 1] (first order in s^2), |w| <= 1, u2 = u0 + r w.
A and T come from the root row by one Krawczyk step; AW is the window in A and T of the slab in hand."""
from discs import *
Z=(0,0,0)
def aadd(a,b): return tuple(add(p,q) for p,q in zip(a,b))
def aneg(a): return tuple(neg(p) for p in a)
def asub(a,b): return tuple(sub(p,q) for p,q in zip(a,b))
def acs(d): return (d,Z,Z,Z)
def asum(a): return hi(a[1])+hi(a[2])+hi(a[3])
def amul(a,b):
    d=mul(a[0],b[0]); return ((d[0],d[1],d[2]+((asum(a)*asum(b))>>40)+1),)+tuple(add(mul(a[0],b[i]),mul(a[i],b[0])) for i in (1,2,3))
def hull(a): return (a[0][0],a[0][1],a[0][2]+asum(a))
def rI(d): return (-d[1],d[0],d[2])
def arI(a): return tuple(rI(d) for d in a)
def dbl(a): return aadd(a,a)
def tpl(a): return aadd(dbl(a),a)
def qdr(a): return dbl(dbl(a))
AONE=acs(ONE); AIMAG=acs((0,P40,0)); ATWO=acs((2*P40,0,0))
class NoTab(Exception): pass
def aquo(dp,dq,w):
    """w: four exact pairs"""
    W=tuple((x,y,0) for x,y in w); P=hull(dp)
    if lo(P)<1: raise NoTab('quo')
    R=hull(asub(dq,amul(W,dp))); q=quo(P,R,(0,0)); return (add(W[0],q),W[1],W[2],W[3])
def acen(a): return [cen(d) for d in a]
def rd(z): return (round(z.real*P40),round(z.imag*P40))
def wquo(dp,dq):
    """witness of the quotient dq / dp: first order"""
    p=acen(dp); q=acen(dq); q0=q[0]/p[0]; return [rd(q0)]+[rd((q[i]-q0*p[i])/p[0]) for i in (1,2,3)]
def par(d,i):
    """real parameter disc (c,0,r) as affine disc in direction i"""
    a=[(d[0],0,0),Z,Z,Z]; a[i]=(d[2],0,0); return tuple(a)
def coefs(E,A,T):
    """c4, c3, c2 of the root row"""
    ET=amul(E,T); t1=asub(AONE,ET); tp=aadd(t1,AIMAG); tp2=amul(tp,tp); om=asub(AONE,E); X=amul(E,A); M2=amul(om,aadd(AONE,X)); M3=amul(om,asub(AONE,X)); om3=amul(amul(om,om),om); AT=amul(A,T)
    g=aadd(aadd(dbl(arI(aadd(tpl(A),arI(T)))),amul(E,asub(amul(T,T),arI(dbl(tpl(AT)))))),amul(amul(X,X),asub(dbl(arI(amul(t1,A))),tpl(amul(T,aadd(AONE,t1))))))
    return amul(tp2,amul(M2,M2)),amul(tp2,amul(E,M2)),aadd(qdr(amul(tp2,amul(E,E))),amul(om3,g)),om,X,M2,M3
def aF(c4,c3,c2,u):
    u2=amul(u,u); return aadd(aadd(amul(c4,aadd(amul(u2,u2),dbl(u))),amul(c3,aadd(qdr(amul(u2,u)),ATWO))),amul(c2,u2))
class Tab: pass
def floatP(e, z):
    A, T = .5, 2.6
    for _ in range(60):
        tp = 1 - e * T + 1j; om = 1 - e; m2 = om * (1 + e * A); q = tp * tp * m2 * m2 * (z * z + 2 / z) + tp * tp * e * m2 * (4 * z + 2 / z ** 2) + 4 * tp * tp * e * e; r = -q / om ** 3 - e * (T * T - 6j * A * T) - (e * A) ** 2 * (2j * (1 - e * T) * A - 3 * T * (2 - e * T)); P = r / 2j; A, T = P.real / 3, P.imag
    return A, T
def cj(d): return (d[0], -d[1], d[2])
def mE(b): return rng((b[0] * b[0]) >> 40, ((b[1] * b[1]) >> 40) + 1)
AW = (int(.4375 * P40), int(.5625 * P40), int(155 / 64 * P40), 3 * P40)
def sadd(p, q): return tuple(add(a, b) for a, b in zip(p, q))
def smul(p, q): return (mul(p[0], q[0]), mul(p[1], q[1]), add(mul(p[2], q[0]), mul(p[1], q[2])), add(mul(p[3], q[0]), mul(p[1], q[3])))
def sc(d): return (d, d, Z, Z)
def sneg(p): return tuple(neg(a) for a in p)
def sI(p): return tuple(rI(a) for a in p)
def sdbl(p): return sadd(p, p)
def stpl(p): return sadd(sdbl(p), p)
def sqdr(p): return sdbl(sdbl(p))
S1 = sc(ONE); S2 = sc((2 * P40, 0, 0)); SI = sc((0, P40, 0))
def sF(E, A, T, u):
    """slopes of the root row in A and T; E, u discs, A, T slope quadruples"""
    e = sc(E); U = sc(u); U2 = smul(U, U); t1 = sadd(S1, sneg(smul(e, T))); tp = sadd(t1, SI); tp2 = smul(tp, tp); om = sadd(S1, sneg(e)); X = smul(e, A); M2 = smul(om, sadd(S1, X)); AT = smul(A, T)
    g = sadd(sadd(sdbl(sI(sadd(stpl(A), sI(T)))), smul(e, sadd(smul(T, T), sneg(sI(sdbl(stpl(AT))))))), smul(smul(X, X), sadd(sdbl(sI(smul(t1, A))), sneg(stpl(smul(T, sadd(S1, t1)))))))
    c4 = smul(tp2, smul(M2, M2)); c3 = smul(tp2, smul(e, M2)); c2 = sadd(sqdr(smul(tp2, smul(e, e))), smul(smul(smul(om, om), om), g))
    return sadd(sadd(smul(c4, sadd(smul(U2, U2), sdbl(U))), smul(c3, sadd(sqdr(smul(U2, U)), S2))), smul(c2, U2))
def cdiv(a, b): return -(-a // b)
def solveK(bs, U, win=AW):
    E = mE(bs); aE = par(E, 1); u = ((U[0], U[1], 0), Z, (U[2], 0, 0), Z); z = complex(U[0], U[1]) / P40; r = U[2] / P40; e0 = E[0] / P40; de = E[2] / P40; A0, T0 = floatP(e0, z)
    # first order by central differences (witness only)
    k = 1e-5; dp = (complex(*floatP(e0 + k, z)) - complex(*floatP(e0 - k, z))) / (2 * k) * de
    fx = [(a - b) / (2 * k) * r for a, b in zip(floatP(e0, z + k), floatP(e0, z - k))]; fy = [(a - b) / (2 * k) * r for a, b in zip(floatP(e0, z + 1j * k), floatP(e0, z - 1j * k))]
    def wit(c0, ce, cx, cy): w = complex(cx, -cy) / 2; return ((round(c0 * P40), 0, 0), (round(ce * P40), 0, 0), (round(w.real * P40), round(w.imag * P40), 0), (round(w.real * P40), -round(w.imag * P40), 0))
    As = wit(A0, dp.real, fx[0], fy[0]); Ts = wit(T0, dp.imag, fx[1], fy[1]); c4, c3, c2 = coefs(aE, As, Ts)[:3]; R = hull(aF(c4, c3, c2, u)); rho = hi(R)
    S = sF(E, (rng(win[0], win[1]), hull(As), ONE, Z), (rng(win[2], win[3]), hull(Ts), Z, ONE), U); al, be = S[2], S[3]; ga = mul(al, cj(be)); Dn = abs(ga[1]) - ga[2]
    if Dn <= 0: raise NoTab('slope')
    rA = cdiv(rho * hi(be), Dn) + 1; rT = cdiv(rho * hi(al), Dn) + 1
    A = ((As[0][0], 0, rA),) + As[1:]; T = ((Ts[0][0], 0, rT),) + Ts[1:]; return E, aE, A, T, u, [(rho, rA, rT, Dn)]
def atabC(bs, U, win=AW):
    E, aE, aA, aT, u, tr = solveK(bs, U, win); t = Tab(); t.bx = bs; t.u = U; t.U = U; t.A = hull(aA); t.T = hull(aT); t.aA = aA; t.aT = aT; om = asub(AONE, aE); X = amul(aE, aA); M2 = amul(om, aadd(AONE, X)); M3 = amul(om, asub(AONE, X)); w = []
    a = amul(u, u); a1 = amul(om, aA); Ea = dbl(amul(aE, a)); P2 = aadd(M2, Ea)
    def Q(p, q): v = wquo(p, q); w.append(v); return aquo(p, q, v)
    f = Q(P2, M3); f1 = aadd(AONE, f); nu = aneg(Q(P2, Ea)); b = aneg(amul(a, f)); ab = asub(a, b); a2 = amul(a, a); b2 = amul(b, b); K = amul(aadd(a1, a), ab); am = asub(a, AONE); bm = asub(b, AONE); qa = aadd(AONE, Q(am, AONE)); qb = aadd(AONE, Q(bm, AONE)); qa3 = amul(amul(qa, qa), qa); qb3 = amul(amul(qb, qb), qb); nk = amul(nu, K)
    d = hi(mul(E, rng(win[2], win[3]))); kd = (9 * P40, 0, ((2 * (d * d)) >> 40) + 1)
    if not (d <= (1 << 38) and quoOK(kd)): raise NoTab('kap %.4f' % (d / P40))
    ik = quo(kd, ONE, (122167958641, 0)); fb = Q(f, AONE); nu2 = Q(M2, Ea); K2 = amul(asub(b, a1), aneg(ab)); nk2 = amul(nu2, K2)
    def mk(**k):
        B = BD(); B.kap = kd; B.ik = ik; B.ok = True
        for n, v in k.items(): setattr(B, n, hull(v))
        return B
    t.B = mk(a=a, a1=a1, a2=a2, f=f, f1=f1, nu=nu, K=K, b=b, b2=b2, qa=qa, qb=qb, qa3=qa3, qb3=qb3, am=am, bm=bm, ab=ab, nk=nk); t.B2 = mk(a=b, a1=aneg(a1), a2=b2, f=fb, f1=aadd(AONE, fb), nu=nu2, K=K2, b=a, b2=a2, qa=qb, qb=qa, qa3=qb3, qb3=qa3, am=bm, bm=am, ab=aneg(ab), nk=nk2)
    H = acs((1 << 39, 0, 0)); m2 = amul(H, M2); m3 = amul(H, M3); t.wit = w
    class MH: pass
    V = MH(); V.m1 = hull(aE); V.m2 = hull(m2); V.m3 = hull(m3); V.m12 = hull(amul(aE, m2)); V.m13 = hull(amul(aE, m3)); V.m23 = hull(amul(m2, m3)); V.iqa = hull(asub(AONE, Q(a, AONE))); V.iqb = hull(asub(AONE, Q(b, AONE))); V.kh = hi(kd); V.ok = True; t.W = V; t.kok = True; t.M = E; t.tr = tr; return t
def atabK(bs, U, win=None): return atabC(bs, U, AW if win is None else win)
