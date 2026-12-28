from twin_v2 import *
class LD3: pass
def mkLD3(B,ix,H2,H3,SA,SB):
    L=LD3(); L.kA=mul(B.kap,SA); L.kB=mul(B.kap,SB); L.c0=mul(B.nu,add(add(ix,sub(B.K,B.a2)),L.kA)); L.b2=B.b2; L.a2=B.a2; L.nk=B.nk; L.f=B.f; L.g3=cube(B.f1); L.kf=mul(mul(B.kap,B.kap),cube(B.f)); L.ab=B.ab; L.mA=mul(B.kap,mul(H2,B.am)); L.mB=mul(B.kap,mul(H3,B.bm)); return L
def lt3(r,r2,r3,W,V,ab,kA,kB,mA,mB):
    if nz(add(sub(kA,mul(r,kB)),W)): return True
    return nray(mul(sub(mul(sub(mul(r3,mB),mA),V),mul(r2,mul(ab,W))),conj(mul(V,sub(r3,ONE)))))
def lleaf3(L,cx,cy,h):
    if eout(0,P40,cx,cy,h): return Bits(1,3)
    r=(cx,cy,sqR(h)); r2=mul(r,r); W=add(L.c0,mul(L.b2,sub(r,ONE))); V=sub(mul(L.a2,sub(r2,ONE)),L.nk)
    if nz(sub(mul(mul(W,W),mul(L.g3,cube(add(r2,L.f)))),mul(L.kf,mul(r2,mul(V,V))))): st('l1'); return Bits(3,3)
    r3=mul(r2,r)
    if lt3(r,r2,r3,W,V,L.ab,L.kA,L.kB,L.mA,L.mB) and lt3(r,r2,r3,W,V,L.ab,L.kA,neg(L.kB),L.mA,neg(L.mB)): st('l2'); return Bits(5,3)
    return None
def lbranch3(B,R2,x,cx,cy,h,hmin):
    x2=mul(x,x); y2=mul(R2,x2); xa=sub(x2,B.a); yb=sub(y2,B.b)
    if lo(x)<1 or lo(xa)<1 or lo(yb)<1: return None
    wx=wencg(1/cen(x)); g2=wenc(cmath.sqrt(cen(B.qa)/cen(xa))); g3=wenc(cmath.sqrt(cen(B.qb)/cen(yb)))
    if wx is None or g2 is None or g3 is None: return None
    a=rootR(xa,B.qa,g2[1]); b=rootR(yb,B.qb,g3[1])
    if not(rootOK(xa,B.qa,g2[1],a) and rootOK(yb,B.qb,g3[1],b)): return None
    ix=quo(x,ONE,wx[1]); G2=(g2[1][0],g2[1][1],a); G3=(g3[1][0],g3[1][1],b); o=Bits(); n=0
    for G in (G2,neg(G2)):
        H2=cube(G); H3=cube(G3); L=mkLD3(B,ix,H2,H3,mul(H2,sub(B.a2,x2)),mul(H3,sub(B.b2,y2))); q,c=run2(lambda X,Y,hh: lleaf3(L,X,Y,hh),cx,cy,h,0,hmin); o.app(q); n+=c
    return (*wx[0],*g2[0],*g3[0]),o,n
def data3(B,cx,cy,h,hmin):
    r=(cx,cy,sqR(h)); R2=mul(r,r); dp=sub(add(ONE,B.nu),cube(r))
    if lo(dp)<1 or lo(B.nu)<1: return None
    s=wenc((cen(B.nu)/cen(dp))**(1/3)); ok,R=cbAll(dp,B.nu,s[1])
    if not ok: return None
    x0=(s[1][0],s[1][1],R); vs=[lbranch3(B,R2,x,cx,cy,h,hmin) for x in (x0,mul(OM1,x0),mul(OM2,x0))]
    if not all(vs): return None
    o=Bits(5,3)
    for f in (*s[0],*vs[0][0],*vs[1][0],*vs[2][0]): o.put(f,24)
    for v in vs: o.app(v[1])
    return o,sum(v[2] for v in vs)+1
