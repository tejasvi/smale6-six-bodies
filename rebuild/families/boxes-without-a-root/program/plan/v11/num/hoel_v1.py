import sys
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from twin_v2 import *
import twin_v2 as tw
HALF=(1<<39,0,0)
class MH: pass
def mkMH(b):
    W=MH(); M=b.M; A=rng(b.bx[2],b.bx[3]); om=sub(ONE,M); X=mul(A,M); W.m1=M; W.m2=mul(HALF,mul(om,add(ONE,X))); W.m3=mul(HALF,mul(om,sub(ONE,X))); W.m12=mul(W.m1,W.m2); W.m13=mul(W.m1,W.m3); W.m23=mul(W.m2,W.m3); W.iqa=sub(ONE,dinv(b.B.a)); W.iqb=sub(ONE,dinv(b.B.b)); W.kh=hi(b.B.kap); W.ok=nz(b.B.a) and nz(b.B.b); return W
def posl(T): return ts(T[0],T[2]) if T[0]>=0 else 0
def hs(W,X,x3,r,r2,k1,H2,G3,g2,g3,nb,T):
    ln=lo(nb)
    if ln<1: return False
    hn=hi(nb); ml=(lo(W.m3)*((posl(T)<<80)//(hn*hn)))>>40; mh=((hi(W.m3)*((hi(T)<<80)//(ln*ln)+1))>>40)+1; md=rng(ml,mh)
    V=add(md,mul(x3,add(mul(W.m2,mul(H2,W.iqa)),mul(W.m3,mul(r2,mul(G3,W.iqb)))))); E=add(mul(X,add(add(mul(W.m12,g2),mul(W.m13,mul(r,g3))),add(mul(W.m23,k1),mul(md,add(W.m2,mul(W.m3,r)))))),mul(W.m1,md))
    return (((W.kh*mh+(1<<80))*hi(E)**3)<<80)+1<=(24*ml*ml+9895604649984*ml+((posl(W.m12)+posl(W.m13)+posl(W.m23))<<40))**3*lo(V)
def hleaf2(B,W,Q,k1,cx,cy,h):
    X=(cx,cy,sqR(h)); x2=mul(X,X); x3=mul(x2,X); xa=sub(x2,B.a); y2=mul(Q.r2,x2); yb=sub(y2,B.b)
    if not (nz(xa) and nz(yb)): return None
    w2=mul(B.qa,dinv(xa)); w3=mul(B.qb,dinv(yb)); s2=wenc(cmath.sqrt(cen(w2))); s3=wenc(cmath.sqrt(cen(w3)))
    if s2 is None or s3 is None: return None
    R2=sqR2(w2,s2[1]); R3=sqR2(w3,s3[1])
    if not (sqOK(w2,s2[1],R2) and sqOK(w3,s3[1],R3)): return None
    g2=(s2[1][0],s2[1][1],R2); g3=(s3[1][0],s3[1][1],R3); L=add(add(mul(x2,Q.p2),mul(Q.p3,x3)),Q.p0); M=add(add(mul(x2,Q.p2),mul(Q.d3,x3)),Q.d0); nb=mul(B.b,sub(x3,ONE)); xw=mul(x3,conj(nb)); sx=mul(Q.sg,x3); Y=add(mul(Q.cu,x3),Q.cv)
    H2=cube(g2); HA=mul(H2,sub(B.a2,x2)); XA=mul(sx,HA); MA=mul(H2,B.am); PA=mul(mul(sx,H2),sub(B.nk,mul(sub(Q.r2,ONE),x2))); G3=mul(Q.r,cube(g3)); HB=mul(G3,sub(B.b2,y2)); XB=mul(sx,HB); MB=mul(Q.r2,mul(G3,B.bm)); use=0
    for a in (0,1):
        for b in (0,1):
            t2=[neg(v) if a else v for v in (H2,HA,XA,MA,PA)]; t3=[neg(v) if b else v for v in (G3,HB,XB,MB)]
            if es(L,M,xw,sx,Y,Q.kr,*t2,*t3): continue
            T=mul(add(sub(t3[3],t2[3]),Q.kr),xw)
            if not hs(W,X,x3,Q.r,Q.r2,k1,t2[0],t3[0],neg(g2) if a else g2,neg(g3) if b else g3,nb,T): return None
            use+=1
    st('h%d'%use); o=Bits(0,3)
    for f in (*s2[0],*s3[0]): o.put(f,24)
    return o
def hnode(b,W,cx,cy,h,hmin,rmax,tok,hh):
    B=b.B; lo_,hi_=b.l0,b.X0; X=(cx,cy,sqR(h)); o=Bits(tok,3)
    if tok==5:
        L=lwr(lo_,cx,cy,h)
        if L<1: return None
        dq=add(ONE,mul(B.nu,sub(ONE,(0,0,wbd(L)))))
    else:
        x3=cube(X)
        if lo(x3)<1: return None
        w0=wencg(1/cen(x3))
        if w0 is None: return None
        dq=add(ONE,mul(B.nu,sub(ONE,quo(x3,ONE,w0[1])))); o.put(w0[0][0],24); o.put(w0[0][1],24)
    s=wenc(cen(dq)**(1/3)); ok,R=cbAll(ONE,dq,s[1])
    if not ok or R>rmax: return None
    R0=(s[1][0],s[1][1],R); lq=add(add(ONE,R0),mul(R0,R0))
    if not quoOK(lq): return None
    iq=wenc(1/cen(lq)); Rs=[R0,mul(OM1,R0),mul(OM2,R0)]; ks=[]
    for r in Rs:
        p=mul(B.f1,add(mul(r,r),B.f))
        if lo(p)<1: return None
        k=wenc(cmath.sqrt(cen(B.f)/cen(p))) if p[0] or p[1] else None
        if k is None: return None
        rr=rootR(p,B.f,k[1])
        if not rootOK(p,B.f,k[1],rr): return None
        ks.append((k,(k[1][0],k[1][1],rr)))
    for f in (*s[0],*iq[0],*ks[0][0][0],*ks[1][0][0],*ks[2][0][0]): o.put(f,24)
    IQ=quo(lq,ONE,iq[1]); n=1; k0,k1,k2=[k[1] for k in ks]
    Qs=[(mkQ0(B,Rs[0],IQ,k0),mul(k0,Rs[0])),(mkQ0(B,Rs[0],IQ,neg(k0)),mul(neg(k0),Rs[0])),(mkQ1(B,Rs[1],k1),mul(k1,Rs[1])),(mkQ1(B,Rs[1],neg(k1)),mul(neg(k1),Rs[1])),(mkQ1(B,Rs[2],k2),mul(k2,Rs[2])),(mkQ1(B,Rs[2],neg(k2)),mul(neg(k2),Rs[2]))]
    def leaf(Q,kk):
        def f(x,y,hw):
            q=leaf2(True,B,Q,lo_,hi_,x,y,hw)
            return q if q is not None or hw>hh else hleaf2(B,W,Q,kk,x,y,hw)
        return f
    for Q,kk in Qs:
        q,c=run2(leaf(Q,kk),cx,cy,h,0,hmin); o.app(q); n+=c
    return o,n
