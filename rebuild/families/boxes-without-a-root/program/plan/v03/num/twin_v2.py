import cmath, math, sys
P40=1<<40; ONE=(P40,0,0); ZERO=(0,0,0)
def nu1(M,m):
    if 5*m<=2*M: return M+(26*m)//256+1 if 5*m<=M else (247*M+75*m)//256+1
    return (227*M+122*m)//256+1 if 3*m<=2*M else (199*M+164*m)//256+1
def nl1(M,m):
    if 5*m<=2*M: return (254*M+25*m)//256 if 5*m<=M else (245*M+74*m)//256
    return (226*M+120*m)//256 if 3*m<=2*M else (198*M+162*m)//256
def nub(x,y):
    x=abs(x); y=abs(y); return nu1(y,x) if x<=y else nu1(x,y)
def nlb(x,y):
    x=abs(x); y=abs(y); return nl1(y,x) if x<=y else nl1(x,y)
def add(d,e): return (d[0]+e[0],d[1]+e[1],d[2]+e[2])
def neg(d): return (-d[0],-d[1],d[2])
def sub(d,e): return (d[0]-e[0],d[1]-e[1],d[2]+e[2])
def conj(d): return (d[0],-d[1],d[2])
def mul(d,e):
    a,b,r=d; c,f,s=e
    return ((a*c-b*f)>>40,(a*f+b*c)>>40,((nub(a,b)*s+nub(c,f)*r+r*s)>>40)+3)
def hi(d): return nub(d[0],d[1])+d[2]
def lo(d): return max(nlb(d[0],d[1])-d[2],0)
def nz(d): return d[2]*d[2]+1<=d[0]*d[0]+d[1]*d[1]
def nray(d): return d[2]+1<=abs(d[1]) or (d[0]<0 and d[2]<=-d[0]-1)
def cube(z): return mul(mul(z,z),z)
def dv(a,b): return a//b if b>0 else 0
def ts(a,b): return a-b if a>b else 0
def rootRho(dp,dq,s): S=(s[0],s[1],0); return dv(hi(sub(dq,mul(mul(S,S),dp)))<<40,lo(dp))+1
def rootR(dp,dq,s):
    q=rootRho(dp,dq,s)<<40; n=2*nlb(*s); return dv(q,ts(n,2*dv(q,n)))+2
def rootOK(dp,dq,s,dl): n=nlb(*s); return 1<=lo(dp) and dl<=n and (rootRho(dp,dq,s)<<40)<=dl*ts(2*n,dl)
def dinvOK(d): return d[2]*d[2]+1<=d[0]*d[0]+d[1]*d[1]
def sdiv(a,n):
    return a//n if a>=0 else -((-a)//n)
def dinv(d):
    n=d[0]*d[0]+d[1]*d[1]-d[2]*d[2]
    if n<=0: return (0,0,0)
    return (sdiv(d[0]<<80,n),sdiv(-d[1]<<80,n),(d[2]<<80)//n+3)
def sqRho(dw,s): S=(s[0],s[1],0); return hi(sub(dw,mul(S,S)))
def sqR2(dw,s):
    q=sqRho(dw,s)<<40; n=2*nlb(*s); return dv(q,ts(n,2*dv(q,n)))+2
def sqOK(dw,s,dl): n=nlb(*s); return dl<=n and (sqRho(dw,s)<<40)<=dl*ts(2*n,dl)
def quo(dp,dq,s): return (s[0],s[1],dv(hi(sub(dq,mul((s[0],s[1],0),dp)))<<40,lo(dp))+1)
def quoOK(dp): return 1<=lo(dp)
OM1=(-(1<<39),952205001410,2); OM2=(-(1<<39),-952205001410,2)
def cbRho(dp,dq,s): return dv(hi(sub(dq,mul(cube((s[0],s[1],0)),dp)))<<40,lo(dp))+1
def cbAll(dp,dq,s):
    rho=cbRho(dp,dq,s); n=nlb(*s); e=dv((400<<80)*rho,297*n*n)+1; g=ts(173*n,100*e); R=dv((10000<<80)*rho,g*g)+1
    ok=1<=lo(dp) and 100*e+1<=173*n and (400<<80)*rho<=297*n*n*e and (10000<<80)*rho<=R*g*g
    return ok,R
def wf(c): return ((c%16777216)-8388608)*1048576
def wenc(z):
    a=round(z.real*1048576); b=round(z.imag*1048576)
    if not(-8388608<=a<8388608 and -8388608<=b<8388608): return None
    return (a+8388608,b+8388608),(a*1048576,b*1048576)
def wencg(z):
    a=round(z.real*1024); b=round(z.imag*1024)
    if not(-8388608<=a<8388608 and -8388608<=b<8388608): return None
    return (a+8388608,b+8388608),(a<<30,b<<30)
def cen(d): return complex(d[0]/P40,d[1]/P40)
class Bits:
    __slots__=('v','n')
    def __init__(s,v=0,n=0): s.v=v; s.n=n
    def put(s,v,n): s.v|=v<<s.n; s.n+=n; return s
    def app(s,o): s.v|=o.v<<s.n; s.n+=o.n; return s
def rng(l,h): c=(l+h)>>1; return (c,0,abs(h-c)+1)
class BD: pass
def mkBD(M,A,a,kap,ik,w):
    B=BD(); om=sub(ONE,M); B.a=a; B.a1=mul(om,A); P2=add(mul(om,add(ONE,mul(A,M))),mul(add(M,M),a)); B.P2=P2; mu=mul(add(M,M),quo(P2,ONE,w[0])); B.f=sub(ONE,mul(mu,add(B.a1,a))); B.f1=add(ONE,B.f); B.a2=mul(a,a); B.nu=neg(mul(mu,a)); B.kap=kap; B.ik=ik
    B.K=mul(mul(a,add(B.a1,a)),B.f1); B.b=neg(mul(a,B.f)); B.b2=mul(B.a2,mul(B.f,B.f)); B.am=sub(a,ONE); B.bm=sub(B.b,ONE); B.qa=add(ONE,quo(B.am,ONE,w[1])); B.qb=add(ONE,quo(B.bm,ONE,w[2])); B.qa3=cube(B.qa); B.qb3=cube(B.qb); B.ab=mul(a,B.f1); B.nk=mul(B.nu,B.K)
    B.ok=quoOK(P2) and quoOK(B.am) and quoOK(B.bm); return B
def fl(z,k=20): return (round(z.real*(1<<k))<<(40-k),round(z.imag*(1<<k))<<(40-k))
def wbase(M,A,a):
    m,A_,a_=cen(M),cen(A),cen(a); P2=(1-m)*(1+A_*m)+2*m*a_; f=1-2*m/P2*((1-m)*A_+a_); b=-a_*f; return (fl(1/P2,30),fl(1/(a_-1),30),fl(1/(b-1),30))
class Base:
    def __init__(s,bx,u):
        s0,s1,A0,A1,T0,T1=bx; s.bx=bx; s.u=u; M=rng((s0*s0)>>40,((s1*s1)>>40)+1); A=rng(A0,A1); T=rng(T0,T1); d=hi(mul(M,T)); kd=(9*P40,0,((2*(d*d))>>40)+1); s.kok=d<=(1<<38) and quoOK(kd); I=quo(kd,ONE,(122167958641,0)); a=mul(u,u); s.w=wbase(M,A,a); s.B=mkBD(M,A,a,kd,I,s.w); s.w2=wbase(M,neg(A),s.B.b); s.B2=mkBD(M,neg(A),s.B.b,kd,I,s.w2); s.M=M
    def radii(s,e0,X0):
        s.e0=e0; s.X0=X0; nh=hi(s.B.nu); t=(e0**3*P40-(1<<120)*nh); l=0
        if t>0:
            t//=(P40+nh); l=int(t**(1/3));
            while l**3>t: l-=1
            while (l+1)**3<=t: l+=1
        s.l0=min(l,e0); z=-(-(1<<80)//X0); s.Z0=-(-z//(1<<24))*(1<<24); s.ok=s.kok and s.B.ok and s.B2.ok and s.l0<=e0 and s.l0**3*(P40+nh)+(nh<<120)<=e0**3*P40 and s.X0*s.Z0>=1<<80
class QE: pass
def mz(m,d,e): return d if m else mul(d,e)
def mkQ0(B,r,iq,k):
    Q=QE(); r2=mul(r,r); t=mul(cube(k),r); q1=mul(add(r,ONE),iq); f2=mul(B.f,B.f); u=mul(B.a2,q1); nt=mul(B.nu,t); qb=mul(f2,iq)
    Q.sg=ONE; Q.p2=B.ik; Q.p3=mul(B.a,add(mul(B.a,add(mul(add(qb,B.f),B.ik),mul(t,sub(q1,B.f1)))),mul(B.a1,mul(B.f1,sub(B.ik,t))))); Q.p0=neg(mul(B.a2,add(mul(qb,B.ik),mul(t,q1)))); Q.cu=mul(nt,sub(u,B.K)); Q.cv=neg(mul(nt,u)); Q.d3=add(Q.p3,Q.cu); Q.d0=add(Q.p0,Q.cv)
    Q.kr=mul(mul(t,r2),B.ab); Q.qs=B.qa3; Q.qt=mul(r2,B.qb3); Q.r=r; Q.r2=r2; return Q
def mkQ1(B,r,k):
    Q=QE(); r2=mul(r,r); t=mul(cube(k),r); f2=mul(B.f,B.f); e=mul(sub(sub(mul(f2,r),ONE),B.nu),B.ik); g=mul(t,sub(r2,f2)); n2=mul(B.nu,B.nu)
    Q.sg=B.nu; Q.p2=mul(B.nu,B.ik); Q.p3=mul(B.a2,add(e,g)); Q.p0=ZERO; Q.d3=mul(B.a2,add(e,add(g,mul(B.nu,g)))); Q.d0=ZERO; Q.cu=mul(mul(B.nu,B.a2),g); Q.cv=ZERO; Q.kr=mul(mul(t,r2),B.ab); Q.qs=mul(n2,B.qa3); Q.qt=mul(mul(n2,r2),B.qb3); Q.r=r; Q.r2=r2; return Q
def sqR(h): return h+(107*h)//256+1
def eout(l,H,cx,cy,h): return H+sqR(h)+1<=nlb(cx,cy) or nub(cx,cy)+sqR(h)+1<=l
OPT=dict(lb=1,inv=1,size=1)
def es(L,M,xw,sx,Y,kr,H2,HA,XA,MA,PA,G3,HB,XB,MB):
    if nz(add(L,XA)): return 1
    if nz(add(M,XB)): return 2
    if nray(mul(add(sub(MB,MA),kr),xw)): return 3
    if OPT['lb']:
        if (hi(mul(G3,add(PA,Y)))<<40)+1<=lo(sub(H2,G3))*lo(M): return 4
        if (hi(Y)<<40)+1<=lo(sx)*lo(sub(HA,HB)): return 5
        return 0
    if nz(add(mul(sub(H2,G3),M),mul(G3,add(PA,Y)))): return 4
    if nz(sub(mul(sx,sub(HA,HB)),Y)): return 5
    return 0
STAT={}
def size(m,qs,L,xa,ax,X,Z):
    x3l=lo(X)**3; x3h=hi(X)**3; zl=P40 if m else lo(Z); zh=P40 if m else hi(Z)
    return hi(qs)*x3h*x3h*hi(ax)**2*zh**2+1<=(lo(L)**2*lo(xa)**3)<<240 or ((hi(L)**2*hi(xa)**3)<<240)+1<=lo(qs)*x3l*x3l*lo(ax)**2*zl**2
def st(k): STAT[k]=STAT.get(k,0)+1
def leaf2(m,B,Q,lo_,hi_,cx,cy,h):
    if eout(lo_,hi_,cx,cy,h): st('out'); return Bits(1,3)
    D=(cx,cy,sqR(h)); X=D if m else ONE; Z=ONE if m else D; x2=mul(X,X); x3=mul(x2,X); z2=mul(Z,Z) if not m else ONE; z3=mul(z2,Z) if not m else ONE
    x2z=mz(m,x2,Z); L=add(add(mul(x2z,Q.p2),mul(Q.p3,x3)),mz(m,Q.p0,z3)); xa=sub(x2,mz(m,B.a,z2)); ax=sub(mz(m,B.a2,z2),x2); x6=mul(x3,x3)
    if OPT['size'] and size(m,Q.qs,L,xa,ax,X,Z): st('s1'); return Bits(2,3)
    if nz(sub(mul(mul(L,L),cube(xa)),mz(m,mul(mul(Q.qs,x6),mul(ax,ax)),z2))): st('t1'); return Bits(3,3)
    y2=mul(Q.r2,x2); M=add(add(mul(x2z,Q.p2),mul(Q.d3,x3)),mz(m,Q.d0,z3)); yb=sub(y2,mz(m,B.b,z2)); by=sub(mz(m,B.b2,z2),y2)
    if OPT['size'] and size(m,Q.qt,M,yb,by,X,Z): st('s2'); return Bits(6,3)
    if nz(sub(mul(mul(M,M),cube(yb)),mz(m,mul(mul(Q.qt,x6),mul(by,by)),z2))): st('t2'); return Bits(4,3)
    if lo(xa)<1 or lo(yb)<1: return None
    if OPT['inv']:
        if not (dinvOK(xa) and dinvOK(yb)): return None
        w2=mul(B.qa,dinv(xa)); w3=mul(B.qb,dinv(yb)); g2=wenc(cmath.sqrt(cen(w2))); g3=wenc(cmath.sqrt(cen(w3)))
        if g2 is None or g3 is None: return None
        R2=sqR2(w2,g2[1]); R3=sqR2(w3,g3[1])
        if not (sqOK(w2,g2[1],R2) and sqOK(w3,g3[1],R3)): return None
    else:
        g2=wenc(cmath.sqrt(cen(B.qa)/cen(xa))); g3=wenc(cmath.sqrt(cen(B.qb)/cen(yb)))
        if g2 is None or g3 is None: return None
        R2=rootR(xa,B.qa,g2[1]); R3=rootR(yb,B.qb,g3[1])
        if not(rootOK(xa,B.qa,g2[1],R2) and rootOK(yb,B.qb,g3[1],R3)): return None
    G2=(g2[1][0],g2[1][1],R2); G3_=(g3[1][0],g3[1][1],R3); H2=cube(G2); G3=mul(Q.r,cube(G3_)); HA=mz(m,mul(H2,ax),Z); MA=mz(m,mul(H2,B.am),z3); HB=mz(m,mul(G3,by),Z); MB=mz(m,mul(Q.r2,mul(G3,B.bm)),z3)
    sx=mul(Q.sg,x3); xw=mul(x3,conj(mul(B.b,sub(x3,mz(m,ONE,z3))))); E1=sub(mz(m,B.nk,z2),mul(sub(Q.r2,ONE),x2)); Y=add(mul(Q.cu,x3),mz(m,Q.cv,z3)); XA=mul(sx,HA); XB=mul(sx,HB); PA=mul(mz(m,mul(sx,H2),Z),E1)
    for a in (0,1):
        for b in (0,1):
            t2=[neg(v) if a else v for v in (H2,HA,XA,MA,PA)]; t3=[neg(v) if b else v for v in (G3,HB,XB,MB)]
            if not es(L,M,xw,sx,Y,Q.kr,*t2,*t3): return None
    st('t6'); o=Bits(5,3)
    for f in (*g2[0],*g3[0]): o.put(f,24)
    return o
class Fail(Exception): pass
CNT=[0]
def run2(leaf,cx,cy,h,d,hmin):
    CNT[0]+=1; o=leaf(cx,cy,h)
    if o is not None: return o,1
    if h<=hmin or h%2: raise Fail((cx/P40,cy/P40,h/P40))
    k=h//2; o=Bits(7,3); n=1
    for sx in (-1,1):
        for sy in (-1,1):
            q,c=run2(leaf,cx+sx*k,cy+sy*k,k,d+1,hmin); o.app(q); n+=c
    return o,n
def lwr(l,cx,cy,h): v=ts(nlb(cx,cy),sqR(h)); return v if l<=v else l
def wbd(L): return (1<<160)//(L*L*L)+1
def qnode(m,B,lo_,hi_,cx,cy,h,hmin,rmax,tok,rmin=0):
    D=(cx,cy,sqR(h)); o=Bits(tok,3)
    if tok==5:
        L=lwr(lo_,cx,cy,h)
        if not m or L<1: return None
        dq=add(ONE,mul(B.nu,sub(ONE,(0,0,wbd(L)))))
    else:
        X=D if m else ONE; Z=ONE if m else D; x3=cube(X); z3=ONE if m else mul(ONE,cube(Z))
        if lo(x3)<1: return None
        w0=wencg(cen(z3)/cen(x3))
        if w0 is None: return None
        dq=add(ONE,mul(B.nu,sub(ONE,quo(x3,z3,w0[1])))); o.put(w0[0][0],24); o.put(w0[0][1],24)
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
    IQ=quo(lq,ONE,iq[1]); n=1
    Qs=[mkQ0(B,Rs[0],IQ,ks[0][1]),mkQ0(B,Rs[0],IQ,neg(ks[0][1])),mkQ1(B,Rs[1],ks[1][1]),mkQ1(B,Rs[1],neg(ks[1][1])),mkQ1(B,Rs[2],ks[2][1]),mkQ1(B,Rs[2],neg(ks[2][1]))]
    for i,Q in enumerate(Qs):
        q,c=run2(lambda x,y,hh: leaf2(m,B,Q,lo_,hi_,x,y,hh),cx,cy,h,0,hmin); o.app(q); n+=c; STAT['n%d'%i]=STAT.get('n%d'%i,0)+c
    st('q%d'%tok); return o,n
class T:
    __slots__=('bits','cost','kids','h')
def stage1(leaf,cx,cy,h,h1min):
    t=T(); t.h=h; o=leaf(cx,cy,h)
    if o is not None: t.bits,t.cost=o; t.kids=None; return t
    if h<=h1min or h%2: raise Fail(('stage1',cx/P40,cy/P40,h/P40))
    k=h//2; t.kids=[stage1(leaf,cx+sx*k,cy+sy*k,k,h1min) for sx in (-1,1) for sy in (-1,1)]; t.cost=1+sum(q.cost for q in t.kids); t.bits=Bits(7,3)
    for q in t.kids: t.bits.app(q.bits)
    return t
def cover_mid(m,B,lo_,hi_,H,hq,hmin,rmax,h1min,rq=None):
    rq=rq or 6*rmax
    def leaf(cx,cy,h):
        if eout(lo_,hi_,cx,cy,h): return Bits(1,3),1
        if h>hq: return None
        for tok,rm in ((5,rmax),(6,rmax),(5,rq),(6,rq)):
            if tok==5 and not m: continue
            if rm==rq and h>h1min*8: continue
            try:
                o=qnode(m,B,lo_,hi_,cx,cy,h,hmin,rm,tok)
                if o: return o
            except Fail: st('refail')
        return None
    return stage1(leaf,0,0,H,h1min)
class LD: pass
def mkLD(B,x,w2,H2,H3,SA,SB):
    L=LD(); L.b2=B.b2; L.w1=mul(w2,add(ONE,mul(x,add(sub(B.K,B.a2),mul(B.kap,SA))))); L.a2=B.a2; L.xw=mul(mul(x,w2),B.K); L.f=B.f; L.g3=cube(B.f1); L.kf=mul(mul(B.kap,B.kap),cube(B.f)); L.ab=B.ab; L.kA=mul(B.kap,SA); L.kB=mul(B.kap,SB); L.mA=mul(B.kap,mul(H2,B.am)); L.mB=mul(B.kap,mul(H3,B.bm)); return L
def lt2(r,r2,r3,W,V,ab,kA,kB,mA,mB):
    return nz(add(sub(kA,mul(r,kB)),mul(sub(r,ONE),W))) or nray(mul(sub(mul(sub(mul(r3,mB),mA),V),mul(r2,mul(ab,W))),conj(mul(V,sub(r3,ONE)))))
def lleaf(L,cx,cy,h):
    if eout(0,P40,cx,cy,h): st('lout'); return Bits(1,3)
    r=(cx,cy,sqR(h)); r2=mul(r,r); q=add(add(ONE,r),r2); W=sub(L.b2,mul(q,L.w1)); V=add(mul(L.a2,add(r,ONE)),mul(q,L.xw))
    if nz(sub(mul(mul(W,W),mul(L.g3,cube(add(r2,L.f)))),mul(L.kf,mul(r2,mul(V,V))))): st('l1'); return Bits(3,3)
    r3=mul(r2,r)
    if lt2(r,r2,r3,W,V,L.ab,L.kA,L.kB,L.mA,L.mB) and lt2(r,r2,r3,W,V,L.ab,L.kA,neg(L.kB),L.mA,neg(L.mB)): st('l2'); return Bits(5,3)
    return None
def lbranch(B,R2,x,i1,cx,cy,h,hmin):
    x2=mul(x,x); y2=mul(R2,x2); xa=sub(x2,B.a); yb=sub(y2,B.b); d1=sub(ONE,cube(x))
    if not quoOK(d1) or lo(xa)<1 or lo(yb)<1: return None
    g2=wenc(cmath.sqrt(cen(B.qa)/cen(xa))); g3=wenc(cmath.sqrt(cen(B.qb)/cen(yb)))
    if g2 is None or g3 is None: return None
    a=rootR(xa,B.qa,g2[1]); b=rootR(yb,B.qb,g3[1])
    if not(rootOK(xa,B.qa,g2[1],a) and rootOK(yb,B.qb,g3[1],b)): return None
    G2=(g2[1][0],g2[1][1],a); G3=(g3[1][0],g3[1][1],b); w2=mul(x2,quo(d1,ONE,i1)); o=Bits(); n=0
    for G in (G2,neg(G2)):
        H2=cube(G); H3=cube(G3); L=mkLD(B,x,w2,H2,H3,mul(H2,sub(B.a2,x2)),mul(H3,sub(B.b2,y2))); q,c=run2(lambda X,Y,hh: lleaf(L,X,Y,hh),cx,cy,h,0,hmin); o.app(q); n+=c
    return (*g2[0],*g3[0]),o,n
def cover_light(B,xh,hq,hmin,h1min,force6=False):
    def leaf(cx,cy,h):
        if eout(0,P40,cx,cy,h): return Bits(1,3),1
        if h>hq: return None
        r=(cx,cy,sqR(h)); R2=mul(r,r); dp=sub(add(ONE,B.nu),cube(r))
        if xh**3*hi(dp)+1<=(1<<120)*lo(B.nu): st('l_x_out'); return Bits(2,3),1
        if not force6:
            try:
                v=lbranch(B,R2,(0,0,xh),(P40,0),cx,cy,h,hmin)
                if v:
                    o=Bits(4,3)
                    for f in v[0]: o.put(f,24)
                    st('q4'); return o.app(v[1]),v[2]+1
            except Fail: pass
        try:
            if lo(dp)>=1 and lo(B.nu)>=1:
                s=wenc((cen(B.nu)/cen(dp))**(1/3)); ok,R=cbAll(dp,B.nu,s[1])
                if ok:
                    x0=(s[1][0],s[1][1],R); i1=wenc(1/(1-cen(cube(x0)))); xs=[x0,mul(OM1,x0),mul(OM2,x0)]; vs=[lbranch(B,R2,x,i1[1],cx,cy,h,hmin) for x in xs]
                    if all(vs):
                        o=Bits(6,3)
                        for f in (*s[0],*i1[0],*vs[0][0],*vs[1][0],*vs[2][0]): o.put(f,24)
                        for v in vs: o.app(v[1])
                        st('q6'); return o,sum(v[2] for v in vs)+1
        except Fail: pass
        if h<=h1min: raise Fail(('light',cx/P40,cy/P40,h/P40))
        return None
    return stage1(leaf,0,0,P40,h1min)
