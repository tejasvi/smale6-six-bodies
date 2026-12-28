import sys,cmath,math
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__))); sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from twin_v2 import *
import frgen_v1 as FR
Z=(0,0,0)
def cst(x,y): return (x,y,0)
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
AONE=acs(ONE); IUNIT=acs((0,P40,0)); ATWO=acs((2*P40,0,0))
class NoTab(Exception): pass
def aquo(dp,dq,w):
    W=tuple((x,y,0) for x,y in w); P=hull(dp)
    if lo(P)<1: raise NoTab('quo')
    R=hull(asub(dq,amul(W,dp))); q=quo(P,R,(0,0)); return (add(W[0],q),W[1],W[2],W[3])
def acen(a): return [cen(d) for d in a]
def rd(z): return (round(z.real*P40),round(z.imag*P40))
def wquo(dp,dq):
    p=acen(dp); q=acen(dq); q0=q[0]/p[0]; return [rd(q0)]+[rd((q[i]-q0*p[i])/p[0]) for i in (1,2,3)]
def par(d,i):
    a=[(d[0],0,0),Z,Z,Z]; a[i]=(d[2],0,0); return tuple(a)
def coefs(E,A,T):
    ET=amul(E,T); t1=asub(AONE,ET); tp=aadd(t1,IUNIT); tp2=amul(tp,tp); om=asub(AONE,E); X=amul(E,A); M2=amul(om,aadd(AONE,X)); M3=amul(om,asub(AONE,X)); om3=amul(amul(om,om),om); AT=amul(A,T)
    g=aadd(aadd(dbl(arI(aadd(tpl(A),arI(T)))),amul(E,asub(amul(T,T),arI(dbl(tpl(AT)))))),amul(amul(X,X),asub(dbl(arI(amul(t1,A))),tpl(amul(T,aadd(AONE,t1))))))
    return amul(tp2,amul(M2,M2)),amul(tp2,amul(E,M2)),aadd(qdr(amul(tp2,amul(E,E))),amul(om3,g)),om,X,M2,M3
def aF(c4,c3,c2,u):
    u2=amul(u,u); return aadd(aadd(amul(c4,aadd(amul(u2,u2),dbl(u))),amul(c3,aadd(qdr(amul(u2,u)),ATWO))),amul(c2,u2))
class Tab: pass
def icb_(n):
    k=int(round(float(n)**(1/3)))
    while k**3>n: k-=1
    while (k+1)**3<=n: k+=1
    return k
def kapw(E):
    T=P40; T2=T*T; h,l=hi(E),lo(E)
    if h>=T: return None
    t0=icb_((T-h)*T2); q=(T-l)*T2; t1=icb_(q); t1+= t1**3<q; t1=min(t1,T)
    if t0<1: return None
    up=-(-((t0*t0+T2)**3+T*t0**3*T2)//(t0**3*T2)); dn=((t1*t1+T2)**3+T*t1**3*T2)//(t1**3*T2); c=(up+dn)//2; r=max(up-c,c-dn)+1; return t0,t1,c,r,round(T*T/c)
def atab(bx,U,near=None):
    E,A,T=mM(bx),rng(bx[2],bx[3]),rng(bx[4],bx[5]); aE,aA,aT=par(E,1),par(A,2),par(T,3); c4,c3,c2,om,X,M2,M3=coefs(aE,aA,aT); t=Tab(); t.bx=bx; t.U=U
    z=FR.rootnear(bx,cen(U) if near is None else near); C=FR.mkCo(bx); u0=rd(z)
    if not FR.inD((u0[0],u0[1],0),U): raise NoTab('root outside')
    c=[acen(q) for q in (c4,c3,c2)]; f4=z**4+2*z; f3=4*z**3+2; dF=c[0][0]*(4*z**3+2)+c[1][0]*12*z*z+c[2][0]*2*z
    wu=[u0]+[rd(-(c[0][i]*f4+c[1][i]*f3+c[2][i]*z*z)/dF) for i in (1,2,3)]; Wu=tuple((x,y,0) for x,y in wu); F=hull(aF(c4,c3,c2,Wu)); G=FR.dd(C,hull(Wu),U)
    if lo(G)<1: raise NoTab('dd')
    q=quo(G,F,(0,0)); u=(add(Wu[0],q),Wu[1],Wu[2],Wu[3]); t.u=hull(u); t.rem=u[0][2]
    a=amul(u,u); a1=amul(om,aA); Ea=dbl(amul(aE,a)); P2=aadd(M2,Ea); w=[wu]
    def Q(p,q): v=wquo(p,q); w.append(v); return aquo(p,q,v)
    f=Q(P2,M3); f1=aadd(AONE,f); nu=aneg(Q(P2,Ea)); b=aneg(amul(a,f)); ab=asub(a,b); a2=amul(a,a); b2=amul(b,b); K=amul(aadd(a1,a),ab); am=asub(a,AONE); bm=asub(b,AONE); qa=aadd(AONE,Q(am,AONE)); qb=aadd(AONE,Q(bm,AONE)); qa3=amul(amul(qa,qa),qa); qb3=amul(amul(qb,qb),qb); nk=amul(nu,K)
    dd_=mul(E,T); d=hi(dd_); kd=(9*P40,0,((2*(d*d))>>40)+1); t.wk=None
    if d<=87960930222 and quoOK(kd): ik=quo(kd,ONE,(122167958641,0))
    else:
        t.wk=kapw(dd_)
        if t.wk is None or bx[4]<0: raise NoTab('kap')
        kd=(t.wk[2],0,t.wk[3]); ik=quo(kd,ONE,(t.wk[4],0))
    fb=Q(f,AONE); nu2=Q(M2,Ea); K2=amul(asub(b,a1),aneg(ab)); nk2=amul(nu2,K2)
    def mk(**k):
        B=BD(); B.kap=kd; B.ik=ik; B.ok=True
        for n,v in k.items(): setattr(B,n,hull(v))
        return B
    t.B=mk(a=a,a1=a1,a2=a2,f=f,f1=f1,nu=nu,K=K,b=b,b2=b2,qa=qa,qb=qb,qa3=qa3,qb3=qb3,am=am,bm=bm,ab=ab,nk=nk)
    t.B2=mk(a=b,a1=aneg(a1),a2=b2,f=fb,f1=aadd(AONE,fb),nu=nu2,K=K2,b=a,b2=a2,qa=qb,qb=qa,qa3=qb3,qb3=qa3,am=bm,bm=am,ab=aneg(ab),nk=nk2)
    H=acs((1<<39,0,0)); m2=amul(H,M2); m3=amul(H,M3); t.wit=w
    class MH: pass
    V=MH(); V.m1=hull(aE); V.m2=hull(m2); V.m3=hull(m3); V.m12=hull(amul(aE,m2)); V.m13=hull(amul(aE,m3)); V.m23=hull(amul(m2,m3)); V.iqa=hull(asub(AONE,Q(a,AONE))); V.iqb=hull(asub(AONE,Q(b,AONE))); V.kh=hi(kd); V.ok=True; t.W=V; t.kok=True; t.M=E; return t
def mM(bx): s0,s1=bx[0],bx[1]; return rng((s0*s0)>>40,((s1*s1)>>40)+1)
if __name__=='__main__':
    sys.argv=[sys.argv[0]]+sys.argv[1:]; from hpt1 import base,roots
    s,A,T=map(float,sys.argv[1:4]); u0=min(roots(s,A,T),key=lambda v:abs(v-complex(sys.argv[4]))); ds,dA,dT=map(float,sys.argv[5:8]); b,c,r,_=base(s,A,T,u0,ds,dA,dT,f=1.5,X0=3.0,mar=1.0); U=(b.u[0],b.u[1],int(float(sys.argv[8])*b.u[2])); t=atab(b.bx,U); print('spread of u %.6f'%r,'affine disc %.6f remainder %.6f'%(t.u[2]/P40,t.rem/P40))
    def vals(s,A,T,u):
        m1=s*s; om=1-m1; a=u*u; a1=om*A; P2=om*(1+A*m1)+2*m1*a; mu=2*m1/P2; f=1-mu*(a1+a); f1=1+f; nu=-mu*a; K=a*(a1+a)*f1; b=-a*f; return dict(a=a,a1=a1,f=f,f1=f1,a2=a*a,nu=nu,K=K,b=b,b2=b*b,am=a-1,bm=b-1,qa=a/(a-1),qb=b/(b-1),ab=a-b,nk=nu*K,qa3=(a/(a-1))**3,qb3=(b/(b-1))**3)
    P=[]
    for i in (-1,0,1):
        for j in (-1,0,1):
            for k in (-1,0,1): v=min(roots(s+i*ds,A+j*dA,T+k*dT),key=lambda v:abs(v-u0)); P.append(vals(s+i*ds,A+j*dA,T+k*dT,v))
    for n in P[0]:
        v=[p[n] for p in P]; D=getattr(t.B,n); c=complex((max(z.real for z in v)+min(z.real for z in v))/2,(max(z.imag for z in v)+min(z.imag for z in v))/2); sp=max(abs(z-c) for z in v); ok=all(abs(z-cen(D))<=D[2]/P40*(1+1e-9)+1e-11 for z in v); print('%-4s'%n,'disc %.6f spread %.6f ratio %.2f'%(D[2]/P40,sp,D[2]/P40/max(sp,1e-12)),'holds',ok)
