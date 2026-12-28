"""exact integer copy of the Lean arithmetic (same formulas, same order), used to make the helping data; slots of 256 bits, scale 2^64"""
import math, sys
from cutgen import Dsc, Z0
sys.setrecursionlimit(10000)
W=256; NS=209; SH=64; S50=1<<SH; P64=1<<120; P124=1<<236; HB=1<<255
MON=sorted([(i,j,k) for i in range(5) for j in range(5) for k in range(5) if i+j+k<=4],key=lambda m:(sum(m),tuple(-t for t in m)))
lowE=[21*(i+j+k)+j+5*k for i,j,k in MON]; DGR=[e//21 for e in lowE]
OF=sum(HB<<(W*e) for e in range(NS)); OL=sum(HB<<(W*e) for e in range(105))
def pack(cs): return sum(c<<(W*e) for c,e in zip(cs,lowE) if c)
def dig(X):
    b=(X+OL).to_bytes(32*105+1,'little'); return [int.from_bytes(b[32*e:32*e+32],'little')-HB for e in lowE]
def nN(a,b):
    if a<=b: return b+((242*a)>>10)+1 if 2*a<=b else ((842*b+607*a)>>10)+1
    return a+((242*b)>>10)+1 if 2*b<=a else ((842*a+607*b)>>10)+1
CNT=[0]
class T4:
    __slots__=('x','y','m','r','ok','_n','_d','src')
    def __init__(s,x,y,m,r,ok=True): s.x,s.y,s.m,s.r,s.ok,s._n,s._d=x,y,m,r,ok,None,None
    def add(a,b): return T4(a.x+b.x,a.y+b.y,a.m+b.m,a.r+b.r,a.ok and b.ok)
    def neg(a): return T4(-a.x,-a.y,a.m,a.r,a.ok)
    def sub(a,b): return T4(a.x-b.x,a.y-b.y,a.m+b.m,a.r+b.r,a.ok and b.ok)
    def nsm(a,k): return T4(k*a.x,k*a.y,k*a.m,k*a.r,a.ok)
    def dg(a):
        if a._d is None: a._d=(dig(a.x),dig(a.y))
        return a._d
    def nrm(a):
        """n, u1, u2, u3, u4"""
        if a._n is None:
            dx,dy=a.dg(); sx=sy=0; u=[0]*6
            for d,x,y in zip(DGR,dx,dy):
                p=x if x>=0 else -x-1; q=y if y>=0 else -y-1; sx+=p; sy+=q; u[d]+=p+q+2
            for k in (3,2,1): u[k]+=u[k+1]
            a._n=(nN(sx+35,sy+35),u[1],u[2],u[3],u[4])
        return a._n
    @property
    def n(a): return a.nrm()[0]
    @property
    def sm(a): return a.m<P64
    def mul(a,b):
        CNT[0]+=1
        X=a.x*b.x-a.y*b.y; Y=a.x*b.y+a.y*b.x; na,a1,a2,a3,a4=a.nrm(); nb,b1,b2,b3,b4=b.nrm()
        t=(a1-a2)*b4+(a2-a3)*b3+(a3-a4)*b2+a4*b1
        return T4(red(X),red(Y),((na*nb)>>62)+1,((t+(na*b.r+(nb+b.r)*a.r))>>64)+51,a.ok and b.ok and a.sm and b.sm and na*nb<=P124)
    def nm(a): return a.nrm()[0]+a.r
    @property
    def nmOK(a): return a.ok and a.sm
    def tidy(a): return a
    def wide(a,R): return T4(a.x,a.y,a.m,a.r+R,a.ok)
    def guard(a,g): return T4(a.x,a.y,a.m,a.r,a.ok and g)
    def c0(a): dx,dy=a.dg(); return dx[0],dy[0]
    def toD(a):
        cx,cy=a.c0(); d=a.sub(con(cx,cy,0)); return Dsc(cx<<20,cy<<20,d.nm()<<20)
    def poly(a):
        """float coefficients"""
        dx,dy=a.dg(); return [complex(x/S50,y/S50) for x,y in zip(dx,dy)]
def red(X):
    b=(X+OF).to_bytes(32*NS+1,'little'); return sum(((int.from_bytes(b[32*e+8:32*e+32],'little'))-(1<<191))<<(W*e) for e in lowE)
def con(p,q,r): return T4(p,q,abs(p)+abs(q),r)
ONE=con(S50,0,0); ZERO=con(0,0,0)
def tube(xs,ys,r): return T4(pack(xs),pack(ys),sum(abs(v) for v in xs)+sum(abs(v) for v in ys),r)
def inv(s,n):
    ie=s.mul(n).sub(ONE); e=ie.nm(); R=(n.nm()*e)//(S50-e if S50>e else 1)+1; return n.wide(R).guard(ie.nmOK and n.nmOK and e<S50)
def root(A,g,k): d=A.sub(g.mul(g)); i=inv(g,k); R=((d.nm()*i.nm())>>64)+1; return g.wide(R).guard(d.nmOK and i.nmOK)
def m3(m,d): return m.mul(d).mul(d).mul(d)
def cub(d): return d.mul(d).mul(d)
def dot(p,q): return p[0].mul(q[0]).add(p[1].mul(q[1])).add(p[2].mul(q[2]))
class PT: pass
def mkP4(Wt,X,Y,d):
    P=PT(); D=d.mul(X); E=d.mul(Y); P.p=d.mul(D); P.q=d.mul(E); P.W=Wt; P.la=Wt.mul(E).mul(E).nsm(3); P.ka=Wt.mul(D).mul(D).nsm(3); return P
def pF(P,U,V): return P.la.mul(U).add(P.W.mul(V))
def pQ(P,U,V): return P.la.mul(U).mul(U).sub(P.ka.mul(V).mul(V))
def pC(P,U,V): return P.la.mul(U).mul(U).mul(P.q.mul(U)).add(P.ka.mul(V).mul(V).mul(P.p.mul(V))).nsm(5).add(P.W.mul(U).mul(V).mul(P.q.mul(U).add(P.p.mul(V))).nsm(9))
def om(e,a): return ONE.sub(a) if e else ONE.add(a)
def op(e,a): return ONE.add(a) if e else ONE.sub(a)
_q3=math.isqrt(3<<126); ZE=(ONE,con(-(1<<63),_q3,1),con(-(1<<63),-_q3,1))
class Core:
    """label-free part; L: dict of T4; D: dict with ir2, b, n (3x3), R, iQ, iw"""
    def __init__(s,L,D,e2,e3):
        L_=s.L=L; s.D=D; s.e2,s.e3=e2,e3; one=ONE
        s.P12=mkP4(L['r2'].mul(m3(L['m1'],L['d12'])),one.sub(L['x2']),one.sub(L['y2']),L['d12']); s.P13=mkP4(L['r3'].mul(m3(L['m1'],L['d13'])),one.sub(L['x3']),one.sub(L['y3']),L['d13'])
        s.P23=mkP4(L['r2'].mul(L['r3']).mul(m3(L['m1'],L['d23'])),L['X23'],L['Y23'],L['d23']); s.P25=mkP4(L['r2'].mul(m3(L['m5'],L['d25'])),L['x2'],L['y2'],L['d25']); s.P35=mkP4(L['r3'].mul(m3(L['m5'],L['d35'])),L['x3'],L['y3'],L['d35'])
        s.ir2=inv(L['r2'],D['ir2']); s.A=L['r3'].mul(L['x3']).neg().mul(s.ir2); x3=L['x3']; m5=L['m5']; k12=s.P12.ka.add(s.P13.ka); k35=s.P35.ka.add(s.P13.ka)
        s.h=[[k12.add(m5.nsm(3)),k12.neg(),s.P13.ka],[m5.nsm(3),s.P25.ka.add(s.P35.ka),s.P35.ka.neg()],[s.P13.ka.neg(),k35,k35.add(s.P23.ka).neg()]]
        s.g=[s.P12.W.mul(s.A).add(s.P13.W.mul(x3)),s.P25.W.mul(s.A).add(s.P35.W.mul(x3)).neg(),s.P23.W.mul(s.A.sub(x3)).sub(s.P35.W.mul(x3).add(s.P13.W.mul(x3))).sub(L['r3'].mul(x3).nsm(2))]
    def solve(s):
        D=s.D; b,n=D['b'],D['n']; res=[s.g[i].sub(dot(s.h[i],b)).tidy() for i in range(3)]; s.q=[]; s.E=[]; ok=True
        for i in range(3):
            t=dot(n[i],res); s.q.append(t.nm()); ok=ok and t.ok; row=[]
            for j in range(3):
                e=(ONE if i==j else ZERO).sub(dot(n[i],[s.h[k][j] for k in range(3)])); ok=ok and e.ok; row.append(e.nm())
            s.E.append(row)
        if D.get('R') is None:
            import numpy as np
            E=np.array([[float(v)/S50 for v in r] for r in s.E]); q=np.array([float(v) for v in s.q]); rho=max(abs(np.linalg.eigvals(E))); s.rho=rho
            if rho>=1: s.ok=False; return False
            R=np.linalg.solve(np.eye(3)-E,q); D['R']=[int(x*1.02)+10 for x in R]
        R=D['R']; s.ok=ok and all((s.q[i]<<64)+sum(s.E[i][j]*R[j] for j in range(3))<(R[i]<<64) for i in range(3)); s.a,s.b,s.c=[b[i].wide(R[i]).guard(s.ok) for i in range(3)]; return s.ok
    def rest(s):
        L=s.L; A,a,b,c=s.A,s.a,s.b,s.c; x3,m5=L['x3'],L['m5']; ab=a.sub(b); abc=ab.add(c); bc=b.sub(c); An=A.neg(); x3n=x3.neg(); Ax=A.sub(x3); e2,e3=s.e2,s.e3; one=ONE
        s.Q2=pQ(s.P12,An,ab).add(pQ(s.P13,x3n,abc)).add(pQ(s.P23,Ax,c)).add(pQ(s.P25,A,b)).add(pQ(s.P35,x3,bc)).sub(m5.nsm(3).mul(a).mul(a)).tidy()
        s.C4=pC(s.P12,An,ab).add(pC(s.P13,x3n,abc)).add(pC(s.P23,Ax,c)).add(pC(s.P25,A,b)).add(pC(s.P35,x3,bc)).add(m5.nsm(15).mul(a).mul(a).mul(a)).tidy()
        s.V5=pF(s.P12,An,ab).add(pF(s.P13,x3n,abc)).add(m5.mul(a)).add(a.nsm(2)).tidy(); s.DB=L['r5'].mul(s.V5).add(m5.mul(a).add(pF(s.P25,A,b)).add(pF(s.P35,x3,bc))).tidy()
        r2,r3,r5,a2,a3,rho,Y,y2,y3=[L[k] for k in ('r2','r3','r5','a2','a3','rho','Y','y2','y3')]
        s.R3=cub(rho); s.r=rho.mul(rho).neg(); s.a23=cub(a2); s.a33=cub(a3); s.W1=one.sub(s.R3); s.W2=s.a23.mul(om(e2,s.R3)); s.W3=s.a33.mul(om(e3,s.R3)); s.dW=s.W2.sub(s.W1).tidy(); s.iw=inv(s.dW.mul(s.dW),s.D['iw'])
        aA=a2.mul(a2).mul(A); s.T2=r2.mul(a2.mul(aA.mul(aA)).mul(om(e2,s.R3))).add(r3.mul(a3.mul(om(e3,s.R3)))).tidy(); s.sW=s.W1.add(r2.mul(s.W2)).add(r3.mul(s.W3)).tidy(); q1=s.r.mul(s.r).mul(rho)
        s.Sh=Y.add(one).mul(one.sub(q1)).add(r2.mul(Y.add(y2).mul(a2.mul(om(e2,q1))))).add(r3.mul(Y.add(y3).mul(a3.mul(om(e3,q1))))).neg().tidy(); s.Bh=Y.add(one).add(r2.mul(Y.add(y2))).add(r3.mul(Y.add(y3))).add(r5.mul(Y)).tidy()
        s.sh=one.add(r2.mul(a2)).add(r3.mul(a3)); s.BS=L['m1'].mul(s.Bh.mul(s.sh)); s.iq=inv(s.Q2,s.D['iQ']); s.iK=s.iq.mul(s.T2.nsm(9).sub(s.dW.mul(s.iq.mul(s.C4)))); s.m53=cub(m5); s.m54=m5.mul(m5).mul(m5.mul(m5)); return s.ir2.ok and s.iq.ok and s.iw.ok
class Lab:
    def __init__(s,C,E):
        L=C.L; s.C=C; s.E=E; ze=ZE[E['z']]; one=ONE; r=C.r; s.den=one.add(r).mul(one.add(r.mul(ze))); s.il=inv(s.den,E['il']); s.ir=inv(r,E['ir']); s.al6=cub(s.den.mul(s.ir)); s.al3=root(s.al6,E['g'],E['k']); s.ia=r.mul(s.il); s.bs=one.sub(r.mul(r).mul(ze)).mul(s.ia); s.q3=r.mul(ze).mul(C.R3)
        s.Rh=s.ia.mul(one.add(s.q3).add(L['r2'].mul(C.a23.mul(op(C.e2,s.q3)))).add(L['r3'].mul(C.a33.mul(op(C.e3,s.q3))))).neg(); s.ok=s.il.ok and s.ir.ok and s.al3.ok
    def co(s,sg):
        """the seven coefficients before the multipliers"""
        C=s.C; L=C.L; l=s.al3 if sg>0 else s.al3.neg(); r5,m5,Y=L['r5'],L['m5'],L['Y']; kz=s.bs.mul(l.mul(r5.mul(Y)).sub(C.Bh)); bb=kz.mul(C.iw.mul(C.Q2))
        Ph=s.bs.mul(l.sub(ONE).mul(r5.mul(C.W1)).sub(C.sW).add(C.dW.mul(C.iq.mul(C.DB.sub(l.mul(r5.mul(C.V5)))))))
        return [cub(bb),C.m54.mul(l),C.m54.mul(ONE.add(C.r))],[bb.mul(C.BS).nsm(3).neg(),bb.mul(C.Sh.mul(m5)).nsm(3),C.m53.mul(l.mul(s.Rh)).nsm(3).neg(),C.m53.mul(kz.mul(C.iK).add(Ph.nsm(3)).sub(ONE.add(C.r).mul(s.Rh).nsm(3)))]
    def rows(s,co,nA,nB):
        A=[t.mul(nA) for t in co[0]]; Bq=[t.mul(nB) for t in co[1]]; return all(t.ok for t in A+Bq),[[A[0].toD(),Z0,Z0,A[1].toD(),A[2].toD()],[t.toD() for t in Bq]]
