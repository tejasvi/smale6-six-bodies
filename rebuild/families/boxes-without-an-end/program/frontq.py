"""exact integer copy of the front in Lean: the record on a piece to the letters of the leaf, with helping data and Lean text"""
from leafq import *
from fractions import Fraction as Fr
import json, time, os
Q16=1<<16
def dn(v,k): return (abs(v)>>k)*(1 if v>=0 else -1)
def icbrt(n):
    if n<=0: return 0
    x=1<<((n.bit_length()+2)//3)
    while True:
        y=(2*x+n//(x*x))//3
        if y>=x: return x
        x=y
def pkn(t):
    xs,ys=t.src; f=lambda v: '0x%x'%sum((c+(1<<127))<<(128*i) for i,c in enumerate(v)); assert all(abs(c)<1<<126 for c in list(xs)+list(ys)); return '⟨%s, %s⟩'%(f(xs),f(ys))
def sin(v): return '⟨%s, %d⟩'%('true' if v<0 else 'false',abs(v))
# ------------------------------------------------------------------ rows and slopes (EBFrontF.Narrow)
def x_(i): return ('x',i)
def q_(k): return ('q',k)
OO=('one',)
def add_(a,b): return ('add',a,b)
def sub_(a,b): return ('sub',a,b)
def mul_(a,b): return ('mul',a,b)
def sq_(a): return ('sq',a)
def addO(a,b): return b if a is None else (a if b is None else a.add(b))
def subO(a,b): return a if b is None else (b.neg() if a is None else a.sub(b))
def addL(s,t):
    n=min(len(s),len(t)); return [addO(a,b) for a,b in zip(s,t)]+s[n:]+t[n:]
def subL(s,t):
    n=min(len(s),len(t)); return [subO(a,b) for a,b in zip(s,t)]+(s[n:] if len(s)>n else [subO(None,b) for b in t[n:]])
def mulL(c,s): return [None if a is None else c.mul(a) for a in s]
def unit(i): return [None]*i+[ONE]
def sl(e,P,X,Q):
    """(value at P, value at X, slopes)"""
    k=e[0]
    if k=='x': return P[e[1]],X[e[1]],unit(e[1])
    if k=='q': return Q[e[1]],Q[e[1]],[]
    if k=='one': return ONE,ONE,[]
    a=sl(e[1],P,X,Q)
    if k=='sq':
        if not a[2]: t=a[0].mul(a[0]); return t,t,[]
        return a[0].mul(a[0]),a[1].mul(a[1]),mulL(a[0].add(a[1]),a[2])
    b=sl(e[2],P,X,Q)
    if k=='add': return a[0].add(b[0]),a[1].add(b[1]),addL(a[2],b[2])
    if k=='sub': return a[0].sub(b[0]),a[1].sub(b[1]),subL(a[2],b[2])
    if k=='mul':
        if not a[2] and not b[2]: t=a[0].mul(b[0]); return t,t,[]
        return a[0].mul(b[0]),a[1].mul(b[1]),addL(mulL(b[0],a[2]),mulL(a[1],b[2]))
def comb(N,vs):
    o=[]
    for c,A in reversed(list(zip(N,vs))): o=addL(mulL(c,A[2]),o)
    return o
def combF(N,vs):
    l=[c.mul(A[0]) for c,A in zip(N,vs)]; o=l[-1]
    for t in reversed(l[:-1]): o=t.add(o)
    return o
def nar(P,X,Q,rows,N,what):
    """narrow tubes and radii"""
    vs=[sl(r,P,X,Q) for r in rows]; n=len(N); F=[]; E=np.zeros((n,n)); ok=True; S=[]
    for k in range(n):
        f=combF(N[k],vs); s=subL(unit(k),comb(N[k],vs)); ok=ok and f.nmOK and all(a is None or a.nmOK for a in s); F.append(f.nm()); m=[0 if a is None else a.nm() for a in s]+[0]*(n-len(s)); S.append(m); E[k]=[float(v)/S50 for v in m]
    rho=max(abs(np.linalg.eigvals(E)))
    if not ok or rho>=1: raise Bad('narrow step %s: contraction %.2f ok %s'%(what,rho,ok))
    R=[int(v*1.02)+10 for v in np.linalg.solve(np.eye(n)-E,np.array([float(v) for v in F]))]
    if not all(F[k]*S50+sum(S[k][j]*R[j] for j in range(n))<R[k]*S50 for k in range(n)): raise Bad('narrow step %s: radii'%what)
    return [p.wide(r) for p,r in zip(P,R)],R,rho
def num(e,x,q):
    """value and gradient (float arrays) of a row"""
    k=e[0]; n=len(x); z=np.zeros((n,)+x[0].shape,complex)
    if k=='x': z[e[1]]=1; return x[e[1]],z
    if k=='q': return q[e[1]],z
    if k=='one': return np.ones(x[0].shape,complex),z
    a=num(e[1],x,q)
    if k=='sq': return a[0]*a[0],2*a[0]*a[1]
    b=num(e[2],x,q)
    if k=='add': return a[0]+b[0],a[1]+b[1]
    if k=='sub': return a[0]-b[0],a[1]-b[1]
    return a[0]*b[0],a[0]*b[1]+b[0]*a[1]
def jac(rows,x,q): return np.array([num(r,x,q)[1] for r in rows])          # rows, unknowns, nodes
def newton(rows,x,q,it=30):
    x=[np.array(v,complex) for v in x]
    for _ in range(it):
        F=np.array([num(r,x,q)[0] for r in rows]); J=np.moveaxis(jac(rows,x,q),2,0); d=np.linalg.solve(J,F.T[...,None])[...,0].T; x=[v-w for v,w in zip(x,d)]
        if np.abs(d).max()<1e-15*max(1,max(np.abs(v).max() for v in x)): break
    return x,np.abs(np.array([num(r,x,q)[0] for r in rows])).max()
# ------------------------------------------------------------------ rough discs (EBFrontF.Rough)
XK=[e%21//5 for e in lowE]; XJ=[e%21%5 for e in lowE]; XI=[e//21-(e%21//5+e%21%5) for e in lowE]
class Piece:
    def __init__(s,c,k): s.c=[int(v) for v in c]; s.k=[int(v) for v in k]
    def lean(s): return '⟨%s, %s⟩'%(', '.join(sin(v) for v in s.c),', '.join('%d'%v for v in s.k))
    def rough(s,p):
        """p=(re,im,rad) at 2^64"""
        o=[]; dv=[]; A=[abs(v) for v in s.c]; U=[a+k for a,k in zip(A,s.k)]
        for vs in p[:2]:
            C=0; D=0
            for v,i,j,k in zip(vs,XI,XJ,XK):
                if v==0: continue
                sc=1<<(16*(4-i-j-k)); C+=v*s.c[0]**i*s.c[1]**j*s.c[2]**k*sc; D+=abs(v)*(U[0]**i*U[1]**j*U[2]**k*sc-A[0]**i*A[1]**j*A[2]**k*sc)
            o.append(dn(C,88)); dv.append(D)
        return con(o[0],o[1],(dv[0]>>88)+(dv[1]>>88)+2*(p[2]>>24)+6)
from endpgen import scl
def _tight(P,p):
    """a number of the record as a narrow tube on the piece (EBFrontF.Shift)"""
    if not hasattr(P,'mon'):
        U=[tube([P.c[0]<<48,P.k[0]<<48],[],0),tube([P.c[1]<<48,0,P.k[1]<<48],[],0),tube([P.c[2]<<48,0,0,P.k[2]<<48],[],0)]; pw=[]
        for u in U:
            l=[ONE,u]
            for _ in range(3): l.append(l[-1].mul(u))
            pw.append(l)
        ml=lambda i,j,a,b: b if i==0 else (a if j==0 else a.mul(b)); P.mon=[ml(i+j,k,ml(i,j,pw[0][i],pw[1][j]),pw[2][k]) for i,j,k in zip(XI,XJ,XK)]
    xs,ys=cut0(p[0]),cut0(p[1]); o=ZERO
    for e in range(34,-1,-1):
        x=xs[e] if e<len(xs) else 0; y=ys[e] if e<len(ys) else 0
        if x or y: o=scl(x,y,P.mon[e]).add(o)
    return o.wide(2*p[2]+2)
Piece.tight=_tight
def linA(p,h,c): return dn(p*Q16+c*h,16)
def linS(h,k): return (h*k)>>16
# ------------------------------------------------------------------ rows
ROWS_S=[sub_(mul_(sq_(x_(0)),x_(0)),q_(0))]
ROWS_R=[sub_(mul_(add_(OO,mul_(x_(0),q_(0))),sq_(add_(q_(1),mul_(x_(0),q_(2))))),mul_(add_(OO,mul_(x_(0),q_(3))),sq_(add_(q_(4),mul_(x_(0),q_(5))))))]
ROWS_C=[add_(mul_(sq_(x_(0)),x_(0)),q_(0))]
ROWS_B=[add_(add_(OO,mul_(q_(6),mul_(sq_(x_(3)),x_(3)))),mul_(q_(7),mul_(sq_(x_(4)),x_(4)))),
  sub_(mul_(mul_(sq_(x_(0)),q_(9)),sub_(sq_(x_(3)),q_(2))),sq_(x_(3))),sub_(mul_(mul_(sq_(x_(1)),q_(10)),sub_(sq_(x_(4)),q_(3))),sq_(x_(4))),
  sub_(mul_(mul_(sq_(x_(2)),q_(8)),sub_(mul_(q_(2),sq_(x_(4))),mul_(q_(3),sq_(x_(3))))),mul_(sq_(x_(3)),sq_(x_(4)))),
  add_(sub_(mul_(mul_(mul_(sq_(x_(0)),x_(0)),sub_(sq_(x_(3)),q_(4))),sq_(x_(4))),mul_(mul_(mul_(sq_(x_(1)),x_(1)),sub_(sq_(x_(4)),q_(5))),sq_(x_(3)))),mul_(mul_(sq_(x_(2)),x_(2)),sub_(mul_(q_(4),sq_(x_(4))),mul_(q_(5),sq_(x_(3))))))]
# ------------------------------------------------------------------ block step (EBFrontF.Block)
def block(I,X,n,sg,qN=2):
    """I: narrow letters r2 r3 a2 a3 x2 x3 rho; X: five rough tubes; n: node values of the exact distances [d12,d13,d23,d25,d35] and of I. Returns LV dict, data"""
    A2=I['a2'].mul(I['a2']); A3=I['a3'].mul(I['a3']); x2,x3,r2,r3=I['x2'],I['x3'],I['r2'],I['r3']
    Q=[x2,x3,A2,A3,A2.mul(A2),A3.mul(A3),r2.mul(x2),r3.mul(x3),x2.sub(x3),ONE.sub(x2),ONE.sub(x3)]
    v=n; q=[v['x2'],v['x3'],v['a2']**2,v['a3']**2,v['a2']**4,v['a3']**4,v['r2']*v['x2'],v['r3']*v['x3'],v['x2']-v['x3'],1-v['x2'],1-v['x3']]; z=[v[k] for k in ('d12','d13','d23','d25','d35')]
    P=[free(y) for y in z]; J=np.moveaxis(jac(ROWS_B,z,q),2,0); Ni=np.linalg.inv(J); N=[[free(Ni[:,i,j],qN) for j in range(5)] for i in range(5)]
    five,R,rho=nar(P,X,Q,ROWS_B,N,'distances'); d12,d13,d23,d25,d35=five; D=dict(P=P,N=N,R=R,rho=rho)
    def iv(T,y,k):
        w=free(1/y); D[k]=w; i=inv(T,w)
        if not i.ok: raise Bad('inverse '+k)
        return i
    ie=iv(d25,v['d25'],'ne'); jf=iv(d35,v['d35'],'nf'); y2=A2.mul(ie.mul(ie)); y3=A3.mul(jf.mul(jf))
    nu=cub(d12).mul(A2.sub(ONE)).sub(cub(d13).mul(A3.sub(ONE))).add(cub(d23).mul(A3.sub(A2))); D53=cub(d25).sub(cub(d35)); u2=r2.mul(cub(d12)); u3=r3.mul(cub(d13)); Sm=u2.mul(ONE.sub(x2)).add(u3.mul(ONE.sub(x3)))
    nv=v['d12']**3*(v['a2']**2-1)-v['d13']**3*(v['a3']**2-1)+v['d23']**3*(v['a3']**2-v['a2']**2); Dv=v['d25']**3-v['d35']**3; Sv=v['r2']*v['d12']**3*(1-v['x2'])+v['r3']*v['d13']**3*(1-v['x3'])
    idn=iv(nu.add(Sm.mul(D53)),nv+Sv*Dv,'nd')
    L=dict(r2=r2,r3=r3,m1=D53.mul(idn),m5=nu.mul(idn),x2=x2,x3=x3,sY=u2.mul(x2.sub(y2)).add(u3.mul(x3.sub(y3))),y2=y2,y3=y3,d12=d12,d13=d13,d23=d23,d25=d25,d35=d35,X23=x2.sub(x3),Y23=y2.sub(y3),a2=I['a2'],a3=I['a3'],rho=I['rho'])
    return L,D
def leanBD(D): return '{ P := [%s], N := [%s], R := %s, ne := %s, nf := %s, nd := %s }'%(', '.join(pkn(t) for t in D['P']),', '.join('['+', '.join(pkn(t) for t in r)+']' for r in D['N']),D['R'],pkn(D['ne']),pkn(D['nf']),pkn(D['nd']))
# ------------------------------------------------------------------ core chart (EBFrontF.Core)
class Rec:
    def __init__(s,r,e2=False,e3=False):
        s.r=r; s.H=r['chart']=='H'; s.p=[int(v) for v in r['pc']]; s.h=[int(v) for v in r['h']]; s.e2,s.e3=e2,e3
        pad=lambda v: [int(x) for x in v]+[0]*(35-len(v)); s.X=[(pad(X['re']),pad(X['im']),int(X['rad'])) for X in r['X']]
    def lean(s,neg,P):
        pl=lambda X: '⟨[%s], [%s], %d⟩'%(', '.join(sin(v) for v in cut0(X[0])),', '.join(sin(v) for v in cut0(X[1])),X[2])
        b=lambda v: 'true' if v else 'false'
        return '  H := %s\n  neg := %s\n  e2 := %s\n  e3 := %s\n'%(b(s.H),b(neg),b(s.e2),b(s.e3))+''.join('  p%d := %s\n'%(i,sin(s.p[i])) for i in range(3))+''.join('  h%d := %d\n'%(i,s.h[i]) for i in range(3))+''.join('  X%d := %s\n'%(i,pl(X)) for i,X in enumerate(s.X))+'  P := %s\n'%P.lean()
def exact_at(rec,U,neg):
    """exact letters at points U (n,3) of the record's box, start from the record"""
    V=vander(U); f=lambda X: V@((np.array([float(v) for v in X[0]])+1j*np.array([float(v) for v in X[1]]))/2**64); X=[f(x) for x in rec.X]
    t=(rec.p[0]+rec.h[0]*U[:,0])/2**64; x=(rec.p[1]+rec.h[1]*U[:,1])/2**64; y=(rec.p[2]+rec.h[2]*U[:,2])/2**64; a=x+1j*y; b=x-1j*y; s2=1 if rec.e2 else -1; s3=1 if rec.e3 else -1
    o3=1+s3*1j*t; ob=1-s3*1j*t; q=[1/a**2,(1+1j*t)/o3,a*(1+s2*1j*t)/o3,1/b**2,(1-1j*t)/ob,b*(1-s2*1j*t)/ob]; (r2,),res=newton(ROWS_R,[X[0]],q)
    if np.abs(r2.imag).max()>1e-10: raise Bad('m2 / m1 not real')
    r2=r2.real+0j; q3=(1+r2*q[0])*(q[1]+r2*q[2])**2; r3=-np.sign(q3.real)*np.cbrt(np.abs(q3.real))+0j; a3=-(q[1]+r2*q[2])/r3; x2=1/a**2; x3=1/a3**2
    d=[X[4],X[5],X[6]/X[2],1/X[2],X[3]/X[2]] if rec.H else [X[2]*X[4],X[3]*X[5],X[2]*X[3]*X[6],X[2],X[3]]
    if neg: d=[-d[0],-d[1],-d[2],d[3],d[4]]
    k=[x2,x3,a**2,a3**2,a**4,a3**4,r2*x2,r3*x3,x2-x3,1-x2,1-x3]; z,res=newton(ROWS_B,d,k)
    if res>1e-9: raise Bad('exact solution residual %.0e'%res)
    mv=max(np.abs(u-w).max()/np.abs(w).max() for u,w in zip(z,d))
    return dict(t=t,a2=a,b2=b,r2=r2,r3=r3,a3=a3,x2=x2,x3=x3,s=np.cbrt(t)+0j,q=q,q3=q3,o3=o3,ob=ob,d12=z[0],d13=z[1],d23=z[2],d25=z[3],d35=z[4]),mv
def core(rec,P,neg,qN=2):
    """letters of LeafV on the piece P for one lift, with data"""
    c=np.array(P.c)/Q16; k=np.array(P.k)/Q16; v,mv=exact_at(rec,c+k*NODE,neg); D={}
    tA=linA(rec.p[0],rec.h[0],P.c[0]); tS=linS(rec.h[0],P.k[0]); T=tube([tA,tS],[],2); xA,xS,yA,yS=linA(rec.p[1],rec.h[1],P.c[1]),linS(rec.h[1],P.k[1]),linA(rec.p[2],rec.h[2],P.c[2]),linS(rec.h[2],P.k[2])
    a2=tube([xA,0,xS],[yA,0,0,yS],4); b2=tube([xA,0,xS],[-yA,0,0,-yS],4); it=T4(-T.y,T.x,T.m,T.r,T.ok)
    if tA<tS+2: raise Bad('t not positive')
    lo=icbrt((tA-(tS+2))<<128); hi=icbrt((tA+tS+2)<<128)+1; assert lo**3<=(tA-(tS+2))<<128 and (tA+tS+2)<<128<=hi**3; D['lo'],D['hi']=lo,hi
    def iv(T_,y,key):
        w=free(1/y); D[key]=w; i=inv(T_,w)
        if not i.ok: raise Bad('inverse '+key)
        return i
    g=free(v['s']); gi=free(1/(3*v['s']**2)); D['g'],D['gi']=g,gi; (s,),R,_=nar([g],[con(lo,0,hi-lo)],[T],ROWS_S,[[gi]],'s'); D['sR']=R[0]
    io=iv(op(rec.e3,it),v['o3'],'o3'); iob=iv(om(rec.e3,it),v['ob'],'ob'); ia=iv(a2,v['a2'],'ia'); ib=iv(b2,v['b2'],'ib'); x2=ia.mul(ia); x2b=ib.mul(ib)
    PP=ONE.add(it).mul(io); PPb=ONE.sub(it).mul(iob); QQ=a2.mul(op(rec.e2,it).mul(io)); QQb=b2.mul(om(rec.e2,it).mul(iob))
    p2=free(v['r2']); J=jac(ROWS_R,[v['r2']],v['q'])[0,0]; n2=free(1/J); D['p2'],D['n2']=p2,n2; (r2,),R,rr=nar([p2],[P.tight(rec.X[0])],[x2,PP,QQ,x2b,PPb,QQb],ROWS_R,[[n2]],'r2'); D['R2']=R[0]
    c2=ONE.add(r2.mul(x2)); v2=PP.add(r2.mul(QQ)); q3=c2.mul(v2.mul(v2)); p3=free(v['r3']); n3=free(1/(3*v['r3']**2)); D['p3'],D['n3']=p3,n3; (r3,),R,_=nar([p3],[P.tight(rec.X[1])],[q3],ROWS_C,[[n3]],'r3'); D['R3']=R[0]
    i3=iv(r3,v['r3'],'i3'); a3=v2.mul(i3).neg(); x3=c2.mul(i3).neg(); X=[P.tight(x) for x in rec.X[2:]]; sg=lambda z: z.neg() if neg else z
    w=free(v['d25'] if rec.H else np.ones(len(NODE))); D['iw']=w
    if rec.H: e5=inv(X[0],w); f5=X[1].mul(e5); p5,q5,w5=X[2],X[3],X[4].mul(e5)
    else: e5,f5=X[0],X[1]; p5=e5.mul(X[2]); q5=f5.mul(X[3]); w5=e5.mul(f5).mul(X[4])
    if not e5.ok: raise Bad('rough d25')
    I=dict(r2=r2,r3=r3,a2=a2,a3=a3,x2=x2,x3=x3,rho=T4(-s.y,s.x,s.m,s.r,s.ok)); L,B=block(I,[sg(p5),sg(q5),sg(w5),e5,f5],v,neg,qN); D['B']=B; D['mv']=mv; D['r2 contr']=rr
    bad=[n for n,t in L.items() if not t.nmOK]
    if bad: raise Bad('letters '+' '.join(bad))
    return L,D,v
def leanCD(D): return ''.join('  %s := %s\n'%(k,pkn(D[k])) for k in ('g','gi'))+'  lo := %d\n  hi := %d\n  sR := %d\n'%(D['lo'],D['hi'],D['sR'])+''.join('  %s := %s\n'%(k,pkn(D[k])) for k in ('o3','ob','ia','ib','p2','n2'))+'  R2 := %d\n'%D['R2']+''.join('  %s := %s\n'%(k,pkn(D[k])) for k in ('p3','n3'))+'  R3 := %d\n  i3 := %s\n  iw := %s\n  B := %s\n'%(D['R3'],pkn(D['i3']),pkn(D['iw']),leanBD(D['B']))
# ------------------------------------------------------------------ the two ways to close a piece
def mass(L):
    """m5 = rho m1 impossible for rho > 0: (0, ax, ay) for masK or None"""
    a=np.array(L['m5'].poly()); b=-np.array(L['m1'].poly()); best=None
    for th in np.linspace(0,2*np.pi,721):
        w=np.exp(1j*th); f=lambda p,r: (w*p[0]).real-np.abs((w*p[1:]).real).sum()-r*1.5
        m=min(f(a,L['m5'].r/S50)/np.abs(a[0]) if a[0]!=0 else -1,f(b,L['m1'].r/S50)/max(np.abs(b[0]),1e-9))
        if best is None or m>best[0]: best=(m,w)
    m,w=best; sc=max(1.,min(1e6,.5/max(abs(a[0]),1e-6))); d=[int(round((w*sc).real*S50)),int(round((w*sc).imag*S50)),0,0]
    F=[data(0,d,[L['m5']],[]),data(0,d,[L['m1'].neg()],[])]; return (d,m) if all(pos(f,0) for f in F) else (None,m)
def leanPQ(k,e,d): return '⟨%s, %d, %s⟩'%('true' if k else 'false',e,', '.join(sin(v) for v in d))
def leanHL(D):
    b3=lambda b: '[%s]'%', '.join(pkn(x) for x in b)
    return '  ir2 := %s\n  b := %s\n'%(pkn(D['ir2']),b3(D['b']))+''.join('  n%d := %s\n'%(i+1,b3(D['n'][i])) for i in range(3))+'  R1 := %d\n  R2 := %d\n  R3 := %d\n  iQ := %s\n  iw := %s\n'%(*D['R'],pkn(D['iQ']),pkn(D['iw']))
def leanEV(E): return '  z := %d\n'%E['z']+''.join('  %s := %s\n'%(k,pkn(E[k])) for k in ('il','ir','g','k'))+'  sp := %s\n  sm := %s\n'%(lean(E['s'][0][0]),lean(E['s'][1][0]))
