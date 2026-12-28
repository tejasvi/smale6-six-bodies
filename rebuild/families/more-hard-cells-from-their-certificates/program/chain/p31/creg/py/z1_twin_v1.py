from fractions import Fraction as Fr
import itertools, math
NREG=['Y1','Yc5','A2','A3','lam','n2','n3','h2','h3','s1','s2','s3','m5l','Msl','LSl','LXl','etl','eml','k2n','k3n','knn','THn','Lh']
def upq(x,y):
    a=max(abs(x),abs(y)); b=min(abs(x),abs(y)); return a+(b*b/(2*a) if a else 0)
def loq(x,y):
    a=max(abs(x),abs(y)); b=min(abs(x),abs(y)); k=Fr(2071,5000) if isinstance(a,Fr) else .4142; return a+(k*(b*b/a) if a else 0)
def up(b): return upq(b[0],b[1])+b[2]
def lo(b): return loq(b[0],b[1])-b[2]
def add(a,b): return (a[0]+b[0],a[1]+b[1],a[2]+b[2])
def sub(a,b): return (a[0]-b[0],a[1]-b[1],a[2]+b[2])
def neg(a): return (-a[0],-a[1],a[2])
def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0],upq(a[0],a[1])*b[2]+upq(b[0],b[1])*a[2]+a[2]*b[2])
def sm(t,a): return (t*a[0],t*a[1],abs(t)*a[2])
def ofI(l,h): return ((l+h)/2,0*l,(h-l)/2)
def inv(a):
    n=a[0]*a[0]+a[1]*a[1]; return (a[0]/n,-a[1]/n,a[2]/(lo(a)*loq(a[0],a[1])))
def ofCB(b): return ((b[0]+b[1])/2,(b[2]+b[3])/2,upq((b[1]-b[0])/2,(b[3]-b[2])/2))
def one(x): return (x*0+1,x*0,x*0)
def sbof(s1,s2,L):
    a,q=L[0],L[1]; o=s1*0+1
    return dict(r=ofI(s1**2,s2**2),o=ofI(1+s1**2,1+s2**2),z=ofI((1+s1**2)**2,(1+s2**2)**2),om=ofI(1-s2**4,1-s1**4),al=sm(a*o,ofI(s2+o/s2,s1+o/s1)),r3=(o*0,-q*((s1**3+s2**3)/2),(s2**3-s1**3)/2),r5=(o*0,-q*((s1**5+s2**5)/2),(s2**5-s1**5)/2))
def b1p(t,x): return add(one(x[0]),sm(t,x))
def b3s(L,x,y,v): return add(add(b1p(1,x),sm(L[4],mul(b1p(L[2],x),y))),sm(L[5],mul(b1p(L[3],x),v)))
def law(R,S,L): return b3s(L,neg(S['r3']),R[5],R[6])
def nums(R,S,L,s1,s2):
    a,q,e2,e3,ub,uc=L; n3=neg(S['r3']); w1=b1p(1,n3); w2=sm(ub,mul(b1p(e2,n3),R[2])); w3=sm(uc,mul(b1p(e3,n3),R[3])); w21=sub(w2,w1); w23=sub(w2,w3); Q=mul(w21,w21)
    U=add(add(one(s1),sm(ub,R[5])),sm(uc,R[6])); SL=mul(b3s(L,S['r5'],R[7],R[8]),R[4]); AD=mul(b3s(L,n3,R[7],R[8]),R[4])
    pA=add(add(mul(b1p(1,S['r5']),R[9]),sm(ub,mul(b1p(e2,S['r5']),R[10]))),sm(uc,mul(b1p(e3,S['r5']),R[11])))
    za=mul(S['z'],S['al']); ho=sub(za,S['r']); gam=sub(mul(za,R[0]),mul(S['r'],R[1]))
    Zz=add(sub(add(add(neg(mul(S['r'],AD)),mul(w3,mul(ho,R[12]))),mul(w23,sub(mul(ho,R[14]),mul(S['r'],R[15])))),sm(2,mul(w21,sub(mul(ho,R[16]),mul(S['r'],R[17]))))),sm(2,mul(w1,sub(mul(ho,R[12]),mul(S['r'],R[13])))))
    top=add(mul(add(sm(3,add(sm(ub,mul(b1p(e2,n3),R[18])),sm(uc,mul(b1p(e3,n3),R[19])))),mul(w23,R[21])),Q),sm(6,mul(w23,mul(mul(w2,w21),R[20]))))
    Dn=mul(mul(mul(S['z'],S['z']),S['z']),R[22])
    if not (lo(gam)>0 and lo(Q)>0 and lo(Dn)>0): return None,('gam' if lo(gam)<=0 else 'q' if lo(Q)<=0 else 'Lh')
    y=mul(mul(S['om'],gam),inv(Q)); y2=mul(y,y); iD=inv(Dn); o=s1*0+1; hi3=(s1+o/s1)**3; lo3=(s2+o/s2)**3
    return dict(C0=sm(3,mul(R[1],U)),C1=add(pA,sm(2,mul(S['o'],mul(R[0],U)))),C3=sub(mul(mul(Zz,Q),inv(gam)),top),C2=sm(3,mul(mul(S['r'],SL),mul(y2,iD))),K1=mul(mul(y2,y),iD),SL=SL,Lh=R[22],a3l=lo3 if a==1 else -hi3,a3h=hi3 if a==1 else -lo3,ol=1+s1**2,oh=1+s2**2,rh=s2**2),None
def dlo(b,p,q): return p*b[0]-q*b[1]-upq(p,q)*b[2]
def lpq(c,m,M): return c*m if c>=0 else c*M
def seg(Z,a,b,kd,p,q):
    ql=Z['a3l']+Z['ol']*a; qh=Z['a3h']+Z['oh']*b
    if kd==0:
        xl=a**3*ql if ql>=0 else b**3*ql; xh=b**3*qh if qh>=0 else a**3*qh; K=Z['K1']; return K[0]+K[2]<xl or xh<K[0]-K[2] or K[2]<abs(K[1])
    m=dlo(Z['C0'],p,q)+lpq(dlo(Z['C1'],p,q),a,b)+lpq(dlo(Z['C3'],p,q),a**3,b**3); o=b*0+1
    if kd==2: return a>0 and m+lpq(dlo(Z['C2'],p,q),o/b,o/a)>0
    L=lo(Z['Lh']); return m>0 and L>0 and (upq(p,q)*(3*Z['rh']*up(Z['SL'])))**3*(b**3*max(ql*ql,qh*qh))<m**3*(Z['ol']**6*L)
def tail(Z,T): g=Z['a3l']+Z['ol']*T; return g>0 and Z['K1'][0]+Z['K1'][2]<T**3*g
def fl(b): return tuple(float(x) for x in b)
def rdn(x,k):
    if x==0: return Fr(0)
    e=math.frexp(float(x))[1]; s=Fr(2)**(k-e); return Fr(round(Fr(x)*s))/s
def cover(Z,kind=Fr,NMAX=400):
    Zf={k:(fl(v) if isinstance(v,tuple) else float(v)) for k,v in Z.items()}; a=Fr(0); out=[]; cc={k:complex(Zf[k][0],Zf[k][1]) for k in ('C0','C1','C3','C2')}; h=None; Zt=Z if kind is Fr else Zf
    T=1.0
    while not tail(Zf,T): T*=1.3
    lo_=0.0 if tail(Zf,1e-9) else T/1.3
    for _ in range(12):
        m=(lo_+T)/2
        if tail(Zf,m): T=m
        else: lo_=m
    T=rdn(Fr(T)*Fr(1001,1000),12)
    if not tail(Z if kind is Fr else Zf,T if kind is Fr else float(T)): T=T*Fr(33,32)
    def dirs(b1,b2):
        ds=[]
        for w in (b1,(b1+b2)/2,b2):
            f3=cc['C0']+cc['C1']*w+cc['C3']*w**3
            for kd,z in ((2,f3+cc['C2']/w if w>0 else None),(3,f3)):
                if z: z=z.conjugate()/abs(z); ds.append((kd,Fr(round(z.real*64),64),Fr(round(z.imag*64),64)))
        return ds
    def try_(a,b):
        A,B=(a,b) if kind is Fr else (float(a),float(b))
        if seg(Zf,float(a),float(b),0,0,0) and seg(Zt,A,B,0,A*0,A*0): return (b,0,Fr(0),Fr(0))
        for kd,p,q in dirs(float(a),float(b)):
            if seg(Zf,float(a),float(b),kd,float(p),float(q)) and seg(Zt,A,B,kd,p if kind is Fr else float(p),q if kind is Fr else float(q)): return (b,kd,p,q)
        return None
    while a<T:
        if len(out)>=NMAX: return None,float(a)
        hh=[T-a]+[Fr(rdn((T-a)*Fr(1,2**k),6)) for k in range(1,14)]; got=None
        for x in hh:
            b=rdn(a+x,14) if a+x<T else T
            if b<=a: break
            got=try_(a,b)
            if got: break
        if not got: return None,float(a)
        for f in (Fr(7,4),Fr(3,2),Fr(5,4)):
            b2=rdn(a+(got[0]-a)*f,14)
            if b2<=got[0] or b2>T: continue
            g2=try_(a,b2)
            if g2: got=g2; break
        out.append(got); a=got[0]
    return out,None
def labels(): return list(itertools.product((1,-1),repeat=6))
def z1_data(R,s1,s2,kind=Fr,full=False):
    cv=(lambda x: Fr(x)) if kind is Fr else float; B=[ofCB(tuple(cv(x) for x in r)) for r in R]; s1,s2=cv(s1),cv(s2); data=[]; info=[]; ok=True
    for i,L in enumerate(labels()):
        S=sbof(s1,s2,L); l=law(B,S,L)
        if lo(l)>0: data.append([]); continue
        Z,why=nums(B,S,L,s1,s2)
        if Z is None: ok=False; info.append((i,L,why)); data.append(None); (full or 0)
        else:
            c,w=cover(Z,kind)
            if c is None: ok=False; info.append((i,L,'open at w = %.4g'%w))
            data.append(c)
        if not ok and not full: break
    return ok,data,info
def num(x):
    x=Fr(x); return str(x.numerator) if x.denominator==1 else '%d/%d'%(x.numerator,x.denominator)
def text(data): return '['+', '.join('['+', '.join('(%s, %d, %s, %s)'%(num(b),k,num(p),num(q)) for b,k,p,q in c)+']' for c in data)+']'
