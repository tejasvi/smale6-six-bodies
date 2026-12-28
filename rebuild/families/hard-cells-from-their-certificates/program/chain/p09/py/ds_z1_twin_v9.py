from fractions import Fraction as Fr
import math
from z1_twin_v3 import upq,loq,up,lo,neg,ofCB,dlo,lpq,fl,rdn,num
def pre(Z):
    a,b=Z['m1']**3,Z['m2']**3; x,y=Z['k1'],Z['k2']; c=(a*x,a*y,b*x,b*y); Z['kl'],Z['kh']=min(c),max(c); Z['o2']=max(Z['m1']**2,Z['m2']**2); Z['k0']=x if x>0 else -y if y<0 else 0*x; return Z
def real0(Z): return Z['i1']>0 or Z['i2']<0
def last(Z,b,a,ql,qh,kd,p,q,m):
    g=dlo(Z['B'],p,q); Q=b**3*max(ql*ql,qh*qh)
    if not m>0: return False
    if kd==0: return g>=0 or (a>0 and m+g*(Z['o2']/a)>0)
    if kd==1: return upq(p,q)**3*up(Z['E'])*Q<m**3
    return Z['k0']>0 and (g>=0 or (-g)**3*Q<m**3*Z['k0']**2)
def seg(Z,a,b,kd,p,q):
    ql=Z['a3l']+Z['ol']*a; qh=Z['a3h']+Z['oh']*b
    if kd==0:
        xl=a**3*ql if ql>=0 else b**3*ql; xh=b**3*qh if qh>=0 else a**3*qh; return Z['kh']<xl or xh<Z['kl']
    if kd==9:
        if not a>0: return False
        dhi=lambda x: p*x[0]-q*x[1]+upq(p,q)*x[2]; on=min(Z['m1']**2,Z['m2']**2) if Z['m1']*Z['m2']>0 else 0*a
        g,h=dlo(Z['B'],p,q),dhi(Z['B'])
        sl=dlo(Z['C0'],p,q)+lpq(dlo(Z['C1'],p,q),a,b)+(g*on/b if g>=0 else g*Z['o2']/a); c1=dhi(Z['C1']); sh=dhi(Z['C0'])+(c1*b if c1>=0 else c1*a)+(h*Z['o2']/a if h>=0 else h*on/b)
        return lpq(dlo(Z['A'],p,q),a**3,b**3)+min(Z['k1']*sl,Z['k1']*sh,Z['k2']*sl,Z['k2']*sh)>0
    if kd==8: return a>0 and lo(Z['A'])>0 and lo(Z['A'])*a**3>max(abs(Z['k1']),abs(Z['k2']))*(up(Z['C0'])+up(Z['C1'])*b+Z['o2']*up(Z['B'])/a)
    m=dlo(Z['C0'],p,q)+lpq(dlo(Z['C1'],p,q),a,b)
    if 2<=kd<=4: return bool(Z['c3']) and last(Z,b,a,ql,qh,kd-2,p,q,m+lpq(dlo(Z['C3'],p,q),a**3,b**3))
    if kd<5: return False
    o1,o2=Z['m1']**3,Z['m2']**3
    if ql>0: L=o1/qh if o1>=0 else o1/ql; U=o2/ql if o2>=0 else o2/qh
    elif qh<0: L=o2/qh if o2>=0 else o2/ql; U=o1/ql if o1>=0 else o1/qh
    else: return False
    c=dlo(Z['A'],p,q); d9=p*Z['A'][0]-q*Z['A'][1]+upq(p,q)*Z['A'][2]; o4=0*b+1; X=(o1*(o4/qh),o1*(o4/ql),o2*(o4/qh),o2*(o4/ql)); L,U=min(X),max(X); return last(Z,b,a,ql,qh,kd-5,p,q,m+min(c*L,c*U,d9*L,d9*U))
def tail(Z,T): g=Z['a3l']+Z['ol']*T; return g>0 and Z['kh']<T**3*g
def cover(Z,NMAX=60):
    pre(Z)
    if real0(Z): return [],True
    Zf=pre({k:(fl(v) if isinstance(v,tuple) else float(v)) for k,v in Z.items() if k not in ('kl','kh','o2','k0')}); a=Fr(0); out=[]; cc={k:complex(Zf[k][0],Zf[k][1]) for k in ('C0','C1','C3','B','A')}
    T=1.0
    while not tail(Zf,T):
        T*=1.3
        if T>1e12: return None,1e12
    lo_=0.0 if tail(Zf,1e-9) else T/1.3
    for _ in range(12):
        m=(lo_+T)/2
        if tail(Zf,m): T=m
        else: lo_=m
    T=rdn(Fr(T)*Fr(1001,1000),12)
    if not tail(Z,T): T=T*Fr(33,32)
    if not tail(Z,T): return None,float(T)
    B2=cc['B']; o2=Zf['o2']; o3=(Zf['m1']**3+Zf['m2']**3)/2; am=(Zf['a3l']+Zf['a3h'])/2; om=(Zf['ol']+Zf['oh'])/2
    KC=(2,4,3) if Z['c3'] else (); KA=(5,7,6)
    def dirs(b1,b2):
        ds=[]
        for w in (b1,(b1+b2)/2,b2):
            q=am+om*w; F=[]
            if Z['c3']: F.append((KC,cc['C0']+cc['C1']*w+cc['C3']*w**3))
            if q: F.append((KA,cc['C0']+cc['C1']*w+cc['A']*o3/q))
            if w>0:
                f9=cc['A']*w**3+.5*(Zf['k1']+Zf['k2'])*(cc['C0']+cc['C1']*w+B2*o2/w)
                if f9: f9=f9.conjugate()/abs(f9); ds.append(((9,),Fr(round(f9.real*64),64),Fr(round(f9.imag*64),64)))
                S9=cc['C0']+cc['C1']*w+B2*o2/w
                if S9:
                    for r9 in (1j,-1j):
                        for tl in (0,.06,-.06):
                            d=(r9+tl)*S9.conjugate()/abs(S9)
                            if (d*cc['A']).real>0: d/=abs(d); ds.append(((9,),Fr(round(d.real*256),256),Fr(round(d.imag*256),256)))
            for ks,f3 in F:
                for z in (f3,(f3+B2*o2/(2*w)) if w>0 else None,(f3+B2*o2/w) if w>0 else None):
                    if z: z=z.conjugate()/abs(z); ds.append((ks,Fr(round(z.real*64),64),Fr(round(z.imag*64),64)))
                if B2 and f3:
                    be=B2/abs(B2); r=Zf['B'][2]/abs(B2)
                    for s in (1j,-1j):
                        d=(s*be.conjugate())+(r+.03)*be.conjugate()
                        if (d*f3).real>0: d/=abs(d); ds.append((ks,Fr(round(d.real*64),64),Fr(round(d.imag*64),64)))
        return ds
    def try_(a,b):
        fa,fb=float(a),float(b)
        if seg(Zf,fa,fb,0,0,0) and seg(Z,a,b,0,0,0): return (b,0,Fr(0),Fr(0))
        if fa>0 and seg(Zf,fa,fb,8,0,0) and seg(Z,a,b,8,0,0): return (b,8,Fr(0),Fr(0))
        for ks,p,q in dirs(fa,fb):
            for kd in ks:
                if seg(Zf,fa,fb,kd,float(p),float(q)) and seg(Z,a,b,kd,p,q): return (b,kd,p,q)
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
