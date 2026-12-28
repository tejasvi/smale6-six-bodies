"""pieces for the end relation, both relations combined as polynomials: same integer formulas as the Lean file"""
import math, numpy as np
import f4
from f4 import T4, red, S50, P124, ZERO
try:
    from scipy.optimize import linprog
except ImportError: linprog=None
def scl(e,f,a):
    E=abs(e)+abs(f); return T4(red(e*a.x-f*a.y),red(e*a.y+f*a.x),((E*a.m)>>64)+1,((E*a.r)>>64)+51,a.ok and E*a.m<=P124)
def sclL(e,f,l): return [] if e==0 and f==0 else [scl(e,f,a) for a in l]
def zadd(l,m):
    n=min(len(l),len(m)); return [l[i].add(m[i]) for i in range(n)]+l[n:]+m[n:]
def addx(p,g,l):
    o=[]
    for s in l: o.append(g.add(scl(p,0,s))); g=s
    return o+[g]
def shf(p,l):
    o=[]
    for g in reversed(l): o=addx(p,g,o)
    return o
def lNP(a):
    dx=a.dg()[0]; return sum(c if c>=0 else -c-1 for c in dx)+35+a.r, 2*max(dx[0],0)
def data(P,d,A,B):
    F=shf(P,zadd(sclL(d[0],d[1],A),sclL(d[2],d[3],B))); return (all(f.nmOK for f in F),[lNP(f) for f in F])
def pos(F,D):
    ok,v=F
    if not ok or not v: return False
    n=0
    for N,P in reversed(v[1:]): n=max(0,N+((n*D)>>64)+1-P)
    return v[0][0]+((n*D)>>64)+1<v[0][1]
def lp(EA,EB,ra,rb):
    """constant directions with the largest margin of Re(al EA + be EB) (coefficient vectors, first entry the constant)"""
    sa=np.abs(EA).sum()+ra or 1.; sb=np.abs(EB).sum()+rb or 1.; a=EA/sa; b=EB/sb; ra=ra/sa; rb=rb/sb
    R=np.stack([a.real,-a.imag,b.real,-b.imag],1); keep=np.abs(R[1:]).sum(1)>1e-9; C=R[1:][keep]; n=len(C)
    if linprog is not None:
        c=np.zeros(5+n); c[-1]=-1; I=np.eye(n); Z=np.zeros((n,1)); w=1.42
        # radius: ra (|x0|+|x1|) + rb (|x2|+|x3|) through four more variables
        A1=np.hstack([C,-I,Z]); A2=np.hstack([-C,-I,Z]); m=np.hstack([-R[0],np.ones(n),[1.]])[None]
        pad=lambda M: np.hstack([M[:,:4],np.zeros((len(M),4)),M[:,4:]]); A1,A2,m=pad(A1),pad(A2),pad(m); m[0,4:8]=[ra,ra,rb,rb]; T=[]
        for i in range(4):
            for s in (1,-1): r=np.zeros(9+n); r[i]=s; r[4+i]=-1; T.append(r)
        c=np.zeros(9+n); c[-1]=-1
        res=linprog(c,A_ub=np.vstack([A1,A2,np.array(T),m]),b_ub=np.zeros(2*n+9),bounds=[(-1,1)]*4+[(0,None)]*(4+n)+[(None,None)],method='highs')
        if res.x is None: return -1,None
        x=res.x[:4]; t=res.x[-1]
    else:   # subgradient steps, numpy only
        best=(-9,None)
        for k in range(8):
            x=np.array([math.cos(k*math.pi/4),math.sin(k*math.pi/4)]*2)*(1 if k<4 else .5) if k else np.array([a[0].real,-a[0].imag,b[0].real,-b[0].imag])
            for it in range(300):
                g=R[0]-np.sign(C@x)@C-np.array([ra,ra,rb,rb])*np.sign(x); v=x@R[0]-np.abs(C@x).sum()-np.abs(x)@np.array([ra,ra,rb,rb]); v/=max(1e-9,np.abs(x).max())
                if v>best[0]: best=(v,x/np.abs(x).max())
                x=x+g*.5/(1+it)**.7/max(1e-9,np.linalg.norm(g)); x=x/max(1,np.abs(x).max())
        t,x=best
    al=complex(x[0],x[1])/sa if np.abs(EA).sum()>0 else 0j; be=complex(x[2],x[3])/sb if np.abs(EB).sum()>0 else 0j; return t,(al,be)
def polys(l): return [(np.array(t.poly()),t.r/S50) for t in l]
def at(pl,x): return sum(p*x**j for j,(p,r) in enumerate(pl)), sum(r*x**j for j,(p,r) in enumerate(pl))
class Chart:
    def __init__(s,A,B): s.A,s.B=A,B; s.pa,s.pb=polys(A),polys(B); s.P=0; s.l=[]; s.stuck=False; s.m=9.; ca=np.array([abs(p[0]) for p,_ in s.pa]); cb=np.array([abs(p[0]) for p,_ in s.pb]); s.x0=min([ (c[0]/c[j])**(1/j) for c in (ca,cb) for j in range(1,len(c)) if c[0]>0 and c[j]>0] or [1.])
    def step(s):
        best=None
        for q in ((0,.3,1,2) if s.P==0 else (1.,1.15,1.4,1.8,2.5)):
            x=q*s.x0 if s.P==0 else q*s.P/S50; EA,ra=at(s.pa,x); EB,rb=at(s.pb,x); t,d=lp(EA,EB,ra,rb)
            if q in (0,1.): s.m=min(s.m,t)
            if d is None or t<=0: continue
            d=[int(round(v*S50)) for v in (d[0].real,d[0].imag,d[1].real,d[1].imag)]; F=data(s.P,d,s.A,s.B)
            # the margin falls with D: largest D by doubling and bisection
            D=max(1,s.P>>12)
            if not pos(F,D): continue
            while pos(F,2*D) and D<1<<90: D*=2
            lo,hi=D,2*D
            while hi-lo>max(1,lo>>7):
                m=(lo+hi)//2
                if pos(F,m): lo=m
                else: hi=m
            if best is None or lo>best[0]: best=(lo,d)
        if best is None: s.stuck=True; return False
        s.P+=best[0]; s.l.append((s.P,best[1])); return True
def cutp(A,B,maxn=60):
    """A: 5 polynomials, B: 4 polynomials; returns (X,Y,l,m), least margin or None"""
    c1=Chart(A,B); c2=Chart(A[::-1],[ZERO]+B[::-1])
    for i in range(maxn):
        if c1.P*c2.P>1<<80: break
        a=[c for c in (c1,c2) if not c.stuck]
        if not a: return None,min(c1.m,c2.m)
        a.sort(key=lambda c: len(c.l)); a[0].step()
    if c1.P*c2.P<=1<<80: return None,min(c1.m,c2.m)
    # fewest pieces
    best=None; e=[0]+[x for x,_ in c1.l]; f=[0]+[x for x,_ in c2.l]
    for i in range(len(e)):
        for j in range(len(f)):
            if e[i]*f[j]>1<<80 and (best is None or i+j<best[0]): best=(i+j,i,j)
    _,i,j=best; return (e[i],f[j],c1.l[:i],c2.l[:j]),min(c1.m,c2.m)
def si(v): return '⟨%s, %d⟩'%('true' if v<0 else 'false',abs(v))
def lean(d):
    X,Y,l,m=d; pp=lambda l: '[%s]'%', '.join('⟨%d, %s⟩'%(e,', '.join(si(v) for v in q)) for e,q in l); return '{ X := %d, Y := %d, l := %s, m := %s }'%(X,Y,pp(l),pp(m))
