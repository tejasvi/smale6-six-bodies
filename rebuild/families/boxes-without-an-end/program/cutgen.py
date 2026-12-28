"""cutting of x > 0 for the list of the end relation: the same integer formulas as the Lean file"""
import math, cmath
SC=1<<60
def nrm(x,y):
    a,b=abs(x),abs(y)
    if a<=b: return b+((242*a)>>10)+1 if 2*a<=b else ((842*b+607*a)>>10)+1
    return a+((242*b)>>10)+1 if 2*b<=a else ((842*a+607*b)>>10)+1
def rd(x): return x>>60
class Dsc:
    __slots__=('x','y','r')
    def __init__(s,x,y,r): s.x,s.y,s.r=x,y,r
    def __repr__(s): return '⟨%d, %d, %d⟩'%(s.x,s.y,s.r)
    def mul(a,b): return Dsc(rd(a.x*b.x-a.y*b.y),rd(a.x*b.y+a.y*b.x),rd(nrm(a.x,a.y)*b.r+nrm(b.x,b.y)*a.r+a.r*b.r)+3)
    def add(a,b): return Dsc(a.x+b.x,a.y+b.y,a.r+b.r)
    def neg(a): return Dsc(-a.x,-a.y,a.r)
    def sub(a,b): return Dsc(a.x-b.x,a.y-b.y,a.r+b.r)
    def c(s): return complex(s.x/SC,s.y/SC)
def disc(z,r): return Dsc(round(z.real*SC),round(z.imag*SC),math.ceil(r*SC)+1)
Z0=Dsc(0,0,0)
def rows7(b,V3,V4,T0,T1,T2,T3): return [[b.mul(b).mul(b),Z0,Z0,V3,V4],[T0,T1,T2,T3]]
def rows9(b,m5,L,r1,N,P,R,S,T):
    m2=m5.mul(m5); m3=m2.mul(m5); m4=m2.mul(m2)
    return rows7(b,m4.mul(L),m4.mul(r1),b.mul(T),b.mul(S).mul(m5),m3.mul(L.mul(R)).neg(),b.mul(N).add(P).sub(r1.mul(R)).mul(m3))
def lowRe(ex,ey,d): return ex*d.x-ey*d.y-nrm(ex,ey)*d.r
def pcs(q,pa,pb,ex,ey,ds):
    A=B=1; s=0
    for d in ds:
        r=lowRe(ex,ey,d); s=s*q+r*(A if r>=0 else B); A*=pa; B*=pb
    return s
def direction(ds,x,bits=12):
    """best direction at x: conjugate of the value"""
    v=0
    for d in reversed(ds): v=v*x+d.c()
    if v==0: return (1,0)
    v=v.conjugate()/abs(v)*(1<<bits); return (round(v.real),round(v.imag))
def slack(ds,x):
    """value minus radii at x over the largest term, floats"""
    v=0; r=0; m=0
    for j,d in enumerate(ds): t=x**j; v+=d.c()*t; r+=d.r/SC*t; m=max(m,abs(d.c())*t)
    return (abs(v)-r)/m if m else -1
def cut(rows,q=1<<40,maxn=60):
    """greedy: returns (k,ex,ey), [(k,ex,ey,p)] or None"""
    out=[]; pa=0
    # scale of x: crossing sizes
    cr=[]
    for ds in rows:
        t=[(math.log(abs(d.c())),i) for i,d in enumerate(ds) if d.c()!=0]; cr+=[(u[0]-w[0])/(w[1]-u[1]) for i,u in enumerate(t) for w in t[i+1:]]
    lo,hi=math.exp(min(cr)-3),math.exp(max(cr)+3); q=max(1,int(2**math.ceil(24-math.log2(lo))))
    for _ in range(maxn):
        if pa>0:
            for k,ds in enumerate(rows):
                for x in (pa/q,pa/q*1.5,pa/q*3,hi*10):
                    ex,ey=direction(ds,x)
                    if pcs(pa,0,q,ex,ey,ds[::-1])>0: return q,(k,ex,ey),out
        best=None
        for k,ds in enumerate(rows):
            for mul in ((lo,lo*2,lo*4) if pa==0 else (1.,1.02,1.05,1.1,1.2,1.35,1.6,2.,3.,5.)):
                x=mul if pa==0 else pa/q*mul; ex,ey=direction(ds,x); a=max(pa,1); 
                if pcs(q,pa,pa+max(1,pa>>12),ex,ey,ds)<=0: continue
                l,h=pa+max(1,pa>>12),int(hi*q*100)
                while h-l>max(1,l>>12):
                    m=(l+h)//2
                    if pcs(q,pa,m,ex,ey,ds)>0: l=m
                    else: h=m
                if best is None or l>best[0]: best=(l,k,ex,ey)
        if best is None: return None
        out.append((best[1],best[2],best[3],best[0])); pa=best[0]
    return None
def lean_cuts(c): q,last,cs=c; return 'endOK %d'%q,last,'[%s]'%', '.join('⟨%d, %d, %d, %d⟩'%t for t in cs)
