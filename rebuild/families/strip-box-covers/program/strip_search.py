# The quotient or the power of a complex number is formed in the order of steps of CPython (Objects/complexobject.c), written again here for single numbers:
# Copyright (c) 2001-2025 Python Software Foundation, PSF-2.0; the licence text stands in THIRD_PARTY of this release.
"""The search over one box of a strip chart. A box is halved again and again; each part is closed by a reason that whole numbers can check.
The four real coordinates and the errors are whole numbers in units of 2^-40; approximate roots and the choice of the next coordinate use the machine's numbers."""
import os,sys,json,math
HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE)
import tm2p_exact_lib_v1 as L
from length_after_glibc import length
SC=L.SCALE
RADIUS=1034834473201                       # outside this circle in the last two coordinates nothing is asked
SMALL_CUBE=int((0.30**3)*SC)               # below this value of Q^3 all three cube roots are taken at once
LU_START=SC<<64
NPIECE=40                                  # leaves in one piece of the file

# ---- evaluation of the table of operations of a chart ----------------------------------------------------------------
FAIL=L.TM2P(L.BM10,L.BM10,0,0,0,0,False)
def T(x): return L.pTighten(x) if x.ok else FAIL
def subT(a,b): return T(L.pSub(a,b))
def mulT(a,b): return T(L.pMul(a,b))
def sqT(a): return T(L.pSq(a))
def quad(f,a):
    r,ok=f(a); return r if ok else FAIL
OPS={'neg':lambda n,a:L.pNeg(a[0]),'mulI':lambda n,a:L.pMulI(a[0]),'scale':lambda n,a:L.pScaleNat(n[2],a[0]),'inv':lambda n,a:quad(L.pInvQuad,a[0]),
     'sqrtR':lambda n,a:quad(L.pSqrtRealQuad,a[0]),'cbrtR':lambda n,a:quad(L.pCbrtRealQuad,a[0]),
     'add':lambda n,a:T(L.pAdd(a[0],a[1])) if n[3] else L.pAdd(a[0],a[1]),'sub':lambda n,a:subT(a[0],a[1]) if n[3] else L.pSub(a[0],a[1]),
     'mul':lambda n,a:mulT(a[0],a[1]) if n[3] else L.pMul(a[0],a[1]),'sq':lambda n,a:sqT(a[0]) if n[3] else L.pSq(a[0]),
     'pow3':lambda n,a:mulT(sqT(a[0]),a[0]) if n[3] else L.pPow3(a[0]),'pow5':lambda n,a:mulT(sqT(sqT(a[0])),a[0]) if n[3] else L.pPow5(a[0])}
class Chart:
    """the table of one chart: nodes (operation, arguments, factor, rounded or not) and the orders in which they are evaluated"""
    def __init__(self,path):
        self.__dict__.update(json.load(open(path)))
    def run(self,order,env,val=None):
        val={} if val is None else val; N=self.nodes
        for i in order:
            if i in val: continue
            n=N[i]; op=n[0]
            if op=='one': val[i]=L.P_ONE
            elif op in OPS: val[i]=OPS[op](n,[val[j] for j in n[1]])
            else: val[i]=env[op]
        return val
    def geometry(self,alo,ahi,slo,shi):
        a,s=mid(alo,ahi),mid(slo,shi); g=self.run(self.order_geometry,{'var0':L.pVar1(*a),'var1':L.pVar2(*s)}); v=[g[i] for i in self.values_geometry]
        val=dict(zip(self.values_program,v)); val.update((i,L.P_ONE) for i in self.leaves_one)
        return self.run(self.derived,{},val),all(x.ok for x in v)
    def with_P(self,g,rlo,rhi,ilo,ihi):
        (mr,rr),(mi,ri)=mid(rlo,rhi),mid(ilo,ihi); P=L.pVar3(mr,mi,L.cNormHi(rr,ri)); v=dict(g); v.update((i,P) for i in self.leaves_P)
        return self.run(self.part_P,{'varP':P},v)
def mid(lo,hi):
    m=(lo+hi)//2; return m,max(hi-m,m-lo)

# ---- roots and reasons -----------------------------------------------------------------------------------------------
def outside(rlo,rhi,ilo,ihi,R):
    r=0 if rlo<=0<=rhi else min(abs(rlo),abs(rhi)); i=0 if ilo<=0<=ihi else min(abs(ilo),abs(ihi)); return r*r+i*i>R*R
def seed_at(c):
    if c==0: return None
    y=1.0/(3.0*c*c); return (int(round(c.real*SC)),int(round(c.imag*SC)),int(round(y.real*SC)),int(round(y.imag*SC)))
def third_root(c):
    """c**(1/3) as Python takes it, with this length"""
    l=length(c.real,c.imag)**(1.0/3.0); t=math.atan2(c.imag,c.real)*(1.0/3.0); return complex(l*math.cos(t),l*math.sin(t))
def seed_of(Q3):
    c=complex(L.getSlot(Q3.R,L.SH0),L.getSlot(Q3.I,L.SH0))/SC; return None if c==0 else seed_at(third_root(c))
def cube_root(Q3,s):
    r,ok=L.pRootQuad([L.pNeg(Q3),L.P_ZERO,L.P_ZERO,L.P_ONE],*s); return r,(ok and L.pNz(r))
def ball(a): return ((L.getSlot(a.R,L.SH0),L.getSlot(a.I,L.SH0)),L.pTailExact(a))
def others_excluded(r,qp):
    c=L.pConst(*qp[0]); a=subT(L.pTighten(L.pMulW3(r)),c); b=subT(L.pTighten(L.pMulW3Sq(r)),c)
    return a.ok and b.ok and L.pLo(a)>qp[1] and L.pLo(b)>qp[1]
def product(xs,up):
    r=LU_START
    for x in xs: r=(r*x+(SC-1 if up else 0))>>40
    return r
def three_differ(v,ch):
    f=[[v[i] for i in s] for s in(ch.s12,ch.s13,ch.s23)]
    if not all(t.ok for s in f for t in s): return False
    lo=[product([L.pLo(t) for t in s],0) for s in f]; hi=[product([L.pHi(t) for t in s],1) for s in f]
    return any(hi[i]<lo[j] for i in range(3) for j in range(3) if i!=j)
def reason(ch,val,Q,lam=True):
    """a reason that closes the box for this cube root, or None and how much each coordinate matters"""
    v=dict(val); v.update((i,Q) for i in ch.leaves_Q); e={'inQ':Q}; v=ch.run(ch.order_F,e,v); a,b,c=(v[ch.out[k]] for k in('F13','F23','F1323'))
    if L.pNz(a): return 'f13',None
    if L.pNz(b): return 'f23',None
    if L.pNz(c): return 'f1323',None
    v=ch.run(ch.order_LU,e,v)
    if three_differ(v,ch): return 'lu',None
    if a.ok and b.ok:
        w=L.find_precond4d(a,b)
        if w is not None and L.pPrecond4D(a,b,*w): return ('pre',w),None
    if lam:
        v=ch.run(ch.order_LAM,e,v); l=v[ch.out['lam2']]
        if l.ok and (L.pImLo(l)>0 or L.pImHi(l)<0 or L.pReHi(l)<=0): return 'lam',None
    v=ch.run(ch.order_sens,e,v); s=[0.0,0.0,0.0]
    for i in ch.sens:
        x=v[i]
        if not x.ok: continue
        h=max(1,L.pHi(x))
        for k,sh in enumerate((L.SH1,L.SH2,L.SH3)): s[k]+=L.nNormHi(L.slotAbs(x.R,sh),L.slotAbs(x.I,sh))/h
    return None,s
def next_axis(b,s):
    wa,ws,wr,wi=(b[2*j+1]-b[2*j] for j in range(4)); wp=max(wr,wi)
    if s is None: w=[wa,ws,wr,wi]; return max(range(4),key=lambda j:w[j])
    if wp>=8*max(wa,ws,1): return 2 if wr>=wi else 3
    w=[s[0],s[1],s[2]*wr/max(wp,1),s[2]*wi/max(wp,1)]; return max(range(4),key=lambda j:w[j])
def cube_up(N):
    if N<=0: return 0
    r=int(round(N**(1.0/3.0)))
    while r**3<N: r+=1
    while r>0 and (r-1)**3>=N: r-=1
    return r

# ---- the tree --------------------------------------------------------------------------------------------------------
class OverBudget(Exception): pass
class Open(Exception): pass
class Search:
    def __init__(self,chart,maxd,small=False): self.ch=chart; self.maxd=maxd; self.once=small; self.budget=None; self.n=0
    def leaf(self,k):
        self.n+=1
        if self.budget is not None and k!='outDisk':
            self.budget-=1
            if self.budget<0: raise OverBudget()
    def open(self,b,d):
        if self.budget is None: raise Open('box %s at depth %d'%(b,d))
    def small(self,val,Q3):
        if not(self.once and Q3.ok) or L.pHi(Q3)>SMALL_CUBE: return None
        r=cube_up(L.pHi(Q3)*SC*SC); k,_=reason(self.ch,val,L.pBall(r),False)
        if k is None: return None
        self.leaf(k); return ('leafDisk',r,k)
    def build(self,b,g=None,qp=None,d=0):
        ch=self.ch
        if outside(*b[4:8],RADIUS): self.leaf('outDisk'); return ('outDisk',)
        if g is None:
            g,ok=ch.geometry(*b[0:4])
            if not ok:
                if d>=self.maxd: return self.open(b,d)
                return self.split(b,None,qp,0 if b[1]-b[0]>=b[3]-b[2] else 1,d)
        val=ch.with_P(g,*b[4:8]); Q3=val[ch.out['Q3']]
        if Q3.ok and qp is not None: return self.branch(b,g,val,Q3,qp,d)
        t=self.small(val,Q3)
        if t is not None: return t
        s=None
        if Q3.ok and L.pLo(Q3)>0:
            seed=seed_of(Q3)
            if seed is not None:
                r,ok=cube_root(Q3,seed)
                if ok:
                    three=[r,L.pTighten(L.pMulW3(r)),L.pTighten(L.pMulW3Sq(r))]
                    if three[1].ok and three[2].ok:
                        k=[reason(ch,val,q) for q in three]
                        if all(x[0] is not None for x in k):
                            for x in k: self.leaf(x[0])
                            return ('leafAll3',seed,k[0][0],k[1][0],k[2][0])
                        s=next((x[1] for x in k if x[1] is not None),None); first=self.budget is None
                        if first: self.budget=NPIECE; keep=self.n
                        try:
                            sub=[]
                            for q in three:
                                t=self.branch(b,g,val,Q3,ball(q),d)
                                if t is None:
                                    if first: raise OverBudget()
                                    return None
                                sub.append(t)
                            if first: self.budget=None
                            return ('branch3',seed,*sub)
                        except OverBudget:
                            if not first: raise
                            self.budget=None; self.n=keep
        if d>=self.maxd: return self.open(b,d)
        return self.split(b,g,qp,next_axis(b,s),d)
    def branch(self,b,g,val,Q3,qp,d):
        t=self.small(val,Q3)
        if t is not None: return t
        seed=seed_at(complex(qp[0][0],qp[0][1])/SC); r,ok=cube_root(Q3,seed) if seed is not None else (None,False)
        if ok and others_excluded(r,qp):
            k,s=reason(self.ch,val,r)
            if k is not None: self.leaf(k); return ('leafBr',seed,k)
            if d>=self.maxd: return None
            t=self.split(b,g,ball(r),next_axis(b,s),d); return None if t is None else ('stepQ',seed,t)
        if d>=self.maxd: return None
        return self.split(b,g,qp,next_axis(b,None),d)
    def split(self,b,g,qp,ax,d):
        m=(b[2*ax]+b[2*ax+1])//2; l=list(b); r=list(b); l[2*ax+1]=m; r[2*ax]=m; g=g if ax>=2 else None; a=self.build(l,g,qp,d+1)
        if a is None: return None
        c=self.build(r,g,qp,d+1); return None if c is None else ('split',ax,a,c)

# ---- pieces and their numbers ----------------------------------------------------------------------------------------
def leaves(t):
    return {'outDisk':lambda:1,'leafAll3':lambda:3,'leafBr':lambda:1,'leafDisk':lambda:1,'split':lambda:leaves(t[2])+leaves(t[3]),'geomB':lambda:leaves(t[1]),
            'stepQ':lambda:leaves(t[2]),'branch3':lambda:leaves(t[2])+leaves(t[3])+leaves(t[4])}[t[0]]()
def mark(t,kept=False):
    """'geomB' stands above every tree that is halved only in the last two coordinates: there the first part of the table is evaluated once"""
    if t[0]=='split':
        if t[1]>=2: u=('split',t[1],mark(t[2],True),mark(t[3],True)); return u if kept else ('geomB',u)
        return ('split',t[1],mark(t[2]),mark(t[3]))
    if t[0]=='branch3': return ('branch3',t[1],mark(t[2],kept),mark(t[3],kept),mark(t[4],kept))
    if t[0]=='stepQ': return ('stepQ',t[1],mark(t[2],kept))
    return t
def pieces(t,path=()):
    if t[0]=='split' and leaves(t)>NPIECE: return pieces(t[2],path+(2*t[1],))+pieces(t[3],path+(2*t[1]+1,))
    return [(path,hex(number(mark(t))))]
TAG={'outDisk':0,'split':2,'geomB':3,'branch3':4,'stepQ':5,'leafAll3':6,'leafBr':7,'leafDisk':8}
REASON={'lu':0,'f13':1,'f23':2,'f1323':3,'lam':4}
def rdiv(n,d): return (2*n+d)//(2*d)
def number(t):
    """the tree as one whole number, lowest bits first"""
    v=n=0
    def put(x,k):
        nonlocal v,n
        assert 0<=x<1<<k; v|=x<<n; n+=k
    def integer(x):
        z=2*x if x>=0 else -2*x-1; l=z.bit_length(); assert l<64; put(l,6); put(z,l)
    def why(k):
        if isinstance(k,tuple):
            put(5,3)
            for x in k[1]: integer(x)
        else: put(REASON[k],3)
    st=[(t,(0,0))]
    while st:
        t,c=st.pop(); put(TAG[t[0]],4)
        if t[0]=='outDisk': continue
        if t[0]=='split': put(t[1],2); st+=[(t[3],c),(t[2],c)]; continue
        if t[0]=='geomB': st.append((t[1],c)); continue
        if t[0]=='leafDisk': integer(t[1]); why(t[2]); continue
        a,b,x,y=t[1]; integer(a-c[0]); integer(b-c[1]); q=a*a+b*b; e=3*q*q; p=(rdiv(SC**3*(a*a-b*b),e),rdiv(SC**3*(-2*a*b),e)) if e else (0,0)
        if (x,y)==p: put(0,1)
        else: put(1,1); integer(x-p[0]); integer(y-p[1])
        c=(a,b)
        if t[0]=='branch3': st+=[(t[4],c),(t[3],c),(t[2],c)]
        elif t[0]=='stepQ': st.append((t[2],c))
        else:
            for k in t[2:]: why(k)
    return v
