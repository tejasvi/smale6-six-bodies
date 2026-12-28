"""Multipliers of the last tests, found by linear programming."""
import os, sys, math
for v in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS'): os.environ.setdefault(v,'1')
import numpy as np
import f4
from f4 import T4, ZERO, S50
from endpgen import sclL, zadd, shf, lNP, polys, at, pos, si
import one_thread
from scipy.optimize import linprog
def data(P,d,A,B):
    F=shf(P,zadd(sclL(d[0],d[1],A),sclL(d[2],d[3],B))); return (all(f.nmOK for f in F),[lNP(f) for f in F])
def lpq(LY,full=False):
    A=[np.abs(EA).sum()+ra for EA,EB,ra,rb in LY]; B=[np.abs(EB).sum()+rb for EA,EB,ra,rb in LY]; sA=[v for v in A if v>0] or [1.]; sB=[v for v in B if v>0] or [1.]; cand=[(max(sA),max(sB))]
    if full:
        for u in sA:
            for v in sB: cand.append((u,v))
        cand.append((math.sqrt(max(sA)*min(sA)),math.sqrt(max(sB)*min(sB))))
    out=[]; seen=set()
    for sa,sb in cand:
        k=(round(math.log2(sa)),round(math.log2(sb)))
        if k in seen: continue
        seen.add(k); t,d=lpq1(LY,sa,sb)
        if d is not None: out.append((t,d))
    return sorted(out,key=lambda z:-z[0])
def lpq1(LY,sa,sb):
    Au=[]; bu=[]; nv=0; bl=[]
    for EA,EB,ra,rb in LY:
        a=EA/sa; b=EB/sb; w=max(np.abs(a).sum()+ra/sa,np.abs(b).sum()+rb/sb)
        if not w>0: return -1,None
        a=a/w; b=b/w; R=np.stack([a.real,-a.imag,b.real,-b.imag],1); keep=np.abs(R[1:]).sum(1)>1e-7; C=R[1:][keep]; rest=np.abs(R[1:][~keep]).sum(); bl.append((R,C,ra/sa/w+rest,rb/sb/w+rest,1.,nv)); nv+=len(C)
    n=9+nv
    for i in range(4):
        for s in (1,-1): r=np.zeros(n); r[i]=s; r[4+i]=-1; Au.append(r); bu.append(0)
    for R,C,ra,rb,w,o in bl:
        for j,c in enumerate(C):
            for s in (1,-1): r=np.zeros(n); r[:4]=s*c; r[9+o+j]=-1; Au.append(r); bu.append(0)
        r=np.zeros(n); r[:4]=-R[0]; r[4:8]=[ra,ra,rb,rb]; r[8]=w; r[9+o:9+o+len(C)]=1; Au.append(r); bu.append(0)
    c=np.zeros(n); c[8]=-1; res=linprog(c,A_ub=np.array(Au),b_ub=np.array(bu),bounds=[(-1,1)]*4+[(0,None)]*4+[(None,None)]+[(0,None)]*nv,method='highs')
    if res.x is None: return -1,None
    x=res.x[:4]; return res.x[8],(complex(x[0],x[1])/sa,complex(x[2],x[3])/sb)
class Chart:
    def __init__(s,R):
        s.R=R; s.p=[[polys(l) for l in pr] for pr in R]; s.P=0; s.l=[]; s.stuck=False; s.m=9.; x0=[]
        for l in s.p[0]:
            c=[abs(p[0]) for p,_ in l]; k=next((i for i,v in enumerate(c) if v>0),None)
            if k is not None: x0+=[(c[k]/v)**(1/(j-k)) for j,v in enumerate(c) if j>k and v>0]
        s.x0=min(x0) if x0 else 1.
    def step(s):
        best=None; mt=-9
        for full in (False,True):
            for q in ((0,.3,1.,2.) if s.P==0 else (1.,1.2,1.6,2.5)):
                x=q*s.x0 if s.P==0 else q*s.P/S50
                for kind in (0,1):
                    LY=[]
                    for i in ((0,) if kind==0 else (1,2)):
                        EA,ra=at(s.p[i][0],x); EB,rb=at(s.p[i][1],x); LY.append((EA,EB,ra,rb))
                    CA=lpq(LY,full)
                    if q in (0,1.): mt=max([mt]+[z[0] for z in CA])
                    for t,d in CA[:4]:
                        if d is None or t<=1e-6: continue
                        d=[int(round(v*S50)) for v in (d[0].real,d[0].imag,d[1].real,d[1].imag)]; big=max(abs(v) for v in d); d=d if big<=1<<100 else [(v<<100)//big for v in d]; Fs=[data(s.P,d,*s.R[i]) for i in ((0,) if kind==0 else (1,2))]; ps=lambda D: all(pos(F,D) for F in Fs)
                        D=max(1,s.P>>12)
                        if not ps(D): continue
                        while D<1<<150 and ps(2*D): D*=2
                        lo,hi=D,2*D
                        while hi-lo>max(1,lo>>7):
                            m=(lo+hi)//2
                            if ps(m): lo=m
                            else: hi=m
                        if best is None or lo>best[0]: best=(lo,d,kind)
            if best is not None: break
        s.m=min(s.m,mt)
        if best is None: s.stuck=True; return False
        s.P+=best[0]; s.l.append((s.P,best[1],best[2])); return True
def cutq(R,Rr,maxn=40):
    c1,c2=Chart(R),Chart(Rr)
    for i in range(maxn):
        if c1.P*c2.P>1<<128: break
        a=[c for c in (c1,c2) if not c.stuck]
        if not a: return None,min(c1.m,c2.m)
        a.sort(key=lambda c: len(c.l)); a[0].step()
    if c1.P*c2.P<=1<<128: return None,min(c1.m,c2.m)
    best=None; e=[0]+[x[0] for x in c1.l]; f=[0]+[x[0] for x in c2.l]
    for i in range(len(e)):
        for j in range(len(f)):
            if e[i]*f[j]>1<<128 and (best is None or i+j<best[0]): best=(i+j,i,j)
    _,i,j=best; return (e[i],f[j],c1.l[:i],c2.l[:j]),min(c1.m,c2.m)
def lean(d):
    X,Y,l,m=d; pp=lambda l: '[%s]'%', '.join('⟨%s, %d, %s⟩'%('true' if k else 'false',e,', '.join(si(v) for v in q)) for e,q,k in l); return '⟨%d, %d, %s, %s⟩'%(X,Y,pp(l),pp(m))
