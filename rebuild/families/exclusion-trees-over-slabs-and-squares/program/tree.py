"""Trees of one cell: the box (slab of s) x (square of u2) is cut in s or in u2, the square of the variable is quartered, every leaf is one test of discs.py or holder.py.
A leaf over a large box is shared by its parts. EDITIONS lists the five forms in which the files were written."""
import math, cmath
from discs import *
from holder import *
import tables as TB
from tables import NoTab
def z(v): return str(v) if v>=0 else '(%d)'%v
class Stop(Exception): pass
LIM=[0,400000]
def closers(al):
    def mid(m):
        def close(node,cx,cy,h):
            b=node.b; lo_,hi_=(b.l0,b.X0) if m else (0,b.Z0)
            if eout(lo_,hi_,cx,cy,h): return Bits(1,3),1
            if m and h>P40: return None
            ax=max(math.hypot(cx,cy),.2*P40); hm=max(int(al*node.ra*ax),1<<16)
            if h<hm and False: return None
            for tok,rm in ((5,.015),(6,.02),(5,.12),(6,.15)):
                if tok==5 and not m: continue
                if rm>.03 and h>P40//32: continue
                try:
                    o=qnode(m,b.B,lo_,hi_,cx,cy,h,min(hm,h),int(rm*P40),tok)
                    if o: return o
                except Fail: return None
            return None
        return close
    def light(which):
        def close(node,cx,cy,h):
            b=node.b; B=b.B if which==0 else b.B2
            if eout(0,P40,cx,cy,h): return Bits(1,3),1
            if h>P40//4: return None
            hm=max(int(al*node.ra*P40),1<<16); r=(cx,cy,sqR(h)); R2=mul(r,r); dp=sub(add(ONE,B.nu),cube(r)); xh=b.e0
            if xh**3*hi(dp)+1<=(1<<120)*lo(B.nu): return Bits(2,3),1
            try:
                v=lbranch(B,R2,(0,0,xh),(P40,0),cx,cy,h,min(hm,h))
                if v:
                    o=Bits(4,3)
                    for f in v[0]: o.put(f,24)
                    return o.app(v[1]),v[2]+1
            except Fail: pass
            try:
                if lo(dp)>=1 and lo(B.nu)>=1:
                    s=wenc((cen(B.nu)/cen(dp))**(1/3)); ok,R=cbAll(dp,B.nu,s[1])
                    if ok:
                        x0=(s[1][0],s[1][1],R); i1=wenc(1/(1-cen(cube(x0)))); xs=[x0,mul(OM1,x0),mul(OM2,x0)]; vs=[lbranch(B,R2,x,i1[1],cx,cy,h,min(hm,h)) for x in xs] if i1 else [None]
                        if all(vs):
                            o=Bits(6,3)
                            for f in (*s[0],*i1[0],*vs[0][0],*vs[1][0],*vs[2][0]): o.put(f,24)
                            for v in vs: o.app(v[1])
                            return o,sum(v[2] for v in vs)+1
            except Fail: pass
            return None
        return close
    return mid(True),mid(False),light(0),light(1)
def rsquareR(b,cx,cy,h):
    """small x, first form: |r| < 1 over the square; witness number or None"""
    if nub(cx,cy)+sqR(h)>b.e0: return None
    x3=cube((cx,cy,sqR(h)))
    if not quoOK(x3): return None
    w=wencg(1/cen(x3))
    if w is None: return None
    q=add(ONE,mul(b.B.nu,sub(ONE,quo(x3,ONE,w[1]))))
    return w[0][0]|(w[0][1]<<24) if hi(q)+1<=P40 else None
def rsquareS(b,cx,cy,h):
    """small x, second form: |x| <= e0 and |x^3 + nu (x^3 - 1)| <= e0^3 over the square; 0 or None"""
    if nub(cx,cy)+sqR(h)>b.e0: return None
    x3=cube((cx,cy,sqR(h))); y=add(x3,mul(b.B.nu,sub(x3,ONE)))
    return 0 if hi(y)<<80<=b.e0**3 else None
HINT={}
def midH(al,hh,hra,small,rms=((5,.015),(6,.02),(5,.12),(6,.15)),rmh=((5,.05),(6,.05),(5,.15),(6,.2)),probe=True):
    """hh: largest half width with the Hoelder leaf; hra: largest relative radius of a for it"""
    def close(node,cx,cy,h):
        b=node.b; lo_,hi_=b.l0,b.X0
        if eout(lo_,hi_,cx,cy,h): return Bits(1,3),1,'M'
        if h>P40: return None
        w=(rsquareR if small=='R' else rsquareS)(b,cx,cy,h)
        if w is not None: return w,1,small
        ax=max(math.hypot(cx,cy),.2*P40); hm=max(int(al*node.ra*ax),1<<16); sm=h<=P40//50; bad=set()
        for tok,rm in (((6,.02),(5,.015),(6,.15),(5,.12)) if sm else rms):
            if tok in bad or (rm>.03 and h>P40//32): continue
            try:
                o=qnode(True,b.B,lo_,hi_,cx,cy,h,min(hm,h),int(rm*P40),tok)
                if o: return o[0],o[1],'M'
            except Fail: bad.add(tok)
        if h<=hh*P40 and node.ra<=hra:
            W=node.mh; bad=set()
            if not W.ok: return None
            for tok,rm in (((6,.05),(5,.05),(6,.2),(5,.15)) if sm else rmh):
                if tok in bad: continue
                try:
                    o=hnode(b,W,cx,cy,h,min(hm,h),int(rm*P40),tok,h)
                    if o: return o[0],o[1],'H'
                except Fail: bad.add(tok)
            if probe and node.id>=0:
                n=shr4(node)
                if n.pre and close(n,cx,cy,h) is not None: HINT[(node.id,cx,cy,h)]='x%d'%(cx>0)
        return None
    return close
def merge3(t,cap):
    """quarters over one base box with a small sum become one stream; 'M' and 'H' squares together become an 'H' stream; 'R' stays"""
    if t[0]=='leaf': return t
    if t[0]=='quad':
        k=[merge3(q,cap) for q in t[3]]
        if all(q[0]=='leaf' and q[1] is t[1] and (len(q)<6 or q[5] not in 'RSTJ') for q in k) and sum(q[4] for q in k)<cap:
            o=Bits(7,3)
            for q in k: o.app(q[3])
            c=1+sum(q[4] for q in k); r=('leaf',t[1],t[2],o,c)
            return r+(('H' if any(q[5]=='H' for q in k) else 'M'),) if len(k[0])>5 else r
        return ('quad',t[1],t[2],k)
    return ('cut',t[1],t[2],t[3],[merge3(q,cap) for q in t[4]])
def tradii(t,e0,X0):
    t.e0=e0; t.X0=X0; nh=hi(t.B.nu); v=(e0**3*P40-(1<<120)*nh); l=0
    if v>0:
        v//=(P40+nh); l=int(v**(1/3))
        while l**3>v: l-=1
        while (l+1)**3<=v: l+=1
    t.l0=min(l,e0); zz=-(-(1<<80)//X0); t.Z0=-(-zz//(1<<24))*(1<<24); t.ok=t.l0<=e0 and t.l0**3*(P40+nh)+(nh<<120)<=e0**3*P40 and X0*t.Z0>=1<<80
def hullq(W): return (W[0],W[1],sqR(W[2]))
def fork(bs,W,i):
    """children: halves in s (i = 0) or the four quarters of the square W = (x, y, half width) (i = 1)"""
    if i==0: m=(bs[0]+bs[1])>>1; return [((bs[0],m),W),((m,bs[1]),W)]
    h=(W[2]+1)//2; return [(bs,(W[0]+a*h,W[1]+b*h,h)) for a in (-1,1) for b in (-1,1)]
class Node4:
    n=0
    def __init__(s,bx,W,rad):
        s.id=Node4.n; Node4.n+=1; s.bx=bx; s.sq=W; s.u=hullq(W); s.pre=False; s.ra=1.0; s.kk={}
        try: t=TB.atabK(bx,s.u,TB.AW); s.t=s.b=t; t.e0,t.l0,t.X0,t.Z0=rad; s.pre=True; a=t.B.a; s.ra=a[2]/max(P40/10,math.hypot(a[0],a[1])); s.mh=t.W
        except NoTab as e: s.why=str(e)
    def cut(s,key='',wf=None):
        if key in s.kk: return s.kk[key]
        w=(wf or dirs)(s); i=0 if w[0]>w[1]*KS else 1; rad=(s.b.e0,s.b.l0,s.b.X0,s.b.Z0) if s.pre else s.rad; ns=[]; pf=[]
        if s.sq[2]<1<<12: raise Stop('square too small')
        for q,W in fork(s.bx,s.sq,i): n=Node4(q,W,rad); n.rad=rad; pf.append(len(ns)); ns.append(n)
        s.kk[key]=(w[i],'sq'[i],ns,pf); return s.kk[key]
KS=.6
def one(bx,U,i): m=(bx[0]+bx[1])>>1; return (bx,(U[0],U[1],0)) if i==0 else ((m,m),U)
def dirs(n):
    """relative widths of the table entries: from s alone, from u alone"""
    if not n.pre: return [(n.bx[1]-n.bx[0])*2,n.u[2]*2]
    out=[]
    for i in (0,1):
        try: B=TB.atabK(*one(n.bx,n.u,i),TB.AW).B; out.append(sum(getattr(B,k)[2]/max(P40/20,math.hypot(*getattr(B,k)[:2])) for k in ('a','b','K','nu','f1')))
        except NoTab: out.append(1e9)
    return out
def tw(t,cx,cy):
    """radius of the disc of the M5 row (sheet 1) at a point"""
    B=t.B; X=(cx,cy,1<<10); x2=mul(X,X); x3=cube(X); w0=wencg(1/cen(x3)); dq=add(ONE,mul(B.nu,sub(ONE,quo(x3,ONE,w0[1])))); s_=wenc(cen(dq)**(1/3)); ok,R=cbAll(ONE,dq,s_[1]); r=(s_[1][0],s_[1][1],R)
    p=mul(B.f1,add(mul(r,r),B.f)); kw=wenc(cmath.sqrt(cen(B.f)/cen(p))); K=(kw[1][0],kw[1][1],rootR(p,B.f,kw[1])); t_=mul(cube(K),r); r2=mul(r,r); xa=sub(x2,B.a); yb=sub(mul(r2,x2),B.b); g2=wenc(cmath.sqrt(cen(B.qa)/cen(xa))); g3=wenc(cmath.sqrt(cen(B.qb)/cen(yb)))
    H2=cube((g2[1][0],g2[1][1],sqR2(mul(B.qa,dinv(xa)),g2[1]))); G3=mul(r,cube((g3[1][0],g3[1][1],sqR2(mul(B.qb,dinv(yb)),g3[1])))); return add(sub(mul(r2,mul(G3,B.bm)),mul(H2,B.am)),mul(mul(t_,r2),B.ab))[2]/P40
def hdirs(cx,cy):
    def f(n):
        out=[]
        for i in (0,1):
            try: out.append(tw(TB.atabK(*one(n.bx,n.u,i),TB.AW),cx,cy))
            except Exception: out.append(1e9)
        return out
    return f
def shr4(node,k=8):
    if not hasattr(node,'sh'):
        B=node.bx; m=(B[0]+B[1])>>1; w=max(1<<8,(B[1]-B[0])//(2*k)); i0=Node4.n; n=Node4((m-w,m+w),(node.sq[0],node.sq[1],node.sq[2]//k),(node.b.e0,node.b.l0,node.b.X0,node.b.Z0)); Node4.n=i0; n.id=-1; node.sh=n
    return node.sh
def cut4(node,cx,cy,h):
    k=HINT.get((node.id,cx,cy,h))
    return node.cut() if k is None else node.cut(k,hdirs(cx,cy))
MC={}
def ccl(close,node,cx,cy,h,rg):
    """cached leaf attempt"""
    k=(rg,node.id,cx,cy,h)
    if k not in MC:
        MC[k]=close(node,cx,cy,h) if node.pre else None; LIM[0]+=1
        if LIM[0]>LIM[1]: raise Stop('limit of attempts')
    return MC[k]
def tryq(node,close,cutx,cx,cy,h,path,rg):
    """tree over one base node only, or None"""
    o=ccl(close,node,cx,cy,h,rg)
    if o is not None: return ('leaf',node,path,*o)
    if h%2 or not cutx(node,cx,cy,h): return None
    k=h//2; q=[]
    for i,(sx,sy) in enumerate(((-1,-1),(-1,1),(1,-1),(1,1))):
        t=tryq(node,close,cutx,cx+sx*k,cy+sy*k,k,path+[i],rg)
        if t is None: return None
        q.append(t)
    return ('quad',node,path,q)
def solve5(node,close,cutx,cx,cy,h,path,rg,depth=0):
    if node.pre:
        t=tryq(node,close,cutx,cx,cy,h,path,rg)
        if t: return t
        if h%2==0 and cutx(node,cx,cy,h) and (node.id,cx,cy,h) not in HINT:
            k=h//2; return ('quad',node,path,[solve5(node,close,cutx,cx+sx*k,cy+sy*k,k,path+[i],rg,depth) for i,(sx,sy) in enumerate(((-1,-1),(-1,1),(1,-1),(1,1)))])
    if depth>40: raise Stop('depth at %s h %s'%((cx/P40,cy/P40),h/P40))
    c=cut4(node,cx,cy,h); return ('cut',node,path,c,[solve5(n,close,cutx,cx,cy,h,path,rg,depth+1) for n in c[2]])
def cost(t): return t[4] if t[0]=='leaf' else sum(cost(q) for q in t[3 if t[0]=='quad' else 4])
def nodesof(t,S):
    S.add(t[1].id)
    if t[0]!='leaf': [nodesof(q,S) for q in t[3 if t[0]=='quad' else 4]]
    return S

HL,RLH=P40//16,.06
def cell(bx,W,e0,X0,ed,al=.3,be=.5,lim=400000,ramax=.5):
    """trees of the four regions L (small x), N (small y), M (middle), F (far) over one box (slab of s, square of u2), or (None, reason)"""
    Node4.n=0; MC.clear(); HINT.clear(); LIM[0]=0; LIM[1]=lim
    try: t=TB.atabK(bx,hullq(W),TB.AW)
    except NoTab as e: return None,'no table '+str(e)
    tradii(t,int(e0*P40),(int(X0*65536)<<24))
    if not t.ok: return None,'radii'
    root=Node4(bx,W,(t.e0,t.l0,t.X0,t.Z0)); M,F,L0,L2=closers(al); M=midH(al,ed['hh'],ed['hra'],ed['small']); out={}
    def L(node,cx,cy,h):
        o=L0(node,cx,cy,h)
        if o is not None or 'L' not in ed['holder']: return o
        if h<=HL and node.ra<=RLH and node.mh.ok:
            c=lhtest(node.b.B,node.mh,cx,cy,h)
            if c is not None: return c,8,'J'
        return None
    def N(node,cx,cy,h):
        o=L2(node,cx,cy,h)
        if o is not None or 'N' not in ed['holder']: return o
        if h<=HL and node.ra<=RLH and node.mh.ok:
            if not hasattr(node,'mhs'): node.mhs=SW(node.mh)
            c=lhtest(node.b.B2,node.mhs,cx,cy,h)
            if c is not None: return c,8,'J'
        return None
    if root.ra>ramax: return None,'pre'
    cxm=lambda n,cx,cy,h: h>max(be*n.ra*max(math.hypot(cx,cy),.2*P40),1<<18); cxl=lambda n,cx,cy,h: h>max(be*n.ra*P40,1<<18); cxf=lambda n,cx,cy,h: h>max(be*n.ra*n.b.Z0,1<<16)
    try:
        for nm,cl,cx,H in (('L',L,cxl,P40),('N',N,cxl,P40),('M',M,cxm,root.b.X0),('F',F,cxf,root.b.Z0)): out[nm]=solve5(root,cl,cx,0,0,H,[],nm); out[nm+'c']=cost(out[nm])
    except Stop as e: return None,'%s %s'%(nm,e)
    S=set(); [nodesof(out[k],S) for k in 'LNMF']; out['nodes']=sum(out[k+'c'] for k in 'LNMF'); out['bases']=len(S); out['root']=root; return out,''
