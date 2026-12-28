import sys,time,math,cmath
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__))); sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import twin_v2 as tw
from twin_v2 import *
import frgen_v1 as FR
import light3 as L3
LIGHT3=[True]
class Node:
    n=0
    def __init__(s,bx,u,rad):
        s.id=Node.n; Node.n+=1; s.bx=bx; s.u=u; s.b=Base(bx,u); s.b.e0,s.b.l0,s.b.X0,s.b.Z0=rad; s.pre=s.b.kok and s.b.B.ok and s.b.B2.ok; a=s.b.B.a; s.ra=a[2]/max(1,math.hypot(a[0],a[1])); s.kids=None; K=s.b.B.K; s.w=Node.val((bx,u))
    def cut(s,key='',vf=None):
        if key:
            if not hasattr(s,'kk'): s.kk={}
            if key in s.kk: return s.kk[key]
        elif s.kids: return s.kids
        vf=vf or Node.val; V0=vf((s.bx,s.u))
        def rate(live):
            if not live: return 1e9
            g=math.log(V0/max(1e-12,max(vf(q) for q in live))); return g/math.log2(len(live)) if len(live)>1 else (1e6 if g>1e-3 else -1e6)
        B=s.bx; best=None; rad=(s.b.e0,s.b.l0,s.b.X0,s.b.Z0); wit=lambda x: '%s %s'%(z(x[0]),z(x[1]))
        for k,(i,j) in enumerate(((0,1),(2,3),(4,5))):
            m=(B[i]+B[j])>>1
            if B[j]-B[i]<1<<12: continue
            c=[]
            for lohi in (0,1):
                q=list(B); q[j if lohi==0 else i]=m; q=tuple(q); C=FR.mkCo(q)
                if FR.killOK(C,s.u): c.append(('T.kill',None)); continue
                r=FR.nw(C,s.u)
                if r and r[0][2]<s.u[2]: c.append(('(T.nw %s (T.use B{0} U{0}))'%wit(r[1]),(q,r[0])))
                else: c.append(('(T.use B{0} U{0})',(q,s.u)))
            v=rate([q for t,q in c if q]); ex='T.c%s %s '%('sat'[k],z(m))
            if best is None or v>best[0]: best=(v,ex,c)
        C=FR.mkCo(B); hf=(s.u[2]+1)//2; c=[]
        for a in (-1,1):
            for d in (-1,1):
                H=(s.u[0]+a*hf,s.u[1]+d*hf,sqR(hf))
                if FR.killOK(C,H): c.append(('T.kill',None)); continue
                r=FR.nw(C,H)
                if r and r[0][2]<H[2]: c.append(('(T.nw %s (T.use B{0} U{0}))'%wit(r[1]),(B,r[0])))
                else: c.append(('(T.use B{0} U{0})',(B,H)))
        v=rate([q for t,q in c if q])
        if best is None or v>best[0]: best=(v,'T.qd ',c)
        ns=[]; ex=best[1]; pf=[]
        for t,q in best[2]:
            if q is None: ex+=' T.kill'; pf.append(None); continue
            n=Node(q[0],q[1],rad); pf.append(len(ns)); ns.append(n); ex+=' '+t.format(n.id)
        r=(best[0],ex,ns,pf)
        if key: s.kk[key]=r
        else: s.kids=r
        return r
    @staticmethod
    def val(q):
        bx,u=q; k=(bx,u)
        if k in Node.memo: return Node.memo[k]
        U=max(1,math.hypot(u[0],u[1])); r=u[2]/P40; a=2*U/P40*r+r*r; aa=(U/P40)**2; dA=(bx[3]-bx[2])/2/P40; m1=(bx[1]/P40)**2; dm=m1-(bx[0]/P40)**2; v=a+.4*max(.2,aa)*dA+4*dm*aa*aa; Node.memo[k]=v; return v
    memo={}
def z(v): return str(v) if v>=0 else '(%d)'%v
class Stop(Exception): pass
LIM=[0,400000]
def tick(n):
    LIM[0]+=n
    if LIM[0]>LIM[1]: raise Stop('limit')
def solve(node,close,cutx,cx,cy,h,path,depth=0):
    o=close(node,cx,cy,h) if node.pre else None
    if o is not None: tick(o[1]); return ('leaf',node,path,o[0],o[1])
    if node.pre and h%2==0 and cutx(node,cx,cy,h):
        k=h//2; return ('quad',node,path,[solve(node,close,cutx,cx+sx*k,cy+sy*k,k,path+[i],depth) for i,(sx,sy) in enumerate(((-1,-1),(-1,1),(1,-1),(1,1)))])
    if depth>40: raise Stop('depth at %s h %s'%((cx/P40,cy/P40),h/P40))
    c=node.cut()
    if c is None: raise Stop('no cut')
    return ('cut',node,path,c,[solve(n,close,cutx,cx,cy,h,path,depth+1) for n in c[2]])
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
            nua=math.hypot(B.nu[0],B.nu[1])/P40; first=LIGHT3[0] and nua>.02
            if first:
                try:
                    v=L3.data3(B,cx,cy,h,min(hm,h))
                    if v: return v
                except Fail: pass
                if nua>.06: return None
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
def radii(bx,u,e0,X0): b=Base(bx,u); b.radii(int(e0*P40),(int(X0*65536)<<24)); return (b.e0,b.l0,b.X0,b.Z0) if b.ok else None
def cell(bx,u,e0,X0,al=.3,be=2.0,lim=400000,ramax=.35):
    rad=radii(bx,u,e0,X0)
    if rad is None: return None,'radii'
    n0=Node.n; LIM[0]=0; LIM[1]=lim; root=Node(bx,u,rad); M,F,L,L2=closers(al); out={}
    if not root.pre or root.ra>ramax: return None,'pre'
    cxm=lambda n,cx,cy,h: h>max(be*n.ra*max(math.hypot(cx,cy),.2*P40),1<<18); cxl=lambda n,cx,cy,h: h>max(be*n.ra*P40,1<<18); cxf=lambda n,cx,cy,h: h>max(be*n.ra*n.b.Z0,1<<16)
    try:
        for nm,cl,cx,H in (('L',L,cxl,P40),('N',L2,cxl,P40),('M',M,cxm,root.b.X0),('F',F,cxf,root.b.Z0)):
            c0=LIM[0]; out[nm]=solve(root,cl,cx,0,0,H,[]); out[nm+'c']=LIM[0]-c0
    except Stop as e: return None,'%s %s after %s'%(nm,e,{k:v for k,v in out.items() if k.endswith('c')})
    out['nodes']=LIM[0]; out['bases']=Node.n-n0; out['root']=root; return out,''
def outer(bx,u,e0f,X0,al=.3,be=2.0,lim=400000,ramax=.35,depth=0,log=None):
    e0=e0f(bx,u); o,w=cell(bx,u,e0,X0,al,be,lim,ramax)
    if o:
        if log: log(depth,'joint',o['nodes'],o['bases'],bx,u,{k:v for k,v in o.items() if k.endswith('c')})
        return ('joint',o)
    if log: log(depth,'cut',w,0,bx,u,'')
    if depth>30: raise Stop('outer depth')
    n=Node(bx,u,(P40//10,P40//11,2*P40,P40//2)); c=n.cut(); return ('cut',c[1],c[2],n,[outer(q.bx,q.u,e0f,X0,al,be,lim,ramax,depth+1,log) for q in c[2]])
