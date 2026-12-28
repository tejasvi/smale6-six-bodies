import joint_v2 as J2
from joint_v2 import *
import hoel_v1 as HO
RHO=[P40]
def rsquare(b,cx,cy,h):
    if nub(cx,cy)+sqR(h)>b.e0: return None
    x3=cube((cx,cy,sqR(h)))
    if not quoOK(x3): return None
    w=wencg(1/cen(x3))
    if w is None: return None
    q=add(ONE,mul(b.B.nu,sub(ONE,quo(x3,ONE,w[1]))))
    return w[0][0]|(w[0][1]<<24) if (hi(q)<<80)+1<=RHO[0]**3 else None
def qsm(b,cx,cy,h):
    if nub(cx,cy)+sqR(h)>b.e0: return False
    return hi(sub(mul(add(ONE,b.B.nu),cube((cx,cy,sqR(h)))),b.B.nu))<<80<=b.e0**3
def shrunk(node,k=8):
    key='sh%d'%k
    if not hasattr(node,key):
        B=node.bx; q=[]
        for i,j in ((0,1),(2,3),(4,5)): m=(B[i]+B[j])>>1; w=max(1<<8,(B[j]-B[i])//(2*k)); q+= [m-w,m+w]
        q=tuple(q); C=FR.mkCo(q); r=FR.nw(C,node.u); u=r[0] if r and r[0][2]<node.u[2] else (node.u[0],node.u[1],max(1<<10,node.u[2]//k))
        i0=Node.n; n=Node(q,u,(node.b.e0,node.b.l0,node.b.X0,node.b.Z0)); Node.n=i0; n.id=-1; setattr(node,key,n)
    return getattr(node,key)
HINT={}
def twidth(ds,dA,du,node,cx,cy):
    B=node.bx; m=[(B[i]+B[i+1])>>1 for i in (0,2,4)]; k=lambda v: max(0,int(v*P40)); b=Base((m[0]-k(ds),m[0]+k(ds),m[1]-k(dA),m[1]+k(dA),m[2],m[2]),(node.u[0],node.u[1],k(du)+1)); B=b.B; X=(cx,cy,1<<10); x2=mul(X,X); x3=cube(X); w0=wencg(1/cen(x3)); dq=add(ONE,mul(B.nu,sub(ONE,quo(x3,ONE,w0[1])))); s_=wenc(cen(dq)**(1/3)); ok,R=cbAll(ONE,dq,s_[1]); r=(s_[1][0],s_[1][1],R)
    p=mul(B.f1,add(mul(r,r),B.f)); kw=wenc(cmath.sqrt(cen(B.f)/cen(p))); K=(kw[1][0],kw[1][1],rootR(p,B.f,kw[1])); t=mul(cube(K),r); r2=mul(r,r); xa=sub(x2,B.a); yb=sub(mul(r2,x2),B.b); g2=wenc(cmath.sqrt(cen(B.qa)/cen(xa))); g3=wenc(cmath.sqrt(cen(B.qb)/cen(yb)))
    H2=cube((g2[1][0],g2[1][1],sqR2(mul(B.qa,dinv(xa)),g2[1]))); G3=mul(r,cube((g3[1][0],g3[1][1],sqR2(mul(B.qb,dinv(yb)),g3[1])))); T=add(sub(mul(r2,mul(G3,B.bm)),mul(H2,B.am)),mul(mul(t,r2),B.ab)); return T[2]/P40
def weights(node,cx,cy):
    try:
        d=1e-4; t0=twidth(0,0,0,node,cx,cy); w=[max(1e-3,twidth(*(d if i==j else 0 for i in range(3)),node,cx,cy)-t0)/d for j in range(3)]
    except Exception: return None
    return lambda q: w[0]*(q[0][1]-q[0][0])/2/P40+w[1]*(q[0][3]-q[0][2])/2/P40+w[2]*q[1][2]/P40
def mh(node):
    if not hasattr(node,'mh'): node.mh=HO.mkMH(node.b)
    return node.mh
def midH(al,hh,hra,rms=((5,.015),(6,.02),(5,.12),(6,.15)),rmh=((5,.05),(6,.05),(5,.15),(6,.2)),probe=True):
    def close(node,cx,cy,h):
        b=node.b; lo_,hi_=b.l0,b.X0
        if eout(lo_,hi_,cx,cy,h): return Bits(1,3),1,'M'
        if h>P40: return None
        if qsm(b,cx,cy,h): return 0,4,'Q'
        w=rsquare(b,cx,cy,h)
        if w is not None: return w,1,'R'
        ax=max(math.hypot(cx,cy),.2*P40); hm=max(int(al*node.ra*ax),1<<16); sm=h<=P40//50; bad=set()
        for tok,rm in (((6,.02),(5,.015),(6,.15),(5,.12)) if sm else rms):
            if tok in bad or (rm>.03 and h>P40//32): continue
            try:
                o=qnode(True,b.B,lo_,hi_,cx,cy,h,min(hm,h),int(rm*P40),tok)
                if o: return o[0],o[1],'M'
            except Fail: bad.add(tok)
        if h<=hh*P40 and node.ra<=hra:
            W=mh(node); bad=set()
            if not W.ok: return None
            for tok,rm in (((6,.05),(5,.05),(6,.2),(5,.15)) if sm else rmh):
                if tok in bad: continue
                try:
                    o=HO.hnode(b,W,cx,cy,h,min(hm,h),int(rm*P40),tok,h)
                    if o: return o[0],o[1],'H'
                except Fail: bad.add(tok)
            if probe and node.id>=0:
                n=shrunk(node)
                if n.pre and close(n,cx,cy,h) is not None: HINT[(node.id,cx,cy,h)]='x%d'%(cx>0)
        return None
    return close
WT={}
def cut3(node,cx,cy,h):
    k=HINT.get((node.id,cx,cy,h))
    if k is None: return node.cut()
    if k not in WT: WT[k]=weights(node,cx,cy)
    return node.cut(k,WT[k]) if WT[k] else node.cut()
def solve3(node,close,cutx,cx,cy,h,path,depth=0,stop=None):
    o=close(node,cx,cy,h) if node.pre else None
    if o is not None: tick(o[1]); return ('leaf',node,path,*o)
    if stop and depth>=stop[0] and h<stop[1]: raise Stop('deep at %s h %s'%((cx/P40,cy/P40),h/P40))
    if node.pre and h%2==0 and (node.id,cx,cy,h) not in HINT and cutx(node,cx,cy,h):
        k=h//2; return ('quad',node,path,[solve3(node,close,cutx,cx+sx*k,cy+sy*k,k,path+[i],depth,stop) for i,(sx,sy) in enumerate(((-1,-1),(-1,1),(1,-1),(1,1)))])
    if depth>40: raise Stop('depth at %s h %s'%((cx/P40,cy/P40),h/P40))
    c=cut3(node,cx,cy,h)
    if c is None: raise Stop('no cut')
    return ('cut',node,path,c,[solve3(n,close,cutx,cx,cy,h,path,depth+1,stop) for n in c[2]])
def cell3(bx,u,e0,X0,al=.3,be=2.0,lim=400000,ramax=.35,hh=.06,hra=.05,regs='LNMF',stop=None):
    rad=radii(bx,u,e0,X0)
    if rad is None: return None,'radii'
    n0=Node.n; HINT.clear(); WT.clear(); J2.LIM[0]=0; J2.LIM[1]=lim; root=Node(bx,u,rad); M,F,L,L2=closers(al); M=midH(al,hh,hra); out={}
    if not root.pre or root.ra>ramax: return None,'pre'
    cxm=lambda n,cx,cy,h: h>max(be*n.ra*max(math.hypot(cx,cy),.2*P40),1<<18); cxl=lambda n,cx,cy,h: h>max(be*n.ra*P40,1<<18); cxf=lambda n,cx,cy,h: h>max(be*n.ra*n.b.Z0,1<<16)
    try:
        for nm,cl,cx,H in (('L',L,cxl,P40),('N',L2,cxl,P40),('M',M,cxm,root.b.X0),('F',F,cxf,root.b.Z0)):
            if nm not in regs: continue
            c0=J2.LIM[0]; out[nm]=solve3(root,cl,cx,0,0,H,[],0,stop); out[nm+'c']=J2.LIM[0]-c0
    except Stop as e: return None,'%s %s after %s'%(nm,e,{k:v for k,v in out.items() if k.endswith('c')})
    out['nodes']=J2.LIM[0]; out['bases']=Node.n-n0; out['root']=root; return out,''
def kinds(t,k=None):
    k={} if k is None else k
    if t[0]=='leaf':
        q=t[5] if len(t)>5 else '-'; a=k.get(q,(0,0)); k[q]=(a[0]+1,a[1]+t[4]); return k
    for q in t[3 if t[0]=='quad' else 4]: kinds(q,k)
    return k
def merge3(t,cap):
    if t[0]=='leaf': return t
    if t[0]=='quad':
        k=[merge3(q,cap) for q in t[3]]
        if all(q[0]=='leaf' and q[1] is t[1] and (len(q)<6 or q[5] not in 'RYZWQ') for q in k) and sum(q[4] for q in k)<cap:
            o=Bits(7,3)
            for q in k: o.app(q[3])
            c=1+sum(q[4] for q in k); r=('leaf',t[1],t[2],o,c)
            return r+(('H' if any(q[5]=='H' for q in k) else 'M'),) if len(k[0])>5 else r
        return ('quad',t[1],t[2],k)
    return ('cut',t[1],t[2],t[3],[merge3(q,cap) for q in t[4]])
