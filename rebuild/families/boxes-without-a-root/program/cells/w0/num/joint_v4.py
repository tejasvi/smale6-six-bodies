import joint_v2 as J2
import joint_v3 as J3
from joint_v3 import *
import aff_v1 as AF
from aff_v1 import NoTab
def tradii(t,e0,X0):
    t.e0=e0; t.X0=X0; nh=hi(t.B.nu); v=(e0**3*P40-(1<<120)*nh); l=0
    if v>0:
        v//=(P40+nh); l=int(v**(1/3))
        while l**3>v: l-=1
        while (l+1)**3<=v: l+=1
    t.l0=min(l,e0); zz=-(-(1<<80)//X0); t.Z0=-(-zz//(1<<24))*(1<<24); t.ok=t.l0<=e0 and t.l0**3*(P40+nh)+(nh<<120)<=e0**3*P40 and X0*t.Z0>=1<<80
class Node4:
    n=0
    def __init__(s,bx,U,rad,near=None):
        s.id=Node4.n; Node4.n+=1; s.bx=bx; s.u=U; s.pre=False; s.ra=1.0; s.kk={}
        try: t=AF.atab(bx,U,near); s.t=s.b=t; t.e0,t.l0,t.X0,t.Z0=rad; s.pre=True; a=t.B.a; s.ra=a[2]/max(P40/10,math.hypot(a[0],a[1])); s.mh=t.W; s.near=cen(t.u)
        except NoTab as e: s.why=str(e); s.near=near
    def cut(s,key='',wf=None):
        if key in s.kk: return s.kk[key]
        B=s.bx; w=(wf or dirs)(s); best=None
        for i in sorted(range(3),key=lambda i:-w[i]):
            j=2*i
            if B[j+1]-B[j]>=1<<10: best=i; break
        if best is None: raise Stop('box too small')
        i=2*best; m=(B[i]+B[i+1])>>1; a=list(B); a[i+1]=m; b=list(B); b[i]=m; rad=(s.b.e0,s.b.l0,s.b.X0,s.b.Z0) if s.pre else s.rad; ns=[]; C=''; pf=[]; ex='T.c%s %s'%('sat'[best],z(m))
        for q in (a,b):
            q=tuple(q)
            if FR.killOK(FR.mkCo(q),s.u): ex+=' T.kill'; pf.append(None); continue
            n=Node4(q,s.u,rad,s.near); n.rad=rad; pf.append(len(ns)); ns.append(n); ex+=' (T.use B%d U0)'%n.id
        s.kk[key]=(w[best],ex,ns,pf); return s.kk[key]
def widths(bx,i):
    q=list(bx)
    for j in range(3):
        if j!=i: m=(bx[2*j]+bx[2*j+1])>>1; q[2*j]=m; q[2*j+1]=m
    return tuple(q)
def dirs(n):
    if not n.pre: return [ (n.bx[1]-n.bx[0])*2, n.bx[3]-n.bx[2], (n.bx[5]-n.bx[4])*.5 ]
    out=[]
    for i in range(3):
        try: t=AF.atab(widths(n.bx,i),n.u,n.near); B=t.B; out.append(sum(getattr(B,k)[2]/max(P40/20,math.hypot(*getattr(B,k)[:2])) for k in ('a','b','K','nu','f1')))
        except NoTab: out.append(1e9)
    return out
def tw(t,cx,cy):
    B=t.B; X=(cx,cy,1<<10); x2=mul(X,X); x3=cube(X); w0=wencg(1/cen(x3)); dq=add(ONE,mul(B.nu,sub(ONE,quo(x3,ONE,w0[1])))); s_=wenc(cen(dq)**(1/3)); ok,R=cbAll(ONE,dq,s_[1]); r=(s_[1][0],s_[1][1],R)
    p=mul(B.f1,add(mul(r,r),B.f)); kw=wenc(cmath.sqrt(cen(B.f)/cen(p))); K=(kw[1][0],kw[1][1],rootR(p,B.f,kw[1])); t_=mul(cube(K),r); r2=mul(r,r); xa=sub(x2,B.a); yb=sub(mul(r2,x2),B.b); g2=wenc(cmath.sqrt(cen(B.qa)/cen(xa))); g3=wenc(cmath.sqrt(cen(B.qb)/cen(yb)))
    H2=cube((g2[1][0],g2[1][1],sqR2(mul(B.qa,dinv(xa)),g2[1]))); G3=mul(r,cube((g3[1][0],g3[1][1],sqR2(mul(B.qb,dinv(yb)),g3[1])))); return add(sub(mul(r2,mul(G3,B.bm)),mul(H2,B.am)),mul(mul(t_,r2),B.ab))[2]/P40
def hdirs(cx,cy):
    def f(n):
        out=[]
        for i in range(3):
            try: out.append(tw(AF.atab(widths(n.bx,i),n.u,n.near),cx,cy))
            except Exception: out.append(1e9)
        return out
    return f
def shr4(node,k=8):
    if not hasattr(node,'sh'):
        B=node.bx; q=[]
        for i,j in ((0,1),(2,3),(4,5)): m=(B[i]+B[j])>>1; w=max(1<<8,(B[j]-B[i])//(2*k)); q+=[m-w,m+w]
        i0=Node4.n; n=Node4(tuple(q),node.u,(node.b.e0,node.b.l0,node.b.X0,node.b.Z0),node.near); Node4.n=i0; n.id=-1; node.sh=n
    return node.sh
J3.shrunk=shr4; J3.mh=lambda n: n.mh
def cut4(node,cx,cy,h):
    k=J3.HINT.get((node.id,cx,cy,h))
    return node.cut() if k is None else node.cut(k,hdirs(cx,cy))
J3.cut3=cut4
MC={}
def ccl(close,node,cx,cy,h,rg):
    k=(rg,node.id,cx,cy,h)
    if k not in MC:
        MC[k]=close(node,cx,cy,h) if node.pre else None; J2.LIM[0]+=1
        if J2.LIM[0]>J2.LIM[1]: raise Stop('limit of attempts')
    return MC[k]
def tryq(node,close,cutx,cx,cy,h,path,rg):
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
        if h%2==0 and cutx(node,cx,cy,h) and (node.id,cx,cy,h) not in J3.HINT:
            k=h//2; return ('quad',node,path,[solve5(node,close,cutx,cx+sx*k,cy+sy*k,k,path+[i],rg,depth) for i,(sx,sy) in enumerate(((-1,-1),(-1,1),(1,-1),(1,1)))])
    if depth>40: raise Stop('depth at %s h %s'%((cx/P40,cy/P40),h/P40))
    c=cut4(node,cx,cy,h); return ('cut',node,path,c,[solve5(n,close,cutx,cx,cy,h,path,rg,depth+1) for n in c[2]])
def cost(t): return t[4] if t[0]=='leaf' else sum(cost(q) for q in t[3 if t[0]=='quad' else 4])
def nodesof(t,S):
    S.add(t[1].id)
    if t[0]!='leaf': [nodesof(q,S) for q in t[3 if t[0]=='quad' else 4]]
    return S
def cell4(bx,U,e0,X0,al=.3,be=1.0,lim=400000,ramax=.5,hh=.03,hra=.05,regs='LNMF',near=None):
    Node4.n=0; MC.clear(); J3.HINT.clear(); J3.WT.clear(); J2.LIM[0]=0; J2.LIM[1]=lim
    try: t=AF.atab(bx,U,near)
    except NoTab as e: return None,'no table '+str(e)
    tradii(t,int(e0*P40),(int(X0*65536)<<24))
    if not t.ok: return None,'radii'
    root=Node4(bx,U,(t.e0,t.l0,t.X0,t.Z0),near); M,F,L,L2=closers(al); M=midH(al,hh,hra); out={}
    if root.ra>ramax: return None,'pre'
    cxm=lambda n,cx,cy,h: h>max(be*n.ra*max(math.hypot(cx,cy),.2*P40),1<<18); cxl=lambda n,cx,cy,h: h>max(be*n.ra*P40,1<<18); cxf=lambda n,cx,cy,h: h>max(be*n.ra*n.b.Z0,1<<16)
    try:
        for nm,cl,cx,H in (('L',L,cxl,P40),('N',L2,cxl,P40),('M',M,cxm,root.b.X0),('F',F,cxf,root.b.Z0)):
            if nm not in regs: continue
            out[nm]=solve5(root,cl,cx,0,0,H,[],nm); out[nm+'c']=cost(out[nm])
    except Stop as e: return None,'%s %s after %s'%(nm,e,{k:v for k,v in out.items() if k.endswith('c')})
    S=set(); [nodesof(out[k],S) for k in 'LNMF' if k in out]; out['nodes']=sum(out[k+'c'] for k in 'LNMF' if k in out); out['tries']=J2.LIM[0]; out['bases']=len(S); out['root']=root; return out,''
if __name__=='__main__':
    from hpt1 import base,roots
    s,A,T=map(float,sys.argv[1:4]); u0=min(roots(s,A,T),key=lambda v:abs(v-complex(sys.argv[4]))); e0,X0,be=map(float,sys.argv[6:9]); rA,rT=map(float,sys.argv[9].split(':')); regs=sys.argv[10]; lim=int(sys.argv[11]) if len(sys.argv)>11 else 100000
    for d in map(float,sys.argv[5].split(',')):
        b,c,r,_=base(s,A,T,u0,d,d*rA,d*rT,f=1.5,X0=X0,mar=1.0); U=(b.u[0],b.u[1],3*b.u[2]); t=time.time(); o,w=cell4(b.bx,U,e0,X0,.3,be,lim,regs=regs); q=FR.nw(FR.mkCo(b.bx),U)
        print('d',d,'spread %.5f'%r,'newton %.5f'%(q[0][2]/P40 if q else -1),'affine %.5f'%(o['root'].t.u[2]/P40) if o else '',{k:v for k,v in o.items() if k.endswith('c') or k in('nodes','bases','tries')} if o else w,kinds(o['M']) if o and 'M' in o else '','%.1f s'%(time.time()-t),flush=True)
