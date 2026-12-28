"""exact integer copy of the leaf in Lean and its helping data"""
from endq import *
from f4 import *
LU=['r2','r3','m1','m5','x2','x3','sY','y2','y3','d12','d13','d23','d25','d35','X23','Y23','a2','a3','rho']
class Bad(Exception): pass
ZEf=[1,np.exp(2j*np.pi/3),np.exp(-2j*np.pi/3)]
import itertools
DEGA=np.array([sum(m) for m in MON])
g_=np.sort(np.cos(np.pi*(np.arange(6)+.5)/6)); NODE=np.array(list(itertools.product(g_,g_,g_)))
def vander(U): return np.array([[np.prod([u[k]**m[k] for k in range(3)]) for m in MON] for u in U])
VAN=vander(NODE); PINV=np.linalg.pinv(VAN); PINVQ={q:np.linalg.pinv(VAN[:,DEGA<=q]) for q in range(5)}
def ls(y,q=4): o=np.zeros(len(MON),complex); o[DEGA<=q]=PINVQ[q]@y; return o
def vals(p): return VAN@p
def cut0(v):
    v=list(v)
    while v and v[-1]==0: v.pop()
    return v
def free(y,q=4):
    p=ls(np.asarray(y,complex),q); xs=cut0([int(round(float(c.real)*S50)) for c in p]); ys=cut0([int(round(float(c.imag)*S50)) for c in p]); t=tube(xs,ys,0); t.src=(xs,ys); return t
class CoreQ:
    def __init__(s,L,D,e2,e3):
        s.L=L; s.D=D; s.e2,s.e3=e2,e3; one=ONE; r2,r3,m1,m5,x2,x3,y2,y3=[L[k] for k in ('r2','r3','m1','m5','x2','x3','y2','y3')]
        s.P12=mkP4(m3(r2,L['d12']),one.sub(x2),one.sub(y2),L['d12']); s.P13=mkP4(m3(r3,L['d13']),one.sub(x3),one.sub(y3),L['d13'])
        s.P23=mkP4(m3(r2.mul(r3),L['d23']),L['X23'],L['Y23'],L['d23']); s.P25=mkP4(m3(r2,L['d25']),x2,y2,L['d25']); s.P35=mkP4(m3(r3,L['d35']),x3,y3,L['d35'])
        s.ir2=inv(r2,D['ir2']); s.A=r3.mul(x3).neg().mul(s.ir2); A=s.A
        k1=s.P12.ka.add(s.P13.ka); k5=s.P25.ka.add(s.P35.ka); m13=m1.mul(s.P13.ka); k35=m5.mul(s.P35.ka).add(m13)
        s.h=[[m1.mul(k1).add(m5.nsm(3)),k1.neg(),s.P13.ka],[m1.nsm(3),k5,s.P35.ka.neg()],[m1.mul(m13).neg(),k35,k35.add(m1.mul(s.P23.ka)).neg()]]
        s.g=[s.P12.W.mul(A).add(s.P13.W.mul(x3)),s.P25.W.mul(A).add(s.P35.W.mul(x3)).neg(),m1.mul(s.P23.W.mul(A.sub(x3)).sub(s.P13.W.mul(x3))).sub(m5.mul(s.P35.W.mul(x3))).sub(r3.mul(x3).nsm(2))]
    solve=Core.solve
    def rest(s):
        L=s.L; A,ah,b,c=s.A,s.a,s.b,s.c; m1,m5,x3=L['m1'],L['m5'],L['x3']; a=m1.mul(ah); ab=a.sub(b); abc=ab.add(c); bc=b.sub(c); An=A.neg(); x3n=x3.neg(); Ax=A.sub(x3); e2,e3=s.e2,s.e3; one=ONE; aa=a.mul(a)
        s.Q2=m1.mul(pQ(s.P12,An,ab).add(pQ(s.P13,x3n,abc)).add(pQ(s.P23,Ax,c))).add(m5.mul(pQ(s.P25,A,b).add(pQ(s.P35,x3,bc)).sub(aa.nsm(3))))
        s.C4=m1.mul(pC(s.P12,An,ab).add(pC(s.P13,x3n,abc)).add(pC(s.P23,Ax,c))).add(m5.mul(pC(s.P25,A,b).add(pC(s.P35,x3,bc)).add(aa.mul(a).nsm(15))))
        s.Vh=pF(s.P12,An,ab).add(pF(s.P13,x3n,abc)).add(m5.mul(ah)).add(ah.nsm(2)); s.Dh=s.Vh.add(a).add(pF(s.P25,A,b)).add(pF(s.P35,x3,bc))
        r2,r3,a2,a3,rho,sY,y2,y3=[L[k] for k in ('r2','r3','a2','a3','rho','sY','y2','y3')]; Y=m1.mul(sY)
        s.R3=cub(rho); s.r=rho.mul(rho).neg(); s.a23=cub(a2); s.a33=cub(a3); s.W1=one.sub(s.R3); s.W2=s.a23.mul(om(e2,s.R3)); s.W3=s.a33.mul(om(e3,s.R3)); s.dW=s.W2.sub(s.W1); s.iw=inv(s.dW.mul(s.dW),s.D['iw'])
        aA=a2.mul(a2).mul(A); s.T2=r2.mul(a2.mul(aA.mul(aA)).mul(om(e2,s.R3))).add(r3.mul(a3.mul(om(e3,s.R3)))); s.sW=s.W1.add(r2.mul(s.W2)).add(r3.mul(s.W3)); q1=s.r.mul(s.r).mul(rho)
        s.Sh=Y.add(one).mul(one.sub(q1)).add(r2.mul(Y.add(y2).mul(a2.mul(om(e2,q1))))).add(r3.mul(Y.add(y3).mul(a3.mul(om(e3,q1))))).neg(); s.Bt=sY.add(one).add(s.P25.W.mul(y2)).add(s.P35.W.mul(y3))
        s.sh=one.add(r2.mul(a2)).add(r3.mul(a3)); s.BS=m1.mul(s.Bt.mul(s.sh)); s.iq=inv(s.Q2,s.D['iQ']); s.iK=s.iq.mul(s.T2.nsm(9).sub(s.dW.mul(s.iq.mul(s.C4)))); s.m15=m1.mul(m5); s.d1=s.dW.mul(s.iq.mul(s.m15)); s.e1=one.add(s.r); return s.ir2.ok and s.iq.ok and s.iw.ok
class LabQ:
    def __init__(s,C,E):
        L=C.L; s.C=C; s.E=E; ze=ZE[E['z']]; one=ONE; r=C.r; s.den=one.add(r).mul(one.add(r.mul(ze))); s.il=inv(s.den,E['il']); s.ir=inv(r,E['ir']); s.al6=cub(s.den.mul(s.ir)); s.al3=root(s.al6,E['g'],E['k']); s.ia=r.mul(s.il); s.bs=one.sub(r.mul(r).mul(ze)).mul(s.ia); s.q3=r.mul(ze).mul(C.R3)
        s.Rm=L['m1'].mul(s.ia.mul(one.add(s.q3).add(L['r2'].mul(C.a23.mul(op(C.e2,s.q3)))).add(L['r3'].mul(C.a33.mul(op(C.e3,s.q3))))).neg()); s.ok=s.il.ok and s.ir.ok and s.al3.ok
    def rq(s,sg):
        C=s.C; L=C.L; l=s.al3 if sg>0 else s.al3.neg(); m1,m5=L['m1'],L['m5']; kz=s.bs.mul(l.mul(L['sY']).sub(C.Bt)); bb=kz.mul(C.iw.mul(C.Q2)); e1=C.e1; rr=l.mul(s.Rm).nsm(3).neg()
        Ph=s.bs.mul(l.sub(ONE).mul(m5.mul(C.W1)).sub(m1.mul(C.sW)).add(C.d1.mul(C.Dh.sub(l.mul(C.Vh))))); b1=bb.mul(m1); K=C.m15.mul(kz.mul(C.iK)).add(Ph.nsm(3)).sub(e1.mul(s.Rm).nsm(3))
        a0=bb.mul(bb).mul(bb); c0=b1.mul(C.BS).nsm(3).neg(); c1=b1.mul(C.Sh).nsm(3); z=ZERO; m5l,m5e,m5r,m5K,m1l,m1e,m1r,m1K=m5.mul(l),m5.mul(e1),m5.mul(rr),m5.mul(K),m1.mul(l),m1.mul(e1),m1.mul(rr),m1.mul(K)
        s.last=dict(a0=a0,c0=c0,c1=c1,l=l,e1=e1,rr=rr,K=K,bb=bb)
        return (([a0,z,z,m5l,m5e],[c0,c1,m5r,m5K]),([a0],[c0,c1]),([z,m1l,m1e],[m1r,m1K])),(([m5e,m5l,z,z,a0],[z,m5K,m5r,c1,c0]),([z,a0],[c1,c0]),([m1e,m1l],[z,m1K,m1r]))
def buildQ(L,e2,e3,qN=2,labs=(0,1,2),verbose=False,qD=4):
    """L: dict of T4 (letters). Returns (D, [E], core); raises Bad"""
    n={k:vals(np.array(L[k].poly())) for k in LU}; s2=1. if e2 else -1.; fr=lambda y: free(y,qD)
    mk=lambda W,X,Y,d: dict(W=W,la=3*W*Y*d*d*Y,ka=3*W*X*d*d*X)
    P12=mk(n['r2']*n['d12']**3,1-n['x2'],1-n['y2'],n['d12']); P13=mk(n['r3']*n['d13']**3,1-n['x3'],1-n['y3'],n['d13']); P23=mk(n['r2']*n['r3']*n['d23']**3,n['X23'],n['Y23'],n['d23']); P25=mk(n['r2']*n['d25']**3,n['x2'],n['y2'],n['d25']); P35=mk(n['r3']*n['d35']**3,n['x3'],n['y3'],n['d35'])
    x3,m1,m5,r3=n['x3'],n['m1'],n['m5'],n['r3']; A=-r3*x3/n['r2']; k1=P12['ka']+P13['ka']; k5=P25['ka']+P35['ka']; k35=m5*P35['ka']+m1*P13['ka']; N_=len(A); H=np.zeros((N_,3,3),complex)
    H[:,0]=np.stack([m1*k1+3*m5,-k1,P13['ka']],1); H[:,1]=np.stack([3*m1,k5,-P35['ka']],1); H[:,2]=np.stack([-m1*m1*P13['ka'],k35,-k35-m1*P23['ka']],1)
    g=np.stack([P12['W']*A+P13['W']*x3,-(P25['W']*A+P35['W']*x3),m1*(P23['W']*(A-x3)-P13['W']*x3)-m5*P35['W']*x3-2*r3*x3],1); Ni=np.linalg.inv(H); w=np.einsum('nij,nj->ni',Ni,g); ah,b,c=w.T; a=m1*ah
    Q2=sum(m*(P['la']*U*U-P['ka']*V*V) for P,U,V,m in [(P12,-A,a-b,m1),(P13,-x3,a-b+c,m1),(P23,A-x3,c,m1),(P25,A,b,m5),(P35,x3,b-c,m5)])-3*m5*a*a
    rho=n['rho']; R3=rho**3; dW=n['a2']**3*(1-s2*R3)-(1-R3); r=-rho*rho
    D=dict(ir2=fr(1/n['r2']),b=[fr(x) for x in (ah,b,c)],n=[[free(Ni[:,i,j],qN) for j in range(3)] for i in range(3)],iQ=fr(1/Q2),iw=fr(1/dW**2),R=None)
    C=CoreQ(L,D,e2,e3); ok=C.solve()
    if not ok: raise Bad('system rho %.2f'%C.rho)
    if not C.rest(): raise Bad('inverse '+' '.join(k for k,t in (('r2',C.ir2),('Q2',C.iq),('dW',C.iw)) if not t.ok))
    out=[]
    for zi in labs:
        ze=ZEf[zi]; den=(1+r)*(1+r*ze); al2=den/r; al=np.sqrt(al2+0j); al=np.where((al*np.conj(al[0])).real<0,-al,al); g_=al**3
        E=dict(z=zi,il=fr(1/den),ir=fr(1/r),g=fr(g_),k=fr(1/g_)); T=LabQ(C,E)
        if not T.ok: raise Bad('label %d'%zi)
        E['s']=[]
        for sg in (1,-1):
            R,Rr=T.rq(sg); d,mg=cutq(R,Rr)
            if verbose: print('   label %d %+d margin %.3f pieces %s'%(zi,sg,mg,None if d is None else '%d+%d'%(len(d[2]),len(d[3]))))
            if d is None: raise Bad('cut %d %+d margin %.3f'%(zi,sg,mg))
            E['s'].append((d,mg))
        out.append(E)
    return D,out,C
