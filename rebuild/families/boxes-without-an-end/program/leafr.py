"""the leaf in a form that is regular at m1 = 0, exact integer copy of the Lean arithmetic, and its helping data.
Unknowns ah, b', c' with  b = a2^2 (m1 b' - y2 A),  b - c = m1 c' - y3 ; rows of bodies 5 and 3 divided by m1 ; Q2 = m1 q, C4 = m1 c4 ; size tau = (m1 / m5) x / sg, sg = 4^-j."""
from leafq import *
def con2(k): return con(S50>>k,0,0)          # the number 2^-k, k <= 40, exact
class CoreR:
    def __init__(s,L,D,e2,e3):
        s.L=L; s.D=D; s.e2,s.e3=e2,e3; one=ONE; r2,r3,m1,m5,x2,x3,y2,y3,a2,a3=[L[k] for k in ('r2','r3','m1','m5','x2','x3','y2','y3','a2','a3')]
        s.P12=mkP4(m3(r2,L['d12']),one.sub(x2),one.sub(y2),L['d12']); s.P13=mkP4(m3(r3,L['d13']),one.sub(x3),one.sub(y3),L['d13'])
        s.P23=mkP4(m3(r2.mul(r3),L['d23']),L['X23'],L['Y23'],L['d23']); s.P25=mkP4(m3(r2,L['d25']),x2,y2,L['d25']); s.P35=mkP4(m3(r3,L['d35']),x3,y3,L['d35'])
        s.ir2=inv(r2,D['ir2']); s.rx=r3.mul(x3); s.A=s.rx.neg().mul(s.ir2); A=s.A; s.A2=a2.mul(a2); s.A3=a3.mul(a3); s.yA=y2.mul(A); s.AyA=s.A2.mul(s.yA); P12,P13,P23,P25,P35=s.P12,s.P13,s.P23,s.P25,s.P35
        nu=cub(L['d12']).mul(s.A2.sub(one)).sub(cub(L['d13']).mul(s.A3.sub(one))).add(cub(L['d23']).mul(s.A3.sub(s.A2))); D53=cub(L['d25']).sub(cub(L['d35'])); Sm=P12.W.mul(one.sub(x2)).add(P13.W.mul(one.sub(x3))); s.nd=nu.add(Sm.mul(D53))
        s.h=[[m1.mul(P12.ka.add(P13.ka)).add(m5.nsm(3)),m1.mul(s.A2.mul(P12.ka)).neg(),m1.mul(P13.ka).neg()],[one.nsm(3),P25.ka.mul(s.A2),P35.ka],[m1.mul(P13.ka).neg(),m1.mul(s.A2.mul(P23.ka)).neg(),m5.mul(P35.ka).add(m1.mul(P13.ka.add(P23.ka)))]]
        s.g=[P12.W.mul(A).add(P13.W.mul(x3)).sub(P12.ka.mul(s.AyA)).sub(P13.ka.mul(y3)),s.rx.mul(s.nd).nsm(2).neg(),
             P23.W.mul(A.sub(x3)).sub(P13.W.mul(x3)).add(P13.W.mul(one.sub(x3)).add(P23.W.mul(L['X23'])).nsm(2)).add(P13.ka.mul(y3)).add(P23.ka.mul(y3.sub(s.AyA)))]
    solve=Core.solve
    def rest(s):
        L=s.L; A,ah,be,ga=s.A,s.a,s.b,s.c; m1,m5,x3,y3=L['m1'],L['m5'],L['x3'],L['y3']; one=ONE; e2,e3=s.e2,s.e3
        a=m1.mul(ah); mb=m1.mul(be); s2=mb.sub(s.yA); b=s.A2.mul(s2); mc=m1.mul(ga); bc=mc.sub(y3); c=b.sub(bc); ab=a.sub(b); abc=a.sub(bc); An=A.neg(); x3n=x3.neg(); Ax=A.sub(x3)
        d25q=L['d25'].mul(L['d25']); d35q=L['d35'].mul(L['d35']); w25=s.P25.W.mul(d25q); w35=s.P35.W.mul(d35q); xc=x3.mul(mc); aa=ah.mul(ah)
        s.q=pQ(s.P12,An,ab).add(pQ(s.P13,x3n,abc)).add(pQ(s.P23,Ax,c)).add(m5.mul(w25.mul(be.mul(s.yA.sub(s2))).nsm(3).add(s.P35.ka.mul(ga.mul(y3.sub(bc)))).sub(m1.mul(aa).nsm(3))))
        s.c4=pC(s.P12,An,ab).add(pC(s.P13,x3n,abc)).add(pC(s.P23,Ax,c)).add(m5.mul(w25.mul(be.mul(d25q.mul(mb.mul(mb)).nsm(15).sub(A.mul(b).nsm(36)))).add(w35.mul(x3.mul(ga).mul(d35q.mul(xc.mul(xc)).nsm(15).sub(x3.mul(bc).nsm(36))))).add(a.mul(a).mul(ah).nsm(15))))
        s.Vh=pF(s.P12,An,ab).add(pF(s.P13,x3n,abc)).add(m5.mul(ah)).add(ah.nsm(2)); s.Dh=s.Vh.add(a).add(pF(s.P25,A,b)).add(pF(s.P35,x3,bc))
        r2,r3,a2,a3,rho,sY,y2=[L[k] for k in ('r2','r3','a2','a3','rho','sY','y2')]; Y=m1.mul(sY)
        s.R3=cub(rho); s.r=rho.mul(rho).neg(); s.a23=cub(a2); s.a33=cub(a3); s.W1=one.sub(s.R3); s.W2=s.a23.mul(om(e2,s.R3)); s.W3=s.a33.mul(om(e3,s.R3)); s.dW=s.W2.sub(s.W1); s.iw=inv(s.dW.mul(s.dW),s.D['iw'])
        aA=a2.mul(a2).mul(A); s.T2=r2.mul(a2.mul(aA.mul(aA)).mul(om(e2,s.R3))).add(r3.mul(a3.mul(om(e3,s.R3)))); s.sW=s.W1.add(r2.mul(s.W2)).add(r3.mul(s.W3)); q1=s.r.mul(s.r).mul(rho)
        s.Sh=Y.add(one).mul(one.sub(q1)).add(r2.mul(Y.add(y2).mul(a2.mul(om(e2,q1))))).add(r3.mul(Y.add(y3).mul(a3.mul(om(e3,q1))))).neg(); s.Bt=sY.add(one).add(s.P25.W.mul(y2)).add(s.P35.W.mul(y3))
        s.sh=one.add(r2.mul(a2)).add(r3.mul(a3)); s.BS=s.Bt.mul(s.sh); s.iq=inv(s.q,s.D['iQ']); s.iK=s.iq.mul(s.T2.nsm(9).sub(s.dW.mul(s.iq.mul(s.c4)))); s.d1=s.dW.mul(s.iq.mul(m5)); s.e1=one.add(s.r); return s.ir2.ok and s.iq.ok and s.iw.ok
class LabR:
    def __init__(s,C,E):
        L=C.L; s.C=C; s.E=E; ze=ZE[E['z']]; one=ONE; r=C.r; s.den=one.add(r).mul(one.add(r.mul(ze))); s.il=inv(s.den,E['il']); s.ir=inv(r,E['ir']); s.al6=cub(s.den.mul(s.ir)); s.al3=root(s.al6,E['g'],E['k']); s.ia=r.mul(s.il); s.bs=one.sub(r.mul(r).mul(ze)).mul(s.ia); s.q3=r.mul(ze).mul(C.R3)
        s.Rh=s.ia.mul(one.add(s.q3).add(L['r2'].mul(C.a23.mul(op(C.e2,s.q3)))).add(L['r3'].mul(C.a33.mul(op(C.e3,s.q3))))).neg(); s.ok=s.il.ok and s.ir.ok and s.al3.ok
    def rq(s,sg):
        C=s.C; L=C.L; j=s.E['j']; de=con2(j); si=con2(2*j); l=s.al3 if sg>0 else s.al3.neg(); m1,m5=L['m1'],L['m5']; kz=s.bs.mul(l.mul(L['sY']).sub(C.Bt)); bt=m5.mul(kz.mul(de).mul(C.iw.mul(de).mul(C.q))); e1=C.e1; lR=l.mul(s.Rh)
        Ph=s.bs.mul(l.sub(ONE).mul(m5.mul(C.W1)).sub(m1.mul(C.sW)).add(C.d1.mul(C.Dh.sub(l.mul(C.Vh))))); K=m5.mul(kz.mul(C.iK)).add(Ph.nsm(3)).sub(e1.mul(m1.mul(s.Rh)).nsm(3)); z=ZERO
        a0=bt.mul(bt).mul(bt); c0=si.mul(si.mul(m5.mul(bt.mul(C.BS)))).nsm(3).neg(); c1=si.mul(bt.mul(C.Sh)).nsm(3); r=si.mul(m5.mul(lR)).nsm(3).neg(); m5l,m5e,m1e=m5.mul(l),m5.mul(e1),m1.mul(e1).nsm(1<<(2*j))
        s.last=dict(a0=a0,c0=c0,c1=c1,l=l,e1=e1,r=r,K=K,bt=bt)
        return (([a0,z,z,m5l,m1e],[c0,c1,r,K]),([a0,z,z,m5l],[c0,c1,r,K]),([m5e],[z])),(([m1e,m5l,z,z,a0],[K,r,c1,c0]),([z,m5l,z,z,a0],[K,r,c1,c0]),([m5e],[z]))
def buildR(L,e2,e3,qN=2,labs=(0,1,2),verbose=False,qD=4):
    """L: dict of T4 (letters). Returns (D, [E], core); raises Bad"""
    n={k:vals(np.array(L[k].poly())) for k in LU}; s2=1. if e2 else -1.; fr=lambda y: free(y,qD)
    mk=lambda W,X,Y,d: dict(W=W,la=3*W*Y*d*d*Y,ka=3*W*X*d*d*X,p=d*d*X,q=d*d*Y)
    P12=mk(n['r2']*n['d12']**3,1-n['x2'],1-n['y2'],n['d12']); P13=mk(n['r3']*n['d13']**3,1-n['x3'],1-n['y3'],n['d13']); P23=mk(n['r2']*n['r3']*n['d23']**3,n['X23'],n['Y23'],n['d23']); P25=mk(n['r2']*n['d25']**3,n['x2'],n['y2'],n['d25']); P35=mk(n['r3']*n['d35']**3,n['x3'],n['y3'],n['d35'])
    x2,x3,m1,m5,r3,y2,y3=[n[k] for k in ('x2','x3','m1','m5','r3','y2','y3')]; A=-r3*x3/n['r2']; A2,A3=n['a2']**2,n['a3']**2; N_=len(A); H=np.zeros((N_,3,3),complex); yA=y2*A
    D53=n['d25']**3-n['d35']**3; Sm=P12['W']*(1-x2)+P13['W']*(1-x3); nd=n['d12']**3*(A2-1)-n['d13']**3*(A3-1)+n['d23']**3*(A3-A2)+Sm*D53
    H[:,0]=np.stack([m1*(P12['ka']+P13['ka'])+3*m5,-m1*A2*P12['ka'],-m1*P13['ka']],1); H[:,1]=np.stack([3+0*m1,P25['ka']*A2,P35['ka']],1); H[:,2]=np.stack([-m1*P13['ka'],-m1*A2*P23['ka'],m5*P35['ka']+m1*(P13['ka']+P23['ka'])],1)
    g=np.stack([P12['W']*A+P13['W']*x3-P12['ka']*A2*yA-P13['ka']*y3,-2*r3*x3*nd,P23['W']*(A-x3)-P13['W']*x3+2*(P13['W']*(1-x3)+P23['W']*n['X23'])+P13['ka']*y3+P23['ka']*(y3-A2*yA)],1); Ni=np.linalg.inv(H); ah,be,ga=np.einsum('nij,nj->ni',Ni,g).T
    a=m1*ah; s2_=m1*be-yA; b=A2*s2_; bc=m1*ga-y3; c=b-bc; pq=lambda P,U,V: P['la']*U*U-P['ka']*V*V
    q=pq(P12,-A,a-b)+pq(P13,-x3,a-bc)+pq(P23,A-x3,c)+m5*(3*P25['W']*n['d25']**2*be*(yA-s2_)+P35['ka']*ga*(y3-bc)-3*m1*ah*ah)
    rho=n['rho']; R3=rho**3; dW=n['a2']**3*(1-s2*R3)-(1-R3); r=-rho*rho
    D=dict(ir2=fr(1/n['r2']),b=[fr(x) for x in (ah,be,ga)],n=[[free(Ni[:,i,j],qN) for j in range(3)] for i in range(3)],iQ=fr(1/q),iw=fr(1/dW**2),R=None)
    C=CoreR(L,D,e2,e3); ok=C.solve()
    if not ok: raise Bad('Rsystem rho %.2f'%C.rho)
    if not C.rest(): raise Bad('Rinverse '+' '.join(k for k,t in (('r2',C.ir2),('q',C.iq),('dW',C.iw)) if not t.ok))
    out=[]; sY=n['sY']; Bt=sY+1+P25['W']*y2+P35['W']*y3
    for zi in labs:
        ze=ZEf[zi]; den=(1+r)*(1+r*ze); al2=den/r; al=np.sqrt(al2+0j); al=np.where((al*np.conj(al[0])).real<0,-al,al); g_=al**3; bs=(1-r*r*ze)/al2
        bm=max(np.abs(bs*(s_*g_*sY-Bt)*q/dW**2*m5).max() for s_ in (1,-1)); j=0
        while bm/4**j>8 and j<20: j+=1
        E=dict(z=zi,il=fr(1/den),ir=fr(1/r),g=fr(g_),k=fr(1/g_),j=j); T=LabR(C,E)
        if not T.ok: raise Bad('Rlabel %d'%zi)
        E['s']=[]
        for sg in (1,-1):
            R,Rr=T.rq(sg); d,mg=cutq(R,Rr)
            if verbose: print('   label %d %+d j %d margin %.3f pieces %s'%(zi,sg,j,mg,None if d is None else '%d+%d'%(len(d[2]),len(d[3]))),{k:'%.2g(%.0e)'%(abs(complex(*[v/S50 for v in t.c0()])),t.nm()/S50) for k,t in T.last.items()})
            if d is None: raise Bad('Rcut %d %+d margin %.3f'%(zi,sg,mg))
            E['s'].append((d,mg))
        out.append(E)
    return D,out,C
