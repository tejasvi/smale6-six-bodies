"""The size leaf."""
from leafr import *
def sizK(S,d,b,s,r,l,m,o,ik,iN,zn,p):
    return 3*iN*b*d**4*ik**2*S**2+3*iN*o*d**2*ik*(s*zn*S**2+r*zn**2)*p<zn**3*S**4*p**2 and l*zn**3*S**4*p+3*m*o*zn*iN*(b*d**2*ik*S**2+o*(s*zn*S**2+r*zn**2)*p)<S**11*p
def findz(S,d,b,s,r,l,m,o,ik,iN,p):
    f=lambda z: 3*iN*b*d**4*ik**2*S**2+3*iN*o*d**2*ik*(s*z*S**2+r*z**2)*p<z**3*S**4*p**2
    hi=1
    while not f(hi):
        hi<<=1
        if hi.bit_length()>200: return None,-99.
    lo=hi>>1
    for _ in range(24):
        if hi-lo<=1: break
        mid=(lo+hi)//2
        if f(mid): hi=mid
        else: lo=mid
    k=max(0,hi.bit_length()-24); z=((hi>>k)+1)<<k if k else hi
    if not f(z): z=hi
    w=l*z**3*S**4*p+3*m*o*z*iN*(b*d**2*ik*S**2+o*(s*z*S**2+r*z**2)*p); t=S**11*p
    return z,(math.log2(t)-math.log2(w) if w else 999.)
class CoreS(CoreR):
    def __init__(s,L,D,e2,e3):
        CoreR.__init__(s,L,D,e2,e3); t=con2(D['i']); h,g=s.h,[x.mul(t) for x in s.g]
        m=lambda a,b,c,d: a.mul(d).sub(b.mul(c))
        A1,A2_,A3_=m(h[1][1],h[1][2],h[2][1],h[2][2]),m(h[1][0],h[1][2],h[2][0],h[2][2]),m(h[1][0],h[1][1],h[2][0],h[2][1])
        G2,G3=m(g[1],h[1][2],g[2],h[2][2]),m(g[1],h[1][1],g[2],h[2][1]); G1=m(h[1][0],g[1],h[2][0],g[2])
        s.de=t.mul(h[0][0].mul(A1).sub(h[0][1].mul(A2_)).add(h[0][2].mul(A3_)))
        s.u=g[0].mul(A1).sub(h[0][1].mul(G2)).add(h[0][2].mul(G3))
        s.v=h[0][0].mul(G2).sub(g[0].mul(A2_)).add(h[0][2].mul(G1))
        s.w=h[0][0].mul(G3.neg()).sub(h[0][1].mul(G1)).add(g[0].mul(A3_))
    def solve(s): return True
    def rest(s):
        L=s.L; A,de,u,v,w=s.A,s.de,s.u,s.v,s.w; m1,m5,x3,y3=L['m1'],L['m5'],L['x3'],L['y3']; one=ONE; e2,e3=s.e2,s.e3
        a=m1.mul(u); mb=m1.mul(v); dyA=de.mul(s.yA); s2=mb.sub(dyA); b=s.A2.mul(s2); mc=m1.mul(w); dy3=de.mul(y3); bc=mc.sub(dy3); c=b.sub(bc); ab=a.sub(b); abc=a.sub(bc); dA=de.mul(A); dx3=de.mul(x3); An=dA.neg(); x3n=dx3.neg(); Ax=dA.sub(dx3)
        d25q=L['d25'].mul(L['d25']); d35q=L['d35'].mul(L['d35']); w25=s.P25.W.mul(d25q); w35=s.P35.W.mul(d35q); xc=x3.mul(mc)
        s.qh=pQ(s.P12,An,ab).add(pQ(s.P13,x3n,abc)).add(pQ(s.P23,Ax,c)).add(m5.mul(w25.mul(v.mul(dyA.sub(s2))).nsm(3).add(s.P35.ka.mul(w.mul(dy3.sub(bc)))).sub(a.mul(u).nsm(3))))
        s.ch=pC(s.P12,An,ab).add(pC(s.P13,x3n,abc)).add(pC(s.P23,Ax,c)).add(m5.mul(w25.mul(v.mul(d25q.mul(mb.mul(mb)).nsm(15).sub(dA.mul(b).nsm(36)))).add(w35.mul(x3.mul(w).mul(d35q.mul(xc.mul(xc)).nsm(15).sub(dx3.mul(bc).nsm(36))))).add(a.mul(a).mul(u).nsm(15))))
        s.Vv=pF(s.P12,An,ab).add(pF(s.P13,x3n,abc)).add(m5.mul(u)).add(u.nsm(2)); s.Dv=s.Vv.add(a).add(pF(s.P25,dA,b)).add(pF(s.P35,dx3,bc))
        r2,r3,a2,a3,rho,sY,y2=[L[k] for k in ('r2','r3','a2','a3','rho','sY','y2')]; Y=m1.mul(sY)
        s.R3=cub(rho); s.r=rho.mul(rho).neg(); s.a23=cub(a2); s.a33=cub(a3); s.W1=one.sub(s.R3); s.W2=s.a23.mul(om(e2,s.R3)); s.W3=s.a33.mul(om(e3,s.R3)); s.dW=s.W2.sub(s.W1); s.iw=inv(s.dW.mul(s.dW),s.D['iw'])
        aA=a2.mul(a2).mul(A); s.T2=r2.mul(a2.mul(aA.mul(aA)).mul(om(e2,s.R3))).add(r3.mul(a3.mul(om(e3,s.R3)))); s.sW=s.W1.add(r2.mul(s.W2)).add(r3.mul(s.W3)); q1=s.r.mul(s.r).mul(rho)
        s.Sh=Y.add(one).mul(one.sub(q1)).add(r2.mul(Y.add(y2).mul(a2.mul(om(e2,q1))))).add(r3.mul(Y.add(y3).mul(a3.mul(om(e3,q1))))).neg(); s.Bt=sY.add(one).add(s.P25.W.mul(y2)).add(s.P35.W.mul(y3))
        s.sh=one.add(r2.mul(a2)).add(r3.mul(a3)); s.BS=s.Bt.mul(s.sh); s.e1=one.add(s.r); s.dm=s.dW.mul(m5); s.dq=de.mul(s.qh); return s.ir2.ok and s.iw.ok
class LabS(LabR):
    def nums(s,sg):
        C=s.C; L=C.L; de=con2(s.E['j']); l=s.al3 if sg>0 else s.al3.neg(); m1,m5=L['m1'],L['m5']; kz=s.bs.mul(l.mul(L['sY']).sub(C.Bt)); mk=m5.mul(kz); ka=mk.mul(de).mul(C.iw.mul(de)); lR=l.mul(s.Rh)
        K0=s.bs.mul(l.sub(ONE).mul(m5.mul(C.W1)).sub(m1.mul(C.sW))).nsm(3).sub(C.e1.mul(m1.mul(s.Rh)).nsm(3))
        Nn=C.qh.mul(C.qh).mul(K0).add(C.de.mul(mk.mul(C.T2).mul(C.dq).nsm(9).sub(mk.mul(C.dW).mul(C.ch)).add(s.bs.mul(C.dm).mul(C.qh.mul(C.Dv.sub(l.mul(C.Vv)))).nsm(3))))
        return ka,Nn,dict(D=C.de,B=m5.mul(C.BS),S=C.Sh,R=m5.mul(lR),L=m5.mul(l),M=m1.mul(C.e1),O=C.qh)
def lab0(n,r,zi,fr):
    ze=ZEf[zi]; den=(1+r)*(1+r*ze); al2=den/r; al=np.sqrt(al2+0j); al=np.where((al*np.conj(al[0])).real<0,-al,al); g_=al**3
    return dict(z=zi,il=fr(1/den),ir=fr(1/r),g=fr(g_),k=fr(1/g_),j=0)
def hsize(n):
    mk=lambda W,X,Y,d: dict(W=W,ka=3*W*X*d*d*X)
    P12=mk(n['r2']*n['d12']**3,1-n['x2'],0,n['d12']); P13=mk(n['r3']*n['d13']**3,1-n['x3'],0,n['d13']); P23=mk(n['r2']*n['r3']*n['d23']**3,n['X23'],0,n['d23']); P25=mk(n['r2']*n['d25']**3,n['x2'],0,n['d25']); P35=mk(n['r3']*n['d35']**3,n['x3'],0,n['d35'])
    x2,x3,m1,m5,r3,y2,y3=[n[k] for k in ('x2','x3','m1','m5','r3','y2','y3')]; A=-r3*x3/n['r2']; A2,A3=n['a2']**2,n['a3']**2; H=np.zeros((len(A),3,3),complex); yA=y2*A
    D53=n['d25']**3-n['d35']**3; Sm=P12['W']*(1-x2)+P13['W']*(1-x3); nd=n['d12']**3*(A2-1)-n['d13']**3*(A3-1)+n['d23']**3*(A3-A2)+Sm*D53
    H[:,0]=np.stack([m1*(P12['ka']+P13['ka'])+3*m5,-m1*A2*P12['ka'],-m1*P13['ka']],1); H[:,1]=np.stack([3+0*m1,P25['ka']*A2,P35['ka']],1); H[:,2]=np.stack([-m1*P13['ka'],-m1*A2*P23['ka'],m5*P35['ka']+m1*(P13['ka']+P23['ka'])],1)
    g=np.stack([P12['W']*A+P13['W']*x3-P12['ka']*A2*yA-P13['ka']*y3,-2*r3*x3*nd,P23['W']*(A-x3)-P13['W']*x3+2*(P13['W']*(1-x3)+P23['W']*n['X23'])+P13['ka']*y3+P23['ka']*(y3-A2*yA)],1); o=[np.linalg.det(H)]
    for k in range(3): Hk=H.copy(); Hk[:,:,k]=g; o.append(np.linalg.det(Hk))
    return max(float(np.abs(x).max()) for x in o)
def buildS(L,e2,e3,labs=(0,1,2),verbose=False,qD=4):
    n={k:vals(np.array(L[k].poly())) for k in LU}; s2=1. if e2 else -1.; fr=lambda y: free(y,qD); rho=n['rho']; R3=rho**3; dW=n['a2']**3*(1-s2*R3)-(1-R3); r=-rho*rho
    big=hsize(n)*1.2; i=0
    if not np.isfinite(big): raise Bad('Svector')
    while big/2**i>8 and i<60: i+=1
    D=dict(ir2=fr(1/n['r2']),iw=fr(1/dW**2),i=i); C=CoreS(L,D,e2,e3); C.rest()
    if not (C.ir2.ok and C.iw.ok): raise Bad('Sinverse '+' '.join(k for k,t in (('r2',C.ir2),('dW',C.iw)) if not t.ok))
    if verbose: print('   i',i,{k:'%.2g(%.0e)%s'%(abs(complex(*[z/S50 for z in getattr(C,k).c0()])),getattr(C,k).nm()/S50,'' if getattr(C,k).nmOK else '!') for k in ('de','u','v','w','qh','ch','Vv','Dv')})
    out=[]
    for zi in labs:
        E=lab0(n,r,zi,fr); T=LabS(C,E)
        if not T.ok: raise Bad('Slabel %d'%zi)
        ka0=T.nums(1)[0].nm()//S50; j=0
        while ka0>8*4**j and j<32: j+=1
        if j: E['j']=j; T=LabS(C,E)
        E['s']=[]
        for sg in (1,-1):
            ka,Nn,B=T.nums(sg); nv=lambda x: fr(1/vals(np.array(x.poly()))); ik,iN=nv(ka),nv(Nn); jk,jN=inv(ka,ik),inv(Nn,iN)
            if verbose: print('   label %d %+d j %d'%(zi,sg,j),'ka %.2g(%.0e) N %.2g(%.0e)'%(abs(ka.poly()[0]),ka.nm()/S50,abs(Nn.poly()[0]),Nn.nm()/S50),'inv',jk.nmOK,jN.nmOK,{k:'%.1e%s'%(x.nm()/S50,'' if x.nmOK else '!') for k,x in B.items()})
            if not jk.nmOK: raise Bad('Ska %d %+d'%(zi,sg))
            if not jN.nmOK: raise Bad('SN %d %+d'%(zi,sg))
            if not all(x.nmOK for x in B.values()): raise Bad('Srange %d %+d %s'%(zi,sg,' '.join(k for k,x in B.items() if not x.nmOK)))
            a=[S50]+[B[k].nm() for k in ('D','B','S','R','L','M','O')]+[jk.nm(),jN.nm()]; p=4**j; z,room=findz(*a,p)
            if verbose: print('      Z 2^%.1f room 2^%.1f'%(math.log2(z)-128 if z else 999,room))
            if z is None or not sizK(*a,z,p): raise Bad('Ssize %d %+d 2^%.1f'%(zi,sg,room))
            E['s'].append((z,ik,iN,room))
        out.append(E)
    return D,out,C
def buildRp(L,e2,e3,qN=2,qD=4):
    keep=[]; bad={}; D=None
    for zi in (0,1,2):
        try: D1,Es,_=buildR(L,e2,e3,qN,(zi,),False,qD); D=D1; keep+=Es
        except (Bad,np.linalg.LinAlgError,OverflowError,ValueError) as e:
            bad[zi]=str(e)[:40]
            if zi==0 and str(e).startswith(('Rsystem','Rinverse')): return None,[],{k:bad[0] for k in (0,1,2)}
    return D,keep,bad
def buildRS(L,e2,e3,first='R'):
    if first=='S':
        try: D,Es,_=buildS(L,e2,e3); return None,[],D,Es
        except (Bad,OverflowError,ValueError) as e: pass
    DR,ER,bad=buildRp(L,e2,e3)
    if not bad: return DR,ER,None,[]
    try: DS,ES,_=buildS(L,e2,e3,tuple(bad))
    except (OverflowError,ValueError) as e: raise Bad('S '+str(e)[:20])
    except Bad as e: raise Bad(str(e)+' R '+' '.join('%d:%s'%(k,v) for k,v in bad.items())[:60])
    return DR,ER,DS,ES
def leanHS(D): return '  ir2 := %s\n  iw := %s\n  i := %d\n'%(pkn_(D['ir2']),pkn_(D['iw']),D['i'])
def leanES(E):
    (zp,kp,np_,_),(zm,km,nm,_)=E['s']
    return '  z := %d\n'%E['z']+''.join('  %s := %s\n'%(k,pkn_(E[k])) for k in ('il','ir','g','k'))+'  j := %d\n  kp := %s\n  np := %s\n  zp := %d\n  km := %s\n  nm := %s\n  zm := %d\n'%(E['j'],pkn_(kp),pkn_(np_),zp,pkn_(km),pkn_(nm),zm)
def pkn_(t):
    from frontq import pkn
    return pkn(t)
