"""Parts of the leaves with the row of the moment of inertia."""
from math import isqrt
from leafs import *
def mulU(a,b): return a*b//S50+1
def lvH(L):
    A2,A3=L['a2'].mul(L['a2']),L['a3'].mul(L['a3']); D53=cub(L['d25']).sub(cub(L['d35']))
    return dict(L,m1=D53,m5=cub(L['d12']).mul(A2.sub(ONE)).sub(cub(L['d13']).mul(A3.sub(ONE))).add(cub(L['d23']).mul(A3.sub(A2))))
class CoreH(CoreR):
    def __init__(s,L,D,e2,e3):
        CoreR.__init__(s,L,D,e2,e3); s.la=s.nd; t=con2(D['i']); h=s.h; g=[s.g[0].mul(t),s.rx.nsm(2).neg().mul(t),s.g[2].mul(t)]
        m=lambda a,b,c,d: a.mul(d).sub(b.mul(c))
        A1,A2_,A3_=m(h[1][1],h[1][2],h[2][1],h[2][2]),m(h[1][0],h[1][2],h[2][0],h[2][2]),m(h[1][0],h[1][1],h[2][0],h[2][1])
        G2,G3=m(g[1],h[1][2],g[2],h[2][2]),m(g[1],h[1][1],g[2],h[2][1]); G1=m(h[1][0],g[1],h[2][0],g[2])
        s.de=t.mul(h[0][0].mul(A1).sub(h[0][1].mul(A2_)).add(h[0][2].mul(A3_)))
        s.u=g[0].mul(A1).sub(h[0][1].mul(G2)).add(h[0][2].mul(G3))
        s.v=h[0][0].mul(G2).sub(g[0].mul(A2_)).add(h[0][2].mul(G1))
        s.w=h[0][0].mul(G3.neg()).sub(h[0][1].mul(G1)).add(g[0].mul(A3_))
    def solve(s): return True
    def rest(s):
        L=s.L; la=s.la; A,de,u,v,w=s.A,s.de,s.u,s.v,s.w; m1,m5,x3,y3=L['m1'],L['m5'],L['x3'],L['y3']; one=ONE; e2,e3=s.e2,s.e3
        a=m1.mul(u); mb=m1.mul(v); dyA=de.mul(s.yA); s2=mb.sub(dyA); b=s.A2.mul(s2); mc=m1.mul(w); dy3=de.mul(y3); bc=mc.sub(dy3); c=b.sub(bc); ab=a.sub(b); abc=a.sub(bc); dA=de.mul(A); dx3=de.mul(x3); An=dA.neg(); x3n=dx3.neg(); Ax=dA.sub(dx3)
        d25q=L['d25'].mul(L['d25']); d35q=L['d35'].mul(L['d35']); w25=s.P25.W.mul(d25q); w35=s.P35.W.mul(d35q); xc=x3.mul(mc)
        s.qh=pQ(s.P12,An,ab).add(pQ(s.P13,x3n,abc)).add(pQ(s.P23,Ax,c)).add(m5.mul(w25.mul(v.mul(dyA.sub(s2))).nsm(3).add(s.P35.ka.mul(w.mul(dy3.sub(bc)))).sub(a.mul(u).nsm(3))))
        s.ch=pC(s.P12,An,ab).add(pC(s.P13,x3n,abc)).add(pC(s.P23,Ax,c)).add(m5.mul(w25.mul(v.mul(d25q.mul(mb.mul(mb)).nsm(15).sub(dA.mul(b).nsm(36)))).add(w35.mul(x3.mul(w).mul(d35q.mul(xc.mul(xc)).nsm(15).sub(dx3.mul(bc).nsm(36))))).add(a.mul(a).mul(u).nsm(15))))
        s.Vv=pF(s.P12,An,ab).add(pF(s.P13,x3n,abc)).add(m5.mul(u)).add(la.mul(u).nsm(2)); s.Dv=s.Vv.add(a).add(pF(s.P25,dA,b)).add(pF(s.P35,dx3,bc))
        r2,r3,a2,a3,rho,sY,y2=[L[k] for k in ('r2','r3','a2','a3','rho','sY','y2')]; Y=m1.mul(sY)
        s.R3=cub(rho); s.r=rho.mul(rho).neg(); s.a23=cub(a2); s.a33=cub(a3); s.W1=one.sub(s.R3); s.W2=s.a23.mul(om(e2,s.R3)); s.W3=s.a33.mul(om(e3,s.R3)); s.dW=s.W2.sub(s.W1); s.iw=inv(s.dW.mul(s.dW),s.D['iw'])
        aA=a2.mul(a2).mul(A); s.T2=r2.mul(a2.mul(aA.mul(aA)).mul(om(e2,s.R3))).add(r3.mul(a3.mul(om(e3,s.R3)))); s.sW=s.W1.add(r2.mul(s.W2)).add(r3.mul(s.W3)); q1=s.r.mul(s.r).mul(rho)
        s.Sh=Y.add(la).mul(one.sub(q1)).add(r2.mul(Y.add(la.mul(y2)).mul(a2.mul(om(e2,q1))))).add(r3.mul(Y.add(la.mul(y3)).mul(a3.mul(om(e3,q1))))).neg(); s.Bt=sY.add(one).add(s.P25.W.mul(y2)).add(s.P35.W.mul(y3))
        s.sh=one.add(r2.mul(a2)).add(r3.mul(a3)); s.BS=s.Bt.mul(s.sh); s.e1=one.add(s.r); s.dm=s.dW.mul(m5); s.dq=de.mul(s.qh); return s.ir2.ok and s.iw.ok
def hsizeH(n):
    mk=lambda W,X,d: dict(W=W,ka=3*W*X*d*d*X)
    P12=mk(n['r2']*n['d12']**3,1-n['x2'],n['d12']); P13=mk(n['r3']*n['d13']**3,1-n['x3'],n['d13']); P23=mk(n['r2']*n['r3']*n['d23']**3,n['X23'],n['d23']); P25=mk(n['r2']*n['d25']**3,n['x2'],n['d25']); P35=mk(n['r3']*n['d35']**3,n['x3'],n['d35'])
    x2,x3,m1,m5,r3,y2,y3=[n[k] for k in ('x2','x3','m1','m5','r3','y2','y3')]; A=-r3*x3/n['r2']; A2=n['a2']**2; H=np.zeros((len(A),3,3),complex); yA=y2*A
    H[:,0]=np.stack([m1*(P12['ka']+P13['ka'])+3*m5,-m1*A2*P12['ka'],-m1*P13['ka']],1); H[:,1]=np.stack([3+0*m1,P25['ka']*A2,P35['ka']],1); H[:,2]=np.stack([-m1*P13['ka'],-m1*A2*P23['ka'],m5*P35['ka']+m1*(P13['ka']+P23['ka'])],1)
    g=np.stack([P12['W']*A+P13['W']*x3-P12['ka']*A2*yA-P13['ka']*y3,-2*r3*x3,P23['W']*(A-x3)-P13['W']*x3+2*(P13['W']*(1-x3)+P23['W']*n['X23'])+P13['ka']*y3+P23['ka']*(y3-A2*yA)],1); o=[np.linalg.det(H)]
    for k in range(3): Hk=H.copy(); Hk[:,:,k]=g; o.append(np.linalg.det(Hk))
    return max(float(np.abs(x).max()) for x in o)
def buildH(L0,e2,e3,labs=(0,1,2),verbose=False,qD=4,L1=None):
    L=L1 or lvH(L0); n={k:vals(np.array(L[k].poly())) for k in LU}; s2=1. if e2 else -1.; fr=lambda y: free(y,qD); rho=n['rho']; R3=rho**3; dW=n['a2']**3*(1-s2*R3)-(1-R3); r=-rho*rho
    big=hsizeH(n)*1.2; i=0
    if not np.isfinite(big): raise Bad('Hvector')
    while big/2**i>8 and i<60: i+=1
    D=dict(ir2=fr(1/n['r2']),iw=fr(1/dW**2),i=i); C=CoreH(L,D,e2,e3); C.rest()
    if not (C.ir2.ok and C.iw.ok): raise Bad('Hinverse '+' '.join(k for k,t in (('r2',C.ir2),('dW',C.iw)) if not t.ok))
    if not C.la.nmOK: raise Bad('Hla')
    D['en']=en=isqrt(C.la.nm()*S50)+1
    if verbose: print('   i',i,'la %.2g'%(C.la.nm()/S50),{k:'%.2g(%.0e)%s'%(abs(complex(*[z/S50 for z in getattr(C,k).c0()])),getattr(C,k).nm()/S50,'' if getattr(C,k).nmOK else '!') for k in ('de','u','v','w','qh','ch','Vv','Dv')})
    out=[]
    for zi in labs:
        E=lab0(n,r,zi,fr); T=LabS(C,E)
        if not T.ok: raise Bad('Hlabel %d'%zi)
        ka0=T.nums(1)[0].nm()//S50; j=0
        while ka0>8*4**j and j<32: j+=1
        if j: E['j']=j; T=LabS(C,E)
        E['s']=[]
        for sg in (1,-1):
            ka,Nn,B=T.nums(sg); nv=lambda x: fr(1/vals(np.array(x.poly()))); ik,iN=nv(ka),nv(Nn); jk,jN=inv(ka,ik),inv(Nn,iN)
            if verbose: print('   label %d %+d j %d'%(zi,sg,j),'ka %.2g(%.0e) N %.2g(%.0e)'%(abs(ka.poly()[0]),ka.nm()/S50,abs(Nn.poly()[0]),Nn.nm()/S50),'inv',jk.nmOK,jN.nmOK,{k:'%.1e%s'%(x.nm()/S50,'' if x.nmOK else '!') for k,x in B.items()})
            if not jk.nmOK: raise Bad('Hka %d %+d'%(zi,sg))
            if not jN.nmOK: raise Bad('HN %d %+d'%(zi,sg))
            if not all(x.nmOK for x in B.values()): raise Bad('Hrange %d %+d %s'%(zi,sg,' '.join(k for k,x in B.items() if not x.nmOK)))
            z={k:B[k].nm() for k in B}; a=[S50,z['D'],mulU(en,z['B']),z['S'],mulU(en,z['R']),mulU(en,z['L']),z['M'],z['O'],jk.nm(),jN.nm()]; p=4**j; zn,room=findz(*a,p)
            if verbose: print('      Z 2^%.1f room 2^%.1f'%(math.log2(zn)-128 if zn else 999,room))
            if zn is None or not sizK(*a,zn,p): raise Bad('Hsize %d %+d 2^%.1f'%(zi,sg,room))
            E['s'].append((zn,ik,iN,room))
        out.append(E)
    return D,out,C
def buildHp(L0,e2,e3,labs=(0,1,2),L1=None):
    L1=L1 or lvH(L0)
    try: D,Es,_=buildH(L0,e2,e3,labs,L1=L1); return D,Es,{}
    except (Bad,OverflowError,ValueError) as e: w=str(e)[:40]
    if w[:8] in ('Hinverse','Hvector','Hla') or len(labs)==1: return None,[],{k:w for k in labs}
    D=None; keep=[]; bad={}
    for zi in labs:
        try: D,Es,_=buildH(L0,e2,e3,(zi,),L1=L1); keep+=Es
        except (Bad,OverflowError,ValueError) as e: bad[zi]=str(e)[:40]
    return D,keep,bad
def buildSp(L,e2,e3,labs):
    try: D,Es,_=buildS(L,e2,e3,labs); return D,Es,{}
    except (Bad,OverflowError,ValueError) as e: w=str(e)[:40]
    if w[:8] in ('Sinverse','Svector') or len(labs)==1: return None,[],{k:w for k in labs}
    D=None; keep=[]; bad={}
    for zi in labs:
        try: D1,Es,_=buildS(L,e2,e3,(zi,)); D=D1; keep+=Es
        except (Bad,OverflowError,ValueError) as e: bad[zi]=str(e)[:40]
    return D,keep,bad
def buildRSH(L,e2,e3,first='H',L1=None):
    L1=L1 or lvH(L); reg=L.get('m1') is not None; DR=DS=DH=None; ER=[]; ES=[]; EH=[]; todo=(0,1,2); why=[]
    for k in (('R','H','S') if first=='R' else ('H','S','R')):
        if not todo or (k!='H' and not reg): continue
        if k=='H': DH,EH,bad=buildHp(L,e2,e3,todo,L1)
        elif k=='S': DS,ES,bad=buildSp(L,e2,e3,todo)
        elif first=='R': DR,ER,bad=buildRp(L,e2,e3)
        else:
            try: DR,ER,_=buildR(L,e2,e3,2,todo); bad={}
            except (Bad,np.linalg.LinAlgError,OverflowError,ValueError) as e: bad={z:str(e)[:40] for z in todo}
        todo=tuple(bad); why.append(k+' '+' '.join('%d:%s'%x for x in list(bad.items())[:1]))
    if todo: raise Bad(' '.join(w[:44] for w in why)+('' if reg else ' no m1'))
    return DR,ER,DS,ES,DH,EH
def leanHG(D): return '  ir2 := %s\n  iw := %s\n  i := %d\n  en := %d\n'%(pkn_(D['ir2']),pkn_(D['iw']),D['i'],D['en'])
