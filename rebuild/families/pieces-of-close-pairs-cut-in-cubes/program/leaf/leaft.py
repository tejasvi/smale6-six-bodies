"""The leaves with the row of the moment of inertia."""
from leafh import *
def rows_np(n,g5nd):
    mk=lambda W,X,d: dict(W=W,ka=3*W*X*d*d*X)
    P12=mk(n['r2']*n['d12']**3,1-n['x2'],n['d12']); P13=mk(n['r3']*n['d13']**3,1-n['x3'],n['d13']); P23=mk(n['r2']*n['r3']*n['d23']**3,n['X23'],n['d23']); P25=mk(n['r2']*n['d25']**3,n['x2'],n['d25']); P35=mk(n['r3']*n['d35']**3,n['x3'],n['d35'])
    x2,x3,m1,m5,r3,y2,y3=[n[k] for k in ('x2','x3','m1','m5','r3','y2','y3')]; A=-r3*x3/n['r2']; A2=n['a2']**2; yA=y2*A
    return ((m1*(P12['ka']+P13['ka'])+3*m5,-m1*A2*P12['ka'],-m1*P13['ka'],P12['W']*A+P13['W']*x3-P12['ka']*A2*yA-P13['ka']*y3),(3+0*m1,P25['ka']*A2,P35['ka'],-2*r3*x3*g5nd),
        (-m1*P13['ka'],-m1*A2*P23['ka'],m5*P35['ka']+m1*(P13['ka']+P23['ka']),P23['W']*(A-x3)-P13['W']*x3+2*(P13['W']*(1-x3)+P23['W']*n['X23'])+P13['ka']*y3+P23['ka']*(y3-A2*yA)))
KROWS=((0,1),(0,2),(1,2))
def pickk(n,g5nd):
    r=rows_np(n,g5nd); r2,R=n['r2'],n['r3']*n['x3']; best=None
    for k,(i,j) in enumerate(KROWS):
        a,b=r[i],r[j]; m=lambda p,q: a[p]*b[q]-a[q]*b[p]
        V=np.stack([m(1,2)-r2*m(0,2)+R*m(0,1),R*(a[3]*b[1]-a[1]*b[3])-r2*(a[3]*b[2]-a[2]*b[3]),(a[3]*b[2]-a[2]*b[3])+R*(a[0]*b[3]-a[3]*b[0]),-((a[3]*b[1]-a[1]*b[3])+r2*(a[0]*b[3]-a[3]*b[0]))])
        c=V.mean(1); s=np.linalg.norm(c); v=float(np.linalg.norm(V-c[:,None],axis=0).max()/max(s,1e-300)); z=float(np.abs(V).max())
        if np.isfinite(v) and (best is None or v<best[0]): best=(v,k,z)
    if best is None: raise Bad('Tvector')
    return best[1],best[2]
class CoreT(CoreH):
    def __init__(s,L,D,e2,e3,hom=True):
        CoreR.__init__(s,L,D,e2,e3); s.la=s.nd if hom else ONE; t=con2(D['i']); H={1:s.h[0],5:s.h[1],3:s.h[2]}; G={1:s.g[0],5:s.rx.nsm(2).neg() if hom else s.g[1],3:s.g[2]}; i,j={0:(1,5),1:(1,3),2:(5,3)}[D['k']]
        h2,h3,f2,f3=H[i],H[j],G[i].mul(t),G[j].mul(t); r,R=L['r2'],s.rx; m=lambda a,b,c,d: a.mul(d).sub(b.mul(c))
        G2=m(f2,h2[2],f3,h3[2]); G3=m(f2,h2[1],f3,h3[1]); G1=m(h2[0],f2,h3[0],f3)
        s.de=t.mul(m(h2[1],h2[2],h3[1],h3[2]).sub(r.mul(m(h2[0],h2[2],h3[0],h3[2]))).add(R.mul(m(h2[0],h2[1],h3[0],h3[1]))))
        s.u=R.mul(G3).sub(r.mul(G2)); s.v=G2.add(R.mul(G1)); s.w=G3.add(r.mul(G1)).neg()
def buildT(L0,e2,e3,labs=(0,1,2),verbose=False,qD=4,L1=None,hom=True):
    L=(L1 or lvH(L0)) if hom else L0; n={k:vals(np.array(L[k].poly())) for k in LU}; s2=1. if e2 else -1.; fr=lambda y: free(y,qD); rho=n['rho']; R3=rho**3; dW=n['a2']**3*(1-s2*R3)-(1-R3); r=-rho*rho; w='T' if hom else 'U'
    if hom: g5=1.+0*n['m1']
    else: Sm=n['r2']*n['d12']**3*(1-n['x2'])+n['r3']*n['d13']**3*(1-n['x3']); g5=n['d12']**3*(n['a2']**2-1)-n['d13']**3*(n['a3']**2-1)+n['d23']**3*(n['a3']**2-n['a2']**2)+Sm*(n['d25']**3-n['d35']**3)
    k,big=pickk(n,g5); big*=1.2; i=0
    while big/2**i>8 and i<60: i+=1
    D=dict(ir2=fr(1/n['r2']),iw=fr(1/dW**2),i=i,k=k); C=CoreT(L,D,e2,e3,hom); C.rest()
    if not (C.ir2.ok and C.iw.ok): raise Bad(w+'inverse '+' '.join(q for q,t in (('r2',C.ir2),('dW',C.iw)) if not t.ok))
    if not C.la.nmOK: raise Bad(w+'la')
    D['en']=en=isqrt(C.la.nm()*S50)+1
    if verbose: print('  ',w,'k',k,'i',i,'la %.2g'%(C.la.nm()/S50),{q:'%.2g(%.0e)%s'%(abs(complex(*[z/S50 for z in getattr(C,q).c0()])),getattr(C,q).nm()/S50,'' if getattr(C,q).nmOK else '!') for q in ('de','u','v','w','qh','ch','Vv','Dv')})
    out=[]
    for zi in labs:
        E=lab0(n,r,zi,fr); T=LabS(C,E)
        if not T.ok: raise Bad(w+'label %d'%zi)
        ka0=T.nums(1)[0].nm()//S50; j=0
        while ka0>8*4**j and j<32: j+=1
        if j: E['j']=j; T=LabS(C,E)
        E['s']=[]
        for sg in (1,-1):
            ka,Nn,B=T.nums(sg); nv=lambda x: fr(1/vals(np.array(x.poly()))); ik,iN=nv(ka),nv(Nn); jk,jN=inv(ka,ik),inv(Nn,iN)
            if verbose: print('   label %d %+d j %d'%(zi,sg,j),'ka %.2g(%.0e) N %.2g(%.0e)'%(abs(ka.poly()[0]),ka.nm()/S50,abs(Nn.poly()[0]),Nn.nm()/S50),'inv',jk.nmOK,jN.nmOK,{q:'%.1e%s'%(x.nm()/S50,'' if x.nmOK else '!') for q,x in B.items()})
            if not jk.nmOK: raise Bad(w+'ka %d %+d'%(zi,sg))
            if not jN.nmOK: raise Bad(w+'N %d %+d'%(zi,sg))
            if not all(x.nmOK for x in B.values()): raise Bad(w+'range %d %+d %s'%(zi,sg,' '.join(q for q,x in B.items() if not x.nmOK)))
            z={q:B[q].nm() for q in B}; a=[S50,z['D'],mulU(en,z['B']),z['S'],mulU(en,z['R']),mulU(en,z['L']),z['M'],z['O'],jk.nm(),jN.nm()]; p=4**j; zn,room=findz(*a,p)
            if verbose: print('      Z 2^%.1f room 2^%.1f'%(math.log2(zn)-128 if zn else 999,room))
            if zn is None or not sizK(*a,zn,p): raise Bad(w+'size %d %+d 2^%.1f'%(zi,sg,room))
            E['s'].append((zn,ik,iN,room))
        out.append(E)
    return D,out,C
def buildTp(L0,e2,e3,labs,L1,hom):
    f=lambda ls: buildT(L0,e2,e3,ls,L1=L1,hom=hom)
    try: D,Es,_=f(labs); return D,Es,{}
    except (Bad,OverflowError,ValueError) as e: w=str(e)[:40]
    if w[1:8] in ('inverse','vector','la') or len(labs)==1: return None,[],{k:w for k in labs}
    D=None; keep=[]; bad={}
    for zi in labs:
        try: D1,Es,_=f((zi,)); D=D1; keep+=Es
        except (Bad,OverflowError,ValueError) as e: bad[zi]=str(e)[:40]
    return D,keep,bad
def buildRUT(L,e2,e3,first='T',L1=None):
    L1=L1 or lvH(L); reg=L.get('m1') is not None; DR=DU=DT=None; ER=[]; EU=[]; ET=[]; todo=(0,1,2); why=[]
    for k in (('R','T','U') if first=='R' else ('T','U','R')):
        if not todo or (k!='T' and not reg): continue
        if k=='T': DT,ET,bad=buildTp(L,e2,e3,todo,L1,True)
        elif k=='U': DU,EU,bad=buildTp(L,e2,e3,todo,None,False)
        elif first=='R': DR,ER,bad=buildRp(L,e2,e3)
        else:
            try: DR,ER,_=buildR(L,e2,e3,2,todo); bad={}
            except (Bad,np.linalg.LinAlgError,OverflowError,ValueError) as e: bad={z:str(e)[:40] for z in todo}
        todo=tuple(bad); why.append(' '.join('%d:%s'%x for x in list(bad.items())[:1]))
    if todo: raise Bad(' '.join(w[:30] for w in why)+('' if reg else ' no m1'))
    return DR,ER,DU,EU,DT,ET
def leanHK(D): return '  ir2 := %s\n  iw := %s\n  i := %d\n  en := %d\n  k := %d\n'%(pkn_(D['ir2']),pkn_(D['iw']),D['i'],D['en'],D['k'])
