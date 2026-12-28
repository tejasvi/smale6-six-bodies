"""the leaf with a factor 1, 2^8, 2^14 or 2^18 at the second relation, start of the half line x > 0 by the combined relation:
b^3 + x^3 (l + e x) = 0 and b (p + q x) + x^2 (r + k x) = 0 give, for x > 0, (l + e x)(p + q x)^3 - x^3 (r + k x)^3 = 0 (list rowC). Used only at a label and sign where the cut from x = 0 (cutq) does not close."""
from leafq import *
from endq import Chart, lpq, data
from endpgen import si
def rowC(l,e,p,q,r,k):
    p2=p.mul(p); q2=q.mul(q); p3=p2.mul(p); q3=q2.mul(q); p2q=p2.mul(q); pq2=p.mul(q2); r2=r.mul(r); k2=k.mul(k); r3=r2.mul(r); k3=k2.mul(k); r2k=r2.mul(k); rk2=r.mul(k2)
    return [l.mul(p3),l.mul(p2q).nsm(3).add(e.mul(p3)),l.mul(pq2).add(e.mul(p2q)).nsm(3),l.mul(q3).add(e.mul(pq2).nsm(3)).sub(r3),e.mul(q3).sub(r2k.nsm(3)),rk2.nsm(3).neg(),k3.neg()]
class ChartC:
    """pieces of the one relation C from x = 0"""
    def __init__(s,C):
        s.C=C; s.p=polys(C); s.P=0; s.l=[]; s.stuck=False; s.m=9.; c=[abs(p[0]) for p,_ in s.p]; x0=[(c[0]/v)**(1/j) for j,v in enumerate(c) if j>0 and v>0 and c[0]>0]; s.x0=min(x0) if x0 else 1.
    def step(s):
        best=None; mt=-9
        for q in ((0,.3,.6,1.) if s.P==0 else (1.,1.1,1.3,1.7)):
            x=q*s.x0 if s.P==0 else q*s.P/S50; E,r=at(s.p,x); t,d=lpq([(E,np.zeros_like(E),r,0.)])
            if q in (0,1.): mt=max(mt,t)
            if d is None or t<=1e-6: continue
            d=[int(round(v*S50)) for v in (d[0].real,d[0].imag)]+[0,0]; big=max(abs(v) for v in d); d=d if big<=1<<100 else [(v<<100)//big for v in d]; d0=d; F=data(s.P,d,s.C,[]); D=max(1,s.P>>12)
            for sh in range(6,60,6):          # the coefficients of C differ by 10^18: a shorter direction keeps the last ones in range
                if F[0]: break
                d=[(abs(v)>>sh)*(1 if v>=0 else -1) for v in d0]; F=data(s.P,d,s.C,[])
            if not pos(F,D): continue
            while D<1<<150 and pos(F,2*D): D*=2
            lo,hi=D,2*D
            while hi-lo>max(1,lo>>7):
                m=(lo+hi)//2
                if pos(F,m): lo=m
                else: hi=m
            if best is None or lo>best[0]: best=(lo,d)
        s.m=min(s.m,mt)
        if best is None: s.stuck=True; return False
        s.P+=best[0]; s.l.append((s.P,best[1],0)); return True
def cutq0(R,Rr,C,maxn=30):
    """((P, pieces of C), (X, Y, l, m)), least margin; or None"""
    cc,c2=ChartC(C),Chart(Rr)
    for i in range(maxn):
        if cc.P*c2.P>1<<128: break
        a=[c for c in (cc,c2) if not c.stuck]
        if not a: break
        a.sort(key=lambda c: len(c.l)); a[0].step()
    if cc.P*c2.P>1<<128:
        best=None; e=[x[0] for x in cc.l]; f=[0]+[x[0] for x in c2.l]
        for i in range(len(e)):
            for j in range(len(f)):
                if e[i]*f[j]>1<<128 and (best is None or i+j<best[0]): best=(i+j,i,j)
        _,i,j=best; return (e[i],cc.l[:i+1]),(e[i],f[j],[],c2.l[:j]),min(cc.m,c2.m)
    if not cc.l or not c2.l: return None
    c1=Chart(R); c1.P=cc.P
    for i in range(maxn):
        if c1.P*c2.P>1<<128: return (cc.P,cc.l),(c1.P,c2.P,c1.l,c2.l),min(cc.m,c1.m,c2.m)
        if not c1.step(): return None
    return None
SRC=None
def buildQ0(L,e2,e3,qN=2,labs=(0,1,2),verbose=False,qD=4):
    """buildQ of leafq.py, E['st'] = [(P, pieces of C) for both signs], (0, []) where the old cut closes"""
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
    out=[]; pq=None
    for zi in labs:
        ze=ZEf[zi]; den=(1+r)*(1+r*ze); al2=den/r; al=np.sqrt(al2+0j); al=np.where((al*np.conj(al[0])).real<0,-al,al); g_=al**3
        E=dict(z=zi,il=fr(1/den),ir=fr(1/r),g=fr(g_),k=fr(1/g_)); T=LabQ(C,E)
        if not T.ok: raise Bad('label %d'%zi)
        E['s']=[]; E['st']=[]
        for sg in (1,-1):
            R,Rr=T.rq(sg); d,mg=cutq(R,Rr); st=(0,[],1)
            if d is None:
                if pq is None: pq=(L['m1'].mul(C.BS).nsm(3).neg(),L['m1'].mul(C.Sh).nsm(3))
                (A_,B_)=R[0]; x=None; n_=1
                for n_ in (1,1<<8,1<<14,1<<18):
                    V=[t.nsm(n_) for t in (pq[0],pq[1],B_[2],B_[3])] if n_>1 else [pq[0],pq[1],B_[2],B_[3]]
                    if not all(t.nmOK for t in V): break
                    x=cutq0(R,Rr,rowC(A_[3],A_[4],*V))
                    if x is not None: break
                if x is None: raise Bad('cut0 %d %+d margin %.3f'%(zi,sg,mg))
                st,d,mg=(x[0][0],x[0][1],n_),x[1],x[2]
            if verbose: print('   label %d %+d margin %.3f start %d pieces %d+%d'%(zi,sg,mg,len(st[1]),len(d[2]),len(d[3])))
            E['s'].append((d,mg)); E['st'].append(st)
        out.append(E)
    return D,out,C
def leanST(st,scale=False):
    P,l,n=st; return '%s%d, [%s]'%('%d, '%n if scale else '',P,', '.join('⟨false, %d, %s⟩'%(e,', '.join(si(v) for v in q)) for e,q,k in l))
