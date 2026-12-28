""
BASE=['t','k','omk','r1','ir3','a3','a22','a32','e2','f2','e3','f3','x2','x3','ie2','if2','y2','y3','d12','d13','d23']; IX={'r2':0,'r3':1,'s':2,'a2':3,'e':4,'f':5,'r12':6,'r13':7,'r23':8}; IX.update({n:9+i for i,n in enumerate(BASE)})
class X:
    def __init__(s,t): s.t=t
    def __add__(a,b): return X(('+',a.t,w(b).t))
    def __radd__(a,b): return X(('+',w(b).t,a.t))
    def __sub__(a,b): return X(('-',a.t,w(b).t))
    def __rsub__(a,b): return X(('-',w(b).t,a.t))
    def __mul__(a,b): return X(('*',a.t,w(b).t))
    def __rmul__(a,b): return X(('*',w(b).t,a.t))
    def __neg__(a): return X(('n',a.t))
def w(b): return b if isinstance(b,X) else X(('c',int(b)))
class Prog:
    def __init__(s): s.sl=[]; s.ix=dict(IX); s.V={n:X(('v',i)) for n,i in IX.items()}
    def let(s,name,ex):
        assert name not in s.ix,name
        k=30+len(s.sl); s.sl.append((name,ex.t)); s.ix[name]=k; s.V[name]=X(('v',k)); return s.V[name]
    def rcp(s,name,of): return s.let(name,X(('rcp',s.ix[of])))
def build():
    P=Prog(); L=P.let; g=P.V.__getitem__; r2,r3,s,a2,e,f,k,omk,a3,a22,a32,e2,f2,e3,f3,x2,x3,y2,y3,d12,d13,d23=[g(n) for n in 'r2 r3 s a2 e f k omk a3 a22 a32 e2 f2 e3 f3 x2 x3 y2 y3 d12 d13 d23'.split()]
    r2c=L('r2c',r2+0); r3c=L('r3c',r3+0); a2c=L('a2c',a2+0); op=L('op',1+s*s); X2=L('X2',r2*a2)                 # rows for the crude sizes and the law
    q2=L('q2',r2*x2); ir3g=P.rcp('ir3g','r3c'); x3=L('x3g',-((1+q2)*ir3g)); V3=L('V3',x3*f2); y3=P.rcp('y3g','V3'); a32=P.rcp('a32g','x3g')      # x3 from the centre of mass, y3 = 1/(x3 f^2), a3^2 = 1/x3: better graded than the base slots
    rh=P.rcp('rh','d23'); R2=L('R2',d23*d23); rh2=L('rh2',rh*rh); dx12=L('dx12',1-x2); dx13=L('dx13',1-x3); dx23=L('dx23',x2-x3); dy12=L('dy12',1-y2); dy13=L('dy13',1-y3); dy23=L('dy23',y2-y3)
    q3=L('q3',r3*x3); ir2=P.rcp('ir2','r2c'); z2=L('z2',ir2+x2); u5=L('u5',e3-1); iu5=P.rcp('iu5','u5'); iY=L('iY',dx23*R2)
    D12=L('D12',d12*rh); D13=L('D13',d13*rh); T12=L('T12',D12*D12); T13=L('T13',D13*D13); g12=L('g12',T12*D12); g13=L('g13',T13*D13); G12=L('G12',g12*dx12); G13=L('G13',g13*dx13)
    mh=L('mh',(G12*(1+q2)+r3*(x2*G13-dx23))*(a22*iu5)); Lh=L('Lh',mh+(r2*G12+r3*G13))
    V2=L('V2',x2*e2); eb=L('eb',r2*e); fb=L('fb',r3*f); be=L('be',eb*(V2*V2)); ga=L('ga',fb*(V3*V3)); sb=L('sb',be+ga); sg=L('sg',1+sb); bg=L('bg',be*ga); sg3=L('sg3',1+(be*V2+ga*V3))
    ah=L('ah',r2*(G12*(T12*dx12))); bh=L('bh',r3*(G13*(T13*dx13))); dh=L('dh',r2*(r3*(iY*iY))); th=L('th',dh*(ah+bh)+(ah*bh)*(R2*R2)); ith=P.rcp('ith','th')
    As=L('As',ah*ith); Bs=L('Bs',bh*ith); Ds=L('Ds',(rh2*rh2)*(dh*ith)); mit=L('mit',mh*ith); ta=L('ta',sg+(mh*R2)*(As*(ga+bg)+Bs*(be+bg)+Ds*sb)+(mh*mit)*bg); iT=P.rcp('iT','ta')
    k1=L('k1',g12*(1+q2)+g13*q3); k3=L('k3',r3*(1-g13)-3*(Lh*q3)); k5=L('k5',mh*u5); k2=L('k2',-(k1+k3+k5)); mb=L('mb',rh2*(mit*be)); mg=L('mg',rh2*(mit*ga)); Aq=L('Aq',As*ga); Bq=L('Bq',Bs*be)
    n13=L('n13',k1*(Ds*sg+mb*ga)-k3*(As*sg+mb)+k5*(Ds-Aq)); n12=L('n12',k1*((Bs+Ds)*sg+mg*(1+be))+k3*(Bs*sg+mg)+k5*(Bs*(1+ga)+Ds+mg)); n15=L('n15',R2*(k1*(Bq+Ds*sb+rh2*(mit*bg))-(k3+k5)*Aq+k3*Bq)-u5)
    P13=L('P13',R2*(n13*iT)); P12=L('P12',R2*(n12*iT)); P15=L('P15',n15*iT); P23=L('P23',P13-P12)
    E12=L('E12',g12*(T12*(dy12*dy12))); E13=L('E13',g13*(T13*(dy13*dy13))); h25=L('h25',e*(a22*a22)); E0=L('E0',(r2+r3)*(dy23*dy23)+(1+r2)*E12-r2*E13+rh2*(mh*h25))
    ML=L('ML',r2*(g12*P12-9*(R2*(E12*z2)))+r3*(g13*P13-9*(R2*(E13*x3)))+mh*P15); E1=L('E1',ML+2*(Lh*P15))
    Kh=L('Kh',9*E0+r2*(rh2*((g13-g12)*(P13+3*dy13)+(2*Lh+g12+(r2+r3)+mh*e3)*(P23+3*dy23)+(mh*(f3-e3))*(P13-P15-3*y3)))); kh=L('kh',z2*Kh)
    def cu(n,u,v): q=L('q'+n,(u+v)*(u+v)); return v*(q+4*(v*v))+u*(q+4*(u*u))
    # the self-stressed triangle 1-2-5 (t12 ~ t25 ~ -mh, tree sum ta small): the cubic sum over its three edges is written with the DEVIATIONS of forces and tensions (exact identity, no large cancellation)
    U2=L('U2',3*(z2*a22)); v25=L('v25',V2*(P15-P12)); v35=L('v35',V3*(P15-P13)); U22=L('U22',U2*U2); t12=L('t12',r2*G12); F12=L('F12',ah*P12); f25=L('f25',rh2*k2-(rh2*rh2)*(dh*P23)); f51=L('f51',bh*P13-rh2*k1); den=L('den',(t12*(mh*(eb*V2)))*mh); iden=P.rcp('iden','den')
    uh=L('uh',3*((z2-x3)*dy23)); vh=L('vh',P23*dx23); C23=L('C23',r2*(r3*cu('23',uh,vh)))
    ua=L('u12',(-3)*((z2*dy12)*T12)); va=L('v12',(P12*dx12)*T12); F2=F12*F12
    lead=L('lead',5*(((P15-P12)*(((f25*(2*F12+f25))*t12-F2*(q2*Lh-r2*(r3*dx23)))*mh)+P15*(((f51*(2*F12+f51))*t12-F2*(r3*G13-Lh))*(mh*(eb*V2))))*iden))
    rest=L('rest',r2*(D12*(ua*((3*va)*(va+ua)+5*(ua*ua))))+(rh2*rh2)*(mh*(eb*(U2*((3*v25)*(v25+U2)+5*U22))+fb*(v35*((5*v35)*v35+9*v35+27)+135))))
    ub=L('u13',(-3)*((x3*dy13)*T13)); vb=L('v13',(P13*dx13)*T13); C13=L('C13',r3*(D13*cu('13',ub,vb))); Ch=L('Ch',C23+lead+(rest+C13))
    LC=L('LC',Lh*Ch); Lr=L('Lr',Lh*rh2); W1=L('W1',1+k); A2=L('A2',a22*a2); A3=L('A3',a32*a3); W2=L('W2',omk*A2); W3=L('W3',omk*A3); wz=L('w',W2-W1); qh=L('qh',r2*(W2*(a22*(z2*z2)))+r3*(W3*x3))
    yb=L('yb',r2*(g12*dy12)+r3*(g13*dy13)+mh); iL=P.rcp('iL','Lh'); Yp=L('Yp',yb*iL); QK=L('QK',27*((Lr*qh)*kh)-wz*LC); N3=L('N3',(Yp-1)*QK+3*((W1*kh-(wz*rh2)*E1)*kh)); return P
ROWS=['r2c','r3c','a2c','a3','op','X2','rh','rh2','dy12','dy13','u5','mh','Lh','th','ta','P12','P13','ML','kh','Lr','w','W1','A2','A3','Yp','QK','N3']
def count(P):
    def c(t): return 0 if t[0] in 'vc' or t[0]=='rcp' else sum(c(x) for x in t[1:])+(1 if t[0]=='*' and 'c' not in (t[1][0],t[2][0]) else 0)
    return sum(c(t) for n,t in P.sl)+17
def base(v,inv,I,one):
    """slots 9 .. 29 from the nine census values with d12, d13, d23 given directly (v[6:9] = d12 d13 d23 of the lift)"""
    r2,r3,s,a2,e,f,d12,d13,d23=v; t=s*s*s; k=I(t); omk=one-k; r1=inv(omk); ir3=inv(r3); a3=-(((one+k)*r1)+r2*a2)*ir3; a22=a2*a2; a32=a3*a3; e2=e*e; f2=f*f; x2=inv(a22); x3=inv(a32); ie2=inv(e2); if2=inv(f2)
    return dict(t=t,k=k,omk=omk,r1=r1,ir3=ir3,a3=a3,a22=a22,a32=a32,e2=e2,f2=f2,e3=e2*e,f3=f2*f,x2=x2,x3=x3,ie2=ie2,if2=if2,y2=a22*ie2,y3=a32*if2,d12=d12,d13=d13,d23=d23)
def evaluate(P,v,inv,I,one,const):
    S={i:x for i,x in enumerate(v)}; b=base(v,inv,I,one); S.update({IX[n]:x for n,x in b.items()})
    def ev(t):
        o=t[0]
        if o=='v': return S[t[1]]
        if o=='c': return const(t[1])
        if o=='n': return -ev(t[1])
        if o=='rcp': return inv(S[t[1]])
        if o=='*' and t[1][0]=='c' and isinstance(const(1),int): return ev(t[2])*t[1][1]
        x,y=ev(t[1]),ev(t[2]); return x+y if o=='+' else x-y if o=='-' else x*y
    for i,(n,t) in enumerate(P.sl): S[30+i]=ev(t)
    return {n:S[i] for n,i in P.ix.items() if i in S}
if __name__=='__main__': P=build(); print('steps',21+len(P.sl),'last slot',29+len(P.sl),'products',count(P),'rows',len(ROWS),'reciprocals',4+sum(1 for n,t in P.sl if t[0]=='rcp')+0)
