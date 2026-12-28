""
import sys
AR0=sys.argv[:]; sys.path[:0]=['@KIT@/kb/src/s02/py','@KIT@/kb/src/s31/creg/py']; sys.argv=['x','dbg0']; import dz_prog_v7 as D7; sys.argv=AR0
X,W_,SZ,PR=D7.X,D7.W_,D7.SZ,D7.PR; UB={12:'ub2',13:'ub3',23:'ub23'}; IV={'r13':None,'r12':None,'d23':'ub23','d12r':'ub2','d13r':'ub3','d12':'ub2'}; VAR=('A1','iu','L','iv','mu','Y1','iT','th')
def build(mode=(12,'r13',2,1),ks=(0,0)):
    P=PR(); L_=P.let; g=P.V.__getitem__; r2,r3,s,a2,e,f,k,omk,a3,a22,e2,f2,c25,c35,x2,y2,d12,d13,d23=[g(n) for n in 'r2 r3 s a2 e f k omk a3 a22 e2 f2 e3 f3 x2 y2 d12 d13 d23'.split()]
    op=L_('op',1+s*s); X2r=L_('X2r',r2*a2); L_('r2c',r2+0); L_('r3c',r3+0); ir2=P.rcp('ir2','r2c'); ir3=P.rcp('ir3g','r3c'); q2=L_('q2',r2*x2); x3=L_('x3g',-((1+q2)*ir3)); q3=L_('q3',r3*x3); V2=L_('V2',x2*e2); V3=L_('V3',x3*f2); y3=P.rcp('y3g','V3'); a32=P.rcp('a32g','x3g')
    dx12,dx13,dx23,dy12,dy13,dy23=L_('dx12',1-x2),L_('dx13',1-x3),L_('dx23',x2-x3),L_('dy12',1-y2),L_('dy13',1-y3),L_('dy23',y2-y3); D12,D13,D23=L_('D12',d12*d12),L_('D13',d13*d13),L_('D23',d23*d23); c12,c13,c23=L_('c12',D12*d12),L_('c13',D13*d13),L_('c23',D23*d23); S=L_('S',1+(r2+r3))
    Lf,mf,yf,td=mode; E2=L_('E2',(c12-c23)*(1-a22)); E3=L_('E3',(c13-c23)*(1-a32)); c2S=L_('c2S',c23*S); L_('ub2',1-c25); L_('ub3',1-c35); L_('ub23',c25-c35)
    A1=L_('A1',c13*S+r2*((c12-c13)*dx12)) if mf!='r12' else L_('A1',c12*S+r3*((c13-c12)*dx13))
    iu=P.rcp('iu',UB[Lf]); L=L_('L',{12:lambda:(c2S+E2-c25*A1)*iu,13:lambda:(c2S+E3-c35*A1)*iu,23:lambda:c2S+(c25*E3-c35*E2)*iu}[Lf]()); iv=P.rcp('iv',IV[mf] or UB[Lf])
    mu=L_('mu',{'r13':lambda:L-A1,'r12':lambda:L-A1,'d23':lambda:(E3-E2)*iv,'d12r':lambda:(E2-(r2*((c12-c23)*dx12)+r3*((c13-c23)*dx13)))*iv,'d13r':lambda:(E3-(r2*((c12-c23)*dx12)+r3*((c13-c23)*dx13)))*iv,'d12':lambda:(c2S+E2-(r2*(c12*dx12)+r3*(c13*dx13)))*iv}[mf]())
    m1=P.rcp('m1','L'); m5=L_('m5',mu*m1); G23=L_('G23',c23*dy23)
    Y1=L_('Y1',{1:lambda:m1*(r2*(c12*dy12)+r3*(c13*dy13)+mu)-1,2:lambda:m1*(r3*G23-c12*dy12+(mu*c25)*y2)-y2,3:lambda:m1*((mu*c35)*y3-c13*dy13-r2*G23)-y3}[yf]())
    c2=L_('c2',(1+r2)*c12); c3=L_('c3',r3*c13); g3=L_('g3',r3*c23); m25=L_('m25',mu*c25); m35=L_('m35',mu*c35); L2=L_('L2',2*L)
    K0,KT=2**ks[0],2**ks[1]; w12=L_('w12',K0*((r2*c12)*(D12*(dx12*dx12)))); w13=L_('w13',K0*(c3*(D13*(dx13*dx13)))); w23=L_('w23',K0*((r2*g3)*(D23*(dx23*dx23)))); w25=L_('w25',K0*((q2*V2)*m25)); w35=L_('w35',K0*((q3*V3)*m35)); w15=L_('w15',K0*mu)
    h1=L_('h1',K0*(L2+c2+(c3+mu))); h2=L_('h2',K0*-(L2+c2+(g3+m25))); h3=L_('h3',K0*(g3-c3)); h5=L_('h5',K0*(m25-mu))
    b=L_('b',w15+w35); b25=L_('b25',w25+b); F11=L_('F11',KT*((w12+w23)*b25+w25*b)); F12=L_('F12',KT*(w12*b25+w15*w25)); F15=L_('F15',KT*(w15*(w12+w23+w25)+w12*w25)); F22=L_('F22',KT*((w12+w13)*b25+w15*(w25+w35))); F25=L_('F25',KT*(w25*(w12+w13+w15)+w12*w15)); F55=L_('F55',KT*(w12*(w23+w25+(w13+w15))+(w13+w15)*(w23+w25)))
    T=L_('T',w13*F11+w23*F12+w35*F15); n13=L_('n13',F11*h1+F12*h2+F15*h5); n23=L_('n23',F12*h1+F22*h2+F25*h5); n53=L_('n53',F15*h1+F25*h2+F55*h5)
    n12=L_('n12',KT*(h1*((w13+w23)*b25+w35*(w15+w25))+h3*(w13*b25+w15*w35)+h5*(w13*w15+w13*w35+w15*(w23+w35))))
    iT=P.rcp('iT','T') if td else L_('iT',W_(1)); th=L_('th',W_(1) if td else T+0); q13=L_('q13',n13*iT); q23=L_('q23',n23*iT); q53=L_('q53',n53*iT); q12=L_('q12',n12*iT); q15=L_('q15',q13-q53); q25=L_('q25',q23-q53); T9=L_('T9',9*th); T3=L_('T3',3*th)
    e12,e13,e23,e25=L_('e12',c12*(D12*(dy12*dy12))),L_('e13',c3*(D13*(dy13*dy13))),L_('e23',g3*(D23*(dy23*dy23))),L_('e25',m25*(y2*a22))
    Eh=L_('Eh',(1+r2)*e12+(e13+mu)); Fl=L_('Fl',c3*q13+mu*q15); Q1=L_('Q1',(r2*c12)*q12+Fl-T9*Eh); h=L_('H',(c2+L2)*q12+(Fl-(g3*q23+m25*q25))-T9*(Eh+ir2*((1+r2)*e12+(e23+e25)))); Th=L_('Th',th*h); hh=L_('HT',Th*h); TTh=L_('TTh',th*Th); E1=L_('E1',Q1+L2*(q15+T3*Y1))
    def cu(n,wd,u,v): u=L_('u'+n,u); v=L_('v'+n,v); q=L_('s'+n,(u+v)*(u+v)); return wd*(v*(q+4*(v*v))+u*(q+4*(u*u)))
    C1=L_('C1',cu('12',r2*d12,-(T3*((1+ir2)*(dy12*D12))),q12*(dx12*D12))+cu('13',r3*d13,-(T3*(dy13*D13)),q13*(dx13*D13))); C2=L_('C2',cu('23',(r2*r3)*d23,T3*(ir2*(dy23*D23)),q23*(dx23*D23))+cu('25',(r2*mu)*e,T3*(ir2*a22),q25*V2)); v35=L_('v35',-(q53*V3)); C3=L_('C3',mu*(q15*((q15-T3)*(q15-T3)+4*(q15*q15))-T3*((q15-T3)*(q15-T3)+4*(T3*T3)))+((r3*mu)*f)*(5*(v35*(v35*v35)))); Cc=L_('Cc',C1+(C2+C3)-36*TTh)
    W1=L_('W1',1+k); A2=L_('A2',a22*a2); A3=L_('A3',a32*a3); W2=L_('W2',omk*A2); W3=L_('W3',omk*A3); wz=L_('w',W2-W1); z2=L_('z2',ir2+x2); qh=L_('qh',r2*(W2*(a22*(z2*z2)))+r3*(W3*x3))
    QK=L_('QK',-(L*(27*(TTh*qh)+wz*Cc))); N3=L_('N3',Y1*QK+3*(Th*(W1*h+wz*E1))); yb=L_('yb',Y1*S+(1+(r2*y2+r3*y3))); Yb=L_('Yb',m1*yb); Lz=L_('Lzk',m1*((S*W1)*h+wz*(S*Q1+L2*(r2*q12+r3*q13+T3*yb)))); m5Y=L_('m5Y',m5*Y1); s3=L_('s3',r2*A2+r3*A3); Pc=L_('P3c',m1*(1+s3)); Mc=L_('M3c',m1*(1-s3)); f3=L_('f3s',X2r*(Y1+y2)+(r3*a3)*(Y1+y3)); r=L_('r',op-1)
    FY5=L_('FY5',m5*(m1*((1+Y1)+f3)-(r*k)*(m1*((1+Y1)-f3)))); PP=L_('PP',m5Y+Yb); PU=L_('PU',PP*(m1*(1+(X2r+r3*a3)))); Nk=L_('Nk',-(T3*(wz*wz))); m52=L_('m52',m5*m5)
    for j in (0,1,2):
        a=g('al%d'%j); z=g('zt%d'%j) if j else None; n=lambda q: '%s_%d'%(q,j); Om=L_(n('Om'),1-(r*r)*z if j else 1-r*r); FS=L_(n('FS'),Pc-((r*z)*k)*Mc if j else Pc-(r*k)*Mc); al2=L_(n('a2'),a*a); al3=L_(n('a3'),al2*a); L_(n('X2'),(Nk*al2)*m5); bs=L_(n('bs'),(Om*Yb)*QK+(((3*Om)*Lz)*Th-((3*op)*FS)*hh)); Omm=L_(n('Omm'),(Om*m5)*N3); ah=L_(n('ah'),(3*al2)*hh); L_(n('H0'),ah*PU); L_(n('H1'),ah*FY5); L_(n('K1'),(((3*m52)*FS)*al3)*hh)
        for sg,t in ((1,'p'),(-1,'m')): q=lambda c: '%s_%d%s'%(c,j,t); o=PP-al3*m5Y if sg==1 else PP+al3*m5Y; o=L_(q('OF'),o if j==0 else Om*o); L_(q('X1'),o*h); L_(q('K2'),m52*(Omm*((1-al3) if sg==1 else (1+al3))+bs))
    return P
conv,rows,choose=D7.conv,D7.rows,D7.choose; _S={}
def steps(sgn,mode,ks=(0,0)):
    if (sgn,mode,ks) not in _S: P=build(mode,ks); _S[(sgn,mode,ks)]=(SZ.steps(sgn)[:21]+[dict(slot=35+i,kind='rcp',x=t[1]) if t[0]=='rcp' else dict(slot=35+i,kind='ce',x=conv(t)) for i,(n,t) in enumerate(P.sl)],P)
    return _S[(sgn,mode,ks)]
MODES=[(a,b,c,d) for a in (12,13,23) for b in ('r13','r12','d23','d12r','d13r','d12') for c in (1,2,3) for d in (0,1)]
if __name__=='__main__':
    P=build(); print('slots',len(P.sl),'last',34+len(P.sl)); P2=[build(m,(3,-0)) for m in MODES[:1]]
    import stable_num_v1 as SN; mp=SN.mp; b0=None
    def slots(P):
        s=SN.s; w3=SN.w3; al=[(1+s*s)/s,mp.sqrt((1+s*s)*(1+s*s*w3))/s,mp.sqrt((1+s*s)*(1+s*s*mp.conj(w3)))/s]; N=dict(r2=SN.r2,r3=SN.r3,s=s,a2=SN.a2,e=SN.e,f=SN.f,r12=0,r13=0,r23=0,al0=al[0],al1=al[1],al2=al[2],zt1=w3,zt2=mp.conj(w3),t=s**3,k=SN.k,omk=1-SN.k,r1=0,ir3=1/SN.r3,a3=SN.a3,a22=SN.a2**2,a32=SN.a3**2,e2=SN.e**2,f2=SN.f**2,e3=SN.e**3,f3=SN.f**3,x2=SN.x2,x3=SN.x3,ie2=0,if2=0,y2=SN.y2,y3=SN.y3,d12=SN.d12,d13=SN.d13,d23=SN.d23); V={P.ix[n]:N[n] for n in D7.C0+D7.BASE}
        for i,(n,t) in enumerate(P.sl): V[35+i]=1/V[t[1]] if t[0]=='rcp' else SN.ev(t,V)
        return V
    ref=slots(D7.build((12,'r13',2,1))); rf=[{n:ref[i] for n,i in r[2].items()} for r in rows(D7.build((12,'r13',2,1)))]; hr=ref[D7.build((12,'r13',2,1)).ix['H']]; bad=0
    for m in MODES:
        for ks in ((0,0),(2,3)):
            P=build(m,ks); assert [n for n,_ in P.sl]==[n for n,_ in build().sl]; V=slots(P); th=V[P.ix['th']]; h=V[P.ix['H']]/hr
            for r,q in zip(rows(P),rf):
                w={'X1':h,'X2':h,'K2':th*h*h,'K1':th*h*h,'H0':th*h*h,'H1':th*h*h,'a3':1}
                for n,i in r[2].items():
                    if abs(V[i]/(q[n]*w[n])-1)>1e-40: bad+=1
    print('modes',len(MODES),'x 2 scales; letters that differ from v7 up to the scale:',bad)
