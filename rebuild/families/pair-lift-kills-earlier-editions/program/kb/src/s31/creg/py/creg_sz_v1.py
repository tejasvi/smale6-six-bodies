""
import creg_phi_v3 as P3
from creg_phi_v1 import X, w
NX=5
class LP:
    def __init__(s,ix,start): s.sl=[]; s.ix=dict(ix); s.st=start; s.V={n:X(('v',i)) for n,i in s.ix.items()}
    def let(s,name,ex):
        assert name not in s.ix,name
        k=s.st+len(s.sl); s.sl.append((name,ex.t)); s.ix[name]=k; s.V[name]=X(('v',k)); return s.V[name]
def build(js=(1,2)):
    B=P3.build(); ix={n:(k+NX if k>=9 else k) for n,k in B.ix.items()}; ix.update(al0=9,al1=10,al2r=11,z1=12,z2r=13); P=LP(ix,146+NX); L=P.let; g=P.V.__getitem__
    rh,iL,mh,Yp,r2c,r3c,dy12,dy13,A2,A3,X2,a3,W1,kh,wz,rh2,ML,Lh,P12,P13,op,Lr,k,QK,N3=[g(n) for n in 'rh iL mh Yp r2c r3c dy12 dy13 A2 A3 X2 a3 W1 kh w rh2 ML Lh P12 P13 op Lr k QK N3'.split()]
    m1=L('m1',(rh*(rh*rh))*iL); m5=L('m5',mh*iL); m5Y=L('m5Y',m5*(Yp-1)); Yb=L('Yb',m1*(Yp+(r2c*(Yp-dy12)+r3c*(Yp-dy13)))); s3=L('s3',r2c*A2+r3c*A3); Pc=L('P3c',m1*(1+s3)); Mc=L('M3c',m1*(1-s3))
    f3=L('f3s',X2*(Yp-dy12)+(r3c*a3)*(Yp-dy13)); r=L('r',op-1); FY5=L('FY5',m5*(m1*(Yp+f3)-(r*k)*(m1*(Yp-f3)))); PP=L('PP',m5Y+Yb); PU=L('PU',PP*(m1*(1+(X2+r3c*a3)))); s01=L('s01',1+(r2c+r3c))
    Lz=L('Lzk',m1*((s01*W1)*kh-(wz*rh2)*(s01*ML+(2*Lh)*(r2c*P12+r3c*P13)))); Nk=L('Nk',((3*Lr)*m1)*(wz*wz)); kh2=L('kh2',kh*kh); m52=L('m52',m5*m5)
    for j in js:
        a=g({0:'al0',1:'al1',2:'al2r'}[j]); z=g({1:'z1',2:'z2r'}[j]) if j else None; n=lambda s: '%s_%d'%(s,j)
        Om=L(n('Om'),1-(r*r)*z if j else 1-r*r); FS=L(n('FS'),Pc-((r*z)*k)*Mc if j else Pc-(r*k)*Mc); al2=L(n('al2'),a*a); al3=L(n('a3'),al2*a); D=L(n('D'),Nk*al2); D2=L(n('D2'),D*D)
        bs=L(n('bs'),(Om*Yb)*QK+(((3*Om)*Lz)*kh-((3*op)*FS)*kh2)); Omm=L(n('Omm'),(Om*m5)*N3); pre=L(n('pre'),((3*al2)*D2)*m5); L(n('VP'),pre*PU); L(n('VF'),pre*FY5); hh=L(n('hh'),(3*al2)*kh2); L(n('H0'),hh*PU); L(n('H1'),hh*FY5)
        mf=L(n('mf'),((3*m52)*FS)*al3); L(n('J'),mf*D2); L(n('K1'),mf*kh2); L(n('X2'),D*m5)
        for sg,t in ((1,'p'),(-1,'m')):
            q=lambda s: '%s_%d%s'%(s,j,t); OF=L(q('OF'),Om*((PP-al3*m5Y) if sg==1 else (PP+al3*m5Y))); G3=L(q('G3'),Omm*((1-al3) if sg==1 else (1+al3))+bs); L(q('X1'),OF*kh); L(q('V0'),G3*(OF*OF)); L(q('K2'),m52*G3)
    return P
def rows(P,js=(1,2)):
    """label rows: list of (j, sg, {name: (slot, sign)})"""
    out=[]
    for j in js:
        for sg,t in ((1,'p'),(-1,'m')): out.append((j,sg,dict(X1=(P.ix['X1_%d%s'%(j,t)],1),X2=(P.ix['X2_%d'%j],1),V0=(P.ix['V0_%d%s'%(j,t)],1),VP=(P.ix['VP_%d'%j],1),VF=(P.ix['VF_%d'%j],1),J=(P.ix['J_%d'%j],sg),K2=(P.ix['K2_%d%s'%(j,t)],1),K1=(P.ix['K1_%d'%j],sg),H0=(P.ix['H0_%d'%j],1),H1=(P.ix['H1_%d'%j],1),a3=(P.ix['a3_%d'%j],sg),m5=(P.ix['m5'],1),op=(P.ix['op'],1))))
    return out
if __name__=='__main__':
    P=build(); c=lambda t: 0 if t[0] in 'vc' or t[0]=='rcp' else sum(c(x) for x in t[1:])+(1 if t[0]=='*' and 'c' not in (t[1][0],t[2][0]) else 0)
    print('letters',len(P.sl),'last slot',P.st+len(P.sl)-1,'products',sum(c(t) for n,t in P.sl)); print({n:k for n,k in P.ix.items() if k>=151})
