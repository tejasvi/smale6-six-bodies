import sys,time,math,cmath
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from hoel_v1 import *
from gens_v1 import roots
def base(s,A,T,u0,ds,dA,dT,f=1.5,X0=4.0,mar=1.05):
    bx=(int((s-ds)*P40),int((s+ds)*P40),int((A-dA)*P40),int((A+dA)*P40),int((T-dT)*P40),int((T+dT)*P40)); pts=[]
    for i in (-1,0,1):
        for j in (-1,0,1):
            for k in (-1,0,1): pts.append(min(roots(s+k*ds,A+i*dA,T+j*dT),key=lambda v:abs(v-u0)))
    c=complex((max(p.real for p in pts)+min(p.real for p in pts))/2,(max(p.imag for p in pts)+min(p.imag for p in pts))/2); r=max(abs(p-c) for p in pts)*mar+1e-6
    b=Base(bx,(round(c.real*P40),round(c.imag*P40),int(r*P40))); m1=(s+ds)**2; a=abs(c*c); nu=abs(cen(b.B.nu)); nn=max(nu,abs(cen(b.B2.nu))); e0=max(.1*(a/.577)**(1/3),min(EM,f*(2.6*nn)**(1/3)),(1.5*nn)**(1/3)); b.radii(int(e0*P40),int(X0*65536)<<24); return b,c,r,e0
EM=.785
PTS={'248c':(.2575,-.1825,.0078,-.0745-3.7973j,-.4358-2.2989j),'211m':(.2480,-.155,.0117,-.0681+3.9428j,2.2870-.8492j),'248m':(.2541,-1.05985,.0303,-.0865+4.1139j,.083-4.12j)}
if __name__=='__main__':
    for n,(s,A,T,u0,x0) in PTS.items():
        rr=roots(s,A,T); print(n,'roots',[complex(round(v.real,4),round(v.imag,4)) for v in rr])
        for d in (.0005,.002):
            b,c,r,e0=base(s,A,T,u0,d,d,d); print('  d',d,'u',c,'r %.4f'%r,'ok',b.ok,'pre',b.kok,b.B.ok,b.B2.ok,'e0 %.3f'%e0,'l0 %.3f'%(b.l0/P40),'nu %.4f ~%.4f nu2 %.4f'%(abs(cen(b.B.nu)),b.B.nu[2]/P40,abs(cen(b.B2.nu))),'a',cen(b.B.a),'~%.4f'%(b.B.a[2]/P40))
            W=mkMH(b)
            for h in (.004,.001):
                cx,cy,hh=round(x0.real*P40),round(x0.imag*P40),int(h*P40)>>8<<8
                for rm in (.05,):
                    for tok in (5,6):
                        try: o=hnode(b,W,cx,cy,hh,hh>>4,int(rm*P40),tok,hh); print('     square h',h,'tok',tok,'closed' if o else None,o and o[1],{k:v for k,v in STAT.items() if k[0]=='h'}); STAT.clear()
                        except Fail as e: print('     square h',h,'tok',tok,'FAIL',e,{k:v for k,v in STAT.items() if k[0]=='h'}); STAT.clear()
