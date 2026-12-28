import sys,cmath,math,itertools,time
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import twin_v2 as tw
from twin_v2 import *
from fractions import Fraction as F
import gen_prod_v1 as G
def roots(s,A,T):
    m1=s*s; q2,q3=A-1-A*m1,m1*A-A-1; Q2,Q3=3*q2+3*m1*q2*q2+m1*m1*q2**3,3*q3+3*m1*q3*q3+m1*m1*q3**3; P2,P3=-2*(1+1j)*T+m1*T*T,-2*(1-1j)*T+m1*T*T; p=3*A+1j*T
    W=.5j*p+m1*(2j*(-6*A+3*(q2*q2-q3*q3)+m1*(q2**3-q3**3))+2*T*T+Q2*P2+Q3*P3)*.125; om=1-m1; m2=om*(1+A*m1)*.5; Tp=1+1j-m1*T; t2=Tp*Tp
    c=[m1*m2*t2,2*m2*m2*t2,m1*m1*t2+W,2*m1*m2*t2,m2*m2*t2]; c=[v/c[4] for v in c]; z=[(0.4+0.9j)**k*1.3 for k in range(4)]
    for _ in range(400):
        for i in range(4):
            q=1
            for j in range(4):
                if j!=i: q*=z[i]-z[j]
            z[i]-=(c[0]+z[i]*(c[1]+z[i]*(c[2]+z[i]*(c[3]+z[i]))))/q
    return z
def disc(box,u0):
    A0,A1,T0,T1,s0,s1=[float(v) for v in box]; pts=[]
    for a in (A0,(A0+A1)/2,A1):
        for t in (T0,(T0+T1)/2,T1):
            for s in (s0,(s0+s1)/2,s1): pts.append(min(roots(max(s,1e-6),a,t),key=lambda v:abs(v-u0)))
    c=(max(v.real for v in pts)+min(v.real for v in pts))/2+1j*(max(v.imag for v in pts)+min(v.imag for v in pts))/2; r=max(abs(v-c) for v in pts); return c,r*1.03+1e-5
if __name__=='__main__':
    A,T=-.62,1.284; r0=sorted(roots(1e-3,A,T),key=abs)
    print('roots at s=0',[complex(round(v.real,4),round(v.imag,4)) for v in r0])
    for s0,s1 in ((F(1,128),F(3,256)),(F(1,64),F(5,256)),(F(1,32),F(9,256)),(F(1,16),F(17,256)),(F(1,8),F(33,256))):
        for w in (F(1,64),F(1,128)):
            box=(F(-5,8)-w/3,F(-5,8)+w/3,F(41,32)-w,F(41,32)+w,s0,s1); rr=sorted(roots(float(s0+s1)/2,-.625,41/32),key=abs)
            for k,u0 in enumerate(rr):
                c,r=disc(box,u0); u=(round(c.real*P40),round(c.imag*P40),int(r*P40)); bx=(G.flo(s0),G.cei(s1),G.flo(box[0]),G.cei(box[1]),G.flo(box[2]),G.cei(box[3])); m1=float(s1)**2; a=c*c; e0=max(.1,(2.6*2*m1*abs(a)/abs(1+2*m1*a))**(1/3)); t=time.time()
                best,why=G.close(bx,u,e0,4.0)
                print('s',s0,s1,'w',w,'root',k,'u %.3f%+.3fi r %.4f'%(c.real,c.imag,r),'e0 %.3f'%e0,'nodes' if best else 'FAIL',best[0] if best else why,best[-1] if best else '','%.1f s'%(time.time()-t),flush=True)
