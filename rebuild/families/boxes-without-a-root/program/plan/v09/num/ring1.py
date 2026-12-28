import sys,time
from fractions import Fraction as Fr
sys.path
from hpt1 import roots
from joint_v4 import *
N='x'
rows={r.split('\t')[0]:r.rstrip('\n').split('\t') for r in open(N+'RING_SUBBOX_FIELDS_208_v1.tsv')}; nt=[l.split()[0] for l in open(N+'RING_NO_TREE_v1.txt') if l.strip()]
fl=lambda q: math.floor(Fr(q)*P40); ce=lambda q: math.ceil(Fr(q)*P40)
def u3of(s,A,T,u2): e=s*s; tp=1-e*T+1j; tm=1-e*T-1j; m2=(1-e)*(1+e*A); m3=(1-e)*(1-e*A); return -(2*e*tp+m2*tp*u2)/(m3*tm)
def boxof(r): return (fl(r[2]),ce(r[3]),fl(r[4]),ce(r[5]),fl(r[6]),ce(r[7]))
def rootdisc(bx,near,fac=2.0):
    P=[]
    for i in (0,.5,1):
        for j in (0,.5,1):
            for k in (0,.5,1): s,A,T=[(bx[2*q]*(1-f)+bx[2*q+1]*f)/P40 for q,f in enumerate((i,j,k))]; P.append(min(roots(max(s,1e-9),A,T),key=lambda v:abs(v-near)))
    c=complex((max(p.real for p in P)+min(p.real for p in P))/2,(max(p.imag for p in P)+min(p.imag for p in P))/2); r=max(abs(p-c) for p in P); return c,r
if __name__=='__main__':
    lo_,hi_=int(sys.argv[1]),int(sys.argv[2]); bes=[float(v) for v in (sys.argv[3] if len(sys.argv)>3 else '.5').split(',')]; lim=int(sys.argv[4]) if len(sys.argv)>4 else 60000
    for nm in nt[lo_:hi_]:
        r=rows[nm]; bx=boxof(r); s,A,T=[(bx[2*q]+bx[2*q+1])/2/P40 for q in range(3)]; c3=complex(float(Fr(r[11])),float(Fr(r[12]))); rr=[v for v in roots(s,A,T) if abs(v)>1e-3]; u0=min(rr,key=lambda v:abs(u3of(s,A,T,v)-c3)); c,rad=rootdisc(bx,u0); U=(round(c.real*P40),round(c.imag*P40),int(2.0*rad*P40)); nw=FR.nw(FR.mkCo(bx),U)
        others=min(abs(v-u0) for v in rr if v!=u0)
        for be in bes:
            try: tt=AF.atab(bx,U)
            except NoTab as e: print(nm,'no table',e,'spread %.4f'%rad,'next root %.3f'%others); continue
            nu=abs(cen(tt.B.nu)); nu2=abs(cen(tt.B2.nu)); a=abs(cen(tt.B.a)); e0=max(.1*(a/.577)**(1/3),1.5*(2.6*max(nu,nu2))**(1/3)); e0=min(e0,.78); X0=max(1.5,min(3.0,2.2*math.sqrt(max(a,.3)))); X0=round(X0*8)/8; t=time.time(); o,w=cell4(bx,U,e0,X0,.3,be,lim)
            print(nm,'s %.4f A %.3f T %.3f u %.3f%+.3fi'%(s,A,T,c.real,c.imag),'spread %.4f'%rad,'newton %.4f'%(nw[0][2]/P40 if nw else -1),'affine %.4f'%(tt.u[2]/P40),'ra %.3f'%(tt.B.a[2]/P40/a),'nu %.4f'%nu,'e0 %.3f X0 %.2f be %.2f'%(e0,X0,be),{k:v for k,v in o.items() if k.endswith('c') or k in('nodes','bases')} if o else w,'%.0f s'%(time.time()-t),flush=True)
