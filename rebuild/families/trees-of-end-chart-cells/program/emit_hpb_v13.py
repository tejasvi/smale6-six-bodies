import os as os_; HERE_ = os_.path.dirname(os_.path.abspath(__file__))
import sys, json, os
sys.path[:0]=[HERE_]; import endlib_hpb_v3 as L
PCH=('Cor0P','CormP','WIIpP','WIImP','WIpP','WImP')
for k_ in PCH: L.NEXP[k_]=0 if k_[:3]=='Cor' else 2 if k_[:3]=='WII' else 3; L.VER[k_]='v1'
for k_ in ('CorF','CorG','CorB','CorC'): L.NEXP[k_]=1; L.VER[k_]='v1'
import numpy as np
from fractions import Fraction as Q
from emit_lean_v3 import pairs_lean
import fgrrb1_tree_glue_v2_copy as GL
def pts_r(r,ts,k,m,fr):

    seen=set()
    for f in fr:
        X=[0,0,0]; X[k]=m
        for j,(x,y),g in zip(ts,r,f): X[j]=min(y-1,max(x+1,x+((y-x)*g//1024 if g>=0 else (y-x)>>-g))) if y-x>1 else x
        X=tuple(X)
        if X not in seen: seen.add(X); yield X
FINE=[(a,b) for a in (-10,-13,-17,-22,-30,-50,-63) for b in (-10,-13,-17,-22,-30,-50,-63)]+[(512,b) for b in (-13,-20,-30,-63)]+[(b,512) for b in (-13,-20,-30,-63)]
FINE+=[(g_,b) for g_ in (16,32,64,128,192,256,384) for b in (-13,-17,-20,-22,-26,-30,-40)]+[(b,g_) for g_ in (64,128,256) for b in (-13,-17,-20,-22,-26,-30,-40)] if sys.argv[2][-1:]=='P' else []
GL.pts=pts_r; GL.DENSE=GL.DENSE+FINE
T,Z,PF,NC,SUB,SD,LST=sys.argv[1:8]; S3=Z[0] in 'SG'; G4=Z[0]=='G'; L.N1={}
if G4:
    import gen2_v1 as GEN; L.NEXP[Z]=3; L.N0[Z]=GEN.mod(Z).E; L.VER[Z]='v1'; L.N1[Z]=GEN.mod(Z).D
elif S3:
    import scaled_v1 as SCM
    for k_ in SCM.CLS: L.NEXP['S'+k_]=3; L.N0['S'+k_]=1; L.VER['S'+k_]='v1'; L.N1['S'+k_]=SCM.mod(k_).D
r4=lambda g: g if not g or len(g)==4 else [g[0],g[1],1,g[2]]
NC=int(NC); SUB=int(SUB); E=2**64; K=L.kernel(Z);
def loadT(T):
    import glob
    fs=[]
    for t in T.split(','): fs+=sorted(x for x in glob.glob(t+'/*.jsonl') if not os.path.basename(x).startswith('in_')) if os.path.isdir(t) else [t]
    D=None
    for f in fs:
        for l in open(f):
            if not l.strip(): continue
            r=json.loads(l)
            if r.get('fail'): print('open boxes in',f,len(r['fail']),'cells',len(r['cells']),flush=True); r['fail']=[]
            if not r['cells'] and D is not None: continue
            if D is None: D=r
            else: D['cells']+=r['cells']
    q=2**30; key=set(); C_=[]
    for c in D['cells']:
        lo=[Q(a)-Q(b) for a,b in zip(c[0],c[1])]; hi=[Q(a)+Q(b) for a,b in zip(c[0],c[1])]
        if any((v*2**62).denominator!=1 for v in lo+hi): lo=[Q((v*q).__floor__(),q) for v in lo]; hi=[Q((v*q).__ceil__(),q) for v in hi]; c=[[str((a+b)/2) for a,b in zip(lo,hi)],[str((b-a)/2) for a,b in zip(lo,hi)]]+list(c[2:])
        k=(tuple(c[0]),tuple(c[1]))
        if k not in key: key.add(k); C_.append(c)
    D['cells']=C_; print('files',len(fs),'cells',len(C_),flush=True); return D
INST=os.environ.get('INST',''); NUM=None
if INST:
    import re as re_
    t_=re_.search(r'def r%s : NR := ⟨(\w+), ([\d, ]+)⟩'%('m' if Z.rstrip('P') in ('Corm','WIIm','WIm') else 'p'),open(SD+'/../'+INST.replace('.','/')+'.lean').read()); NUM=[int(t_.group(1)=='true')]+[int(v) for v in t_.group(2).split(',')]
ZP=Z in PCH
if ZP: u_=re_.search(r'def t%s : PR := ⟨r[pm], (\d+), (\d+)⟩'%('m' if Z.rstrip('P') in ('Corm','WIIm','WIm') else 'p'),open(SD+'/../'+INST.replace('.','/')+'.lean').read()); SA_,SB_=int(u_.group(1)),int(u_.group(2))
PX_=INST+'.' if INST else ''; CN,IN,BN=PX_+'ch'+Z,PX_+'i'+Z,PX_+'b'+Z
d=loadT(T)
if os.environ.get('ROOT'):
    r6=[Q(a) for a in os.environ['ROOT'].split(',')]; d['root']['c']=[str((r6[2*j]+r6[2*j+1])/2) for j in range(3)]; d['root']['h']=[str((r6[2*j+1]-r6[2*j])/2) for j in range(3)]
    d['cells']=[c for c in d['cells'] if all(Q(c[0][j])-Q(c[1][j])<r6[2*j+1] and Q(c[0][j])+Q(c[1][j])>r6[2*j] for j in range(3))]; d['fail']=[]
if ZP:
    def keep_(c):
        lo=[max(0.,float(Q(a_)-Q(b_))) for a_,b_ in zip(c[0],c[1])]; hi=[float(Q(a_)+Q(b_)) for a_,b_ in zip(c[0],c[1])]; w=Z[:3]!='Cor'; nx=L.NEXP[Z]; t0=lo[1]**12*lo[0]; u=1.+1e-9
        e=lambda q:1-4*q**16
        return (t0*t0*(1 if w else lo[2])<=u*NUM[4]/NUM[5] and NUM[6]*t0**7*(lo[2]**nx if w else 1)<=u and (not NUM[0] or lo[0]**2*(1 if w else lo[2])<=u*NUM[7]/NUM[8]) and SB_**7*lo[0]**14*(lo[2]**(2*nx) if w else 1)<=u*SA_**7
                and e(lo[1])>=(NUM[1]/NUM[3])**2-1e-9 and e(hi[1])<=(NUM[2]/NUM[3])**2+1e-9)
    n_=len(d['cells']); d['cells']=[c for c in d['cells'] if keep_(c)]; print('cells that meet the region',len(d['cells']),'of',n_,flush=True)
if NUM and NUM[0] and not ZP:
    def keep_(c):
        lo=[max(0.,float(Q(a_)-Q(b_))) for a_,b_ in zip(c[0],c[1])]; w=Z!='Corm'; nx=2 if Z=='WIIm' else 3; D_=lo[0]**2*(1 if w else lo[2]); p3=((1-lo[1]**2)/4)**1.5
        return D_<=1.00001*min(NUM[7]/NUM[8]*p3,NUM[4]/NUM[5]) and NUM[6]*lo[0]**7*(lo[2]**nx if w else 1)<=1.00001
    n_=len(d['cells']); d['cells']=[c for c in d['cells'] if keep_(c)]; print('cells that meet the region',len(d['cells']),'of',n_,flush=True)
assert not d['fail']
ms=L.MS; KILL=os.environ.get('KILL','hold'); KT=[]; FACS=(4.,2.,1.3,1.7) if os.environ.get('WIDE') else (1.3,1.7)
NOS=PCH+('CorF','CorG','CorB','CorC','Cor0','Corm','WIIp','WIIm','WIp','WIm','Q4','R1','I1','I2','A','Ax','B','Ik','Jk','Ak','Xk')+((Z,) if S3 else ()); il=lambda v:'['+', '.join('(%d)'%a for a in v)+']'; tr=lambda a:'(%d, %d, %d)'%tuple(a)
C=[];B=[];cells=[]
def add(c,r=None,A=None,kt=None):
    p0=[Q(a) for a in c[0]]; H=[Q(a) for a in c[1]]
    if r is None: r=L.cert(K,c,BF[0],False); A=L.Aff(r,c)
    c0=[a*E for a in p0]; h0=[a*E for a in H]; assert all(a.denominator==1 for a in c0+h0); c0=[int(a) for a in c0]; h0=[int(a) for a in h0]
    for b in range(3):
        q={tuple(t):v for t,v in r['pcs'][b]}; e=tuple(int(j==b) for j in range(3)); assert q.get(e)==h0[b] and q.get((0,0,0),0)==c0[b],(q,c0[b],h0[b])
    assert r['LR']==8 and r['LM']==6 and r['DC']==6 and r['DY']==3
    if Z not in NOS: assert A.side, 'side test fails'
    q=None
    assert kt or KILL=='none' or len(cells)>=n0c,('no kill',q); KT.append(kt)
    cells.append((c,r,A)); C.append((c0,h0,A.cen,A.rad)); B.append((tuple(a-b for a,b in zip(c0,h0)),tuple(a+b for a,b in zip(c0,h0))))
import multiprocessing as mp
if G4: import killsel4_v1 as KS
elif S3: import killsel3_v1 as KS
else: import khpb_v1 as KS
from khpb_v1 import load,nw
RW=GEN.mod(Z) if G4 else SCM.mod(Z[1:]) if S3 else load(Z); ST=lambda: dict(real=0)
def holdn(A,c):

    n=[sum(sum(abs(float(v)) for v in A.cen[j][z])+float(A.rad[10*z+j]) for z in (0,1))/2.0**64 for j in range(10)]
    if ZP:
        s2=float(Q(c[0][0])+Q(c[1][0]))**2; q=float(Q(c[0][1])+Q(c[1][1])); k2=q**8*(1+s2*n[4]); k3=k2+q**10*s2*n[5]; l2=k2+q**34*s2*n[6]; l3=k3+q**50*s2*n[7]; r=max(k2,k3,l2,l3)**2; w9=q**18*s2*n[8]
        return min(1-r,1-q**100*s2**3*n[3],1-w9/NUM[6],(8*(1-r)-w9)/8)
    a=float(Q(c[0][0])+Q(c[1][0]))**2; p2=n[9]+a*n[4]; p3=p2+a*n[5]; q2=p2+a*n[6]; q3=p3+a*n[7]; r=max(p2,p3,q2,q3)**2
    return min(1-r,1-a**3*n[3],1-a*n[8]/(NUM[6] if NUM else 107000 if Z in ('CorB','CorC') else 2187),(8*(1-r)-a*n[8])/8)
FL0=np.array(L.FL,float)
def one(c):

    par=sum(int((Q(p_)/(2*Q(h_))).__floor__()) for p_,h_ in zip(c[0],c[1]))%2
    r=None
    for fl_ in (1.,1e-2,1e-4,0.):
        L.FL=FL0*fl_
        try: r=L.cert(K,c,(8.,5.,3.,2.,1.3,1.7) if par else FACS); break
        except AssertionError: pass
    L.FL=FL0
    if r is None: return None,-99.
    A=L.Aff(r,c)
    if Z not in NOS and not A.side: return None,-50.
    if KILL in ('re','im'):
        ok=all(all(v==0 for v in A.cen[j][0 if (KILL=='im' and j<3) else 1]) for j in range(10))
        return ((r,A,'realQ_of_sym%s %s %s L o (by decide +kernel)'%('P' if ZP else '',IN,'true' if KILL=='im' else 'false'),'real'),0.) if ok else (None,-9.)
    if KILL=='none': return (r,A,'','none'),0.
    if KILL=='hold':
        g=holdn(A,c); return ((r,A,'%s %s %s L o (by decide +kernel)'%('triHold_P' if ZP else 'triHold_cellG' if INST or Z in ('CorB','CorC') else 'triHold_cell',IN,BN),'hold'),g) if g>1e-6 else (None,g)
    k,R=KS.pick(Z,r,A,c)
    if k is None: return None,(R[0] if R else -9.)
    return (r,A,KS.text(Z,k,R),k),9.
def kids(c,k):
    p=[Q(a) for a in c[0]]; h=[Q(a) for a in c[1]]; o=[]; h2=list(h); h2[k]=h[k]/2
    for sg in (-1,1):
        q=list(p); q[k]=p[k]+sg*h2[k]; x=np.array([complex(*a) for a in c[2]])
        for i in range(1,13): x,e=nw(RW,x,[float(p[j]+(q[j]-p[j])*i/12) for j in range(3)])
        o.append([[str(a) for a in q],[str(a) for a in h2],[[float(z.real),float(z.imag)] for z in x],0.,[6,3,8,6]])
    return o
WF=int(dict(z_.split('=') for z_ in os.environ.get('WFZ','').split(';') if z_).get(d['root']['grp'].split('_')[0],0))
def work(c,dep=0,cnt=(0,0,0)):
    a,w=one(c)
    if a: return [(c,)+a]
    assert dep<int(os.environ.get('DEPM','14')),('too deep',c[0],c[1],w); best=None
    for k in ([2] if dep<WF else range(3) if dep<4+WF else [min(range(3),key=lambda j:cnt[j])]):
        o=kids(c,k); v=[one(q) for q in o]; ir=[inr(q) for q in o]; g=(sum(1 for z,i in zip(v,ir) if z[0] or not i),min([z[1] for z,i in zip(v,ir) if i] or [9.]))
        if best is None or g>best[0]: best=(g,o,v,k)
    out=[]
    for q,v in zip(best[1],best[2]):
        if not inr(q): continue
        out+=[(q,)+v[0]] if v[0] else work(q,dep+1,tuple(a+(j==best[3]) for j,a in enumerate(cnt)))
    return out
RG0=None; lo3=lambda c:[max(Q(0),Q(a)-Q(b)) for a,b in zip(c[0],c[1])]; RB=[(Q(a),Q(b)) for a,b in zip(os.environ['ROOT'].split(',')[0::2],os.environ['ROOT'].split(',')[1::2])] if os.environ.get('ROOT') else None; inr=lambda c:(not RG0 or RG0[0]*lo3(c)[0]**RG0[1]*lo3(c)[1]**RG0[2]*lo3(c)[2]**RG0[3]<=1) and (not RB or all(Q(a)-Q(b)<h and Q(a)+Q(b)>l for a,b,(l,h) in zip(c[0],c[1],RB)))
NP=int(os.environ.get('NP','1')); nin=len(d['cells'])
if NP>1:
    with mp.get_context('fork').Pool(NP) as po: res=po.map(work,d['cells'],chunksize=1)
else: res=[work(c) for c in d['cells']]
PRE=[q for r in res for q in r]; n0c=len(PRE)
for q in PRE: add(*q[:4]); KS.stat[q[4]]=KS.stat.get(q[4],0)+1
MA=np.array(ms); fm={}; memo={}
mkf=lambda c0,h0,cc,rr:(np.array([float(v) for v in c0]),np.array([float(v) for v in h0]),np.array([[[float(z) for z in s] for s in p] for p in cc]),np.array([[float(rr[10*z+j]) for z in (0,1)] for j in range(10)]))
FC=[mkf(*q) for q in C]
def ev(i,X):
    if (i,X) not in memo:
        q=[Q(X[k]-C[i][0][k],C[i][1][k]) for k in range(3)]; pw=[[q[k]**e for e in range(7)] for k in range(3)]; mo=[pw[0][m[0]]*pw[1][m[1]]*pw[2][m[2]] for m in ms]; memo[i,X]=[[sum(a*b for a,b in zip(s,mo)) for s in C[i][2][j]] for j in range(10)]
    return memo[i,X]
def sub(a,c,X):
    A,D=ev(a,X),ev(c,X); return max((abs(D[j][z]-A[j][z])+C[c][3][10*z+j])/Q(C[a][3][10*z+j]) for j in range(10) for z in (0,1))
def evf(i,X):
    if (i,X) not in fm:
        q=(np.array([float(v) for v in X])-FC[i][0])/FC[i][1]; fm[i,X]=FC[i][2]@(q[0]**MA[:,0]*q[1]**MA[:,1]*q[2]**MA[:,2])
    return fm[i,X]
def ftest(a,c,X):
    if a==c: return True,0
    dd=np.abs(evf(a,X)-evf(c,X)); w=min(np.max((dd+FC[c][3])/FC[a][3]),np.max((dd+FC[a][3])/FC[c][3])); return bool(w<=.9999),float(w)
def test(a,c,X):
    if a==c: return True,0
    w=min(sub(a,c,X),sub(c,a,X)); return w<=1,float(w)
REG=RG0
NX_=L.NEXP[Z]; T1=(41,256) if Z in ('WIIm','WIm') else (3,8)
if ZP:
    ng_,ec_,ea_,eb_,da_,db_,Mm_,ka_,kb_=NUM; COR=Z[:3]=='Cor'
    outQ=lambda lo,hi: 4*hi**16*eb_**2+ea_**2*E**16<eb_**2*E**16 or eb_**2*E**16<4*lo**16*eb_**2+ec_**2*E**16
    rgQ=lambda x: eb_**2*E**16<=4*x**16*eb_**2+ea_**2*E**16 and 4*x**16*eb_**2+ec_**2*E**16<=eb_**2*E**16
    if COR:
        def outb(lo,hi): t0=lo[1]**12*lo[0]; return Mm_*t0**7>E**91 or db_*t0**2*lo[2]>da_*E**27 or (ng_ and kb_*lo[0]**2*lo[2]>ka_*E**3) or SB_**7*lo[0]**14>SA_**7*E**14 or outQ(lo[1],hi[1])
        def ptok(X): t0=X[1]**12*X[0]; return X[0]>=1 and X[1]>=1 and rgQ(X[1]) and 0<=X[2]<=E and Mm_*t0**7<=E**91 and db_*t0**2*X[2]<=da_*E**27 and (not ng_ or kb_*X[0]**2*X[2]<=ka_*E**3) and SB_**7*X[0]**14<=SA_**7*E**14
    else:
        def outb(lo,hi): t0=lo[1]**12*lo[0]; return Mm_*t0**7*lo[2]**NX_>E**(91+NX_) or db_*t0**2>da_*E**26 or (ng_ and kb_*lo[0]**2>ka_*E**2) or SB_**7*lo[0]**14*lo[2]**(2*NX_)>SA_**7*E**(14+2*NX_) or outQ(lo[1],hi[1])
        def ptok(X): t0=X[1]**12*X[0]; return X[0]>=1 and X[1]>=1 and rgQ(X[1]) and 1<=X[2]<=E and Mm_*t0**7*X[2]**NX_<=E**(91+NX_) and db_*t0**2<=da_*E**26 and (not ng_ or kb_*X[0]**2<=ka_*E**2) and SB_**7*X[0]**14*X[2]**(2*NX_)<=SA_**7*E**(14+2*NX_)
elif NUM:
    ng_,ec_,ea_,eb_,da_,db_,Mm_,ka_,kb_=NUM; COR=Z in ('Cor0','Corm')
    cT=lambda x1,dd: not ng_ or 64*kb_**2*dd**2<=ka_**2*max(0,E**2-x1**2)**3
    if COR:
        def outb(lo,hi): return Mm_*lo[0]**7>E**7 or db_*lo[0]**2*lo[2]>da_*E**3 or eb_*lo[1]>ea_*E or not cT(lo[1],lo[0]**2*lo[2])
        def ptok(X): return X[0]>=1 and ec_*E<=eb_*X[1]<=ea_*E and 0<=X[2]<=E and Mm_*X[0]**7<=E**7 and db_*X[0]**2*X[2]<=da_*E**3 and cT(X[1],X[0]**2*X[2])
    else:
        def outb(lo,hi): return Mm_*lo[0]**7*lo[2]**NX_>E**(7+NX_) or db_*lo[0]**2>da_*E**2 or eb_*lo[1]>ea_*E or not cT(lo[1],lo[0]**2*E)
        def ptok(X): return X[0]>=1 and ec_*E<=eb_*X[1]<=ea_*E and 1<=X[2]<=E and Mm_*X[0]**7*X[2]**NX_<=E**(7+NX_) and db_*X[0]**2<=da_*E**2 and cT(X[1],X[0]**2*E)
elif Z in ('CorB','CorC'):
    QB=96 if Z=='CorB' else 80
    def outb(lo,hi): return 107000*lo[0]**7>E**7
    def ptok(X): return X[0]>=1 and 107000*X[0]**7<=E**7 and E<=4*X[1] and 8*X[1]<=7*E and E<=16*X[2] and 64*X[2]<=QB*E
elif Z in ('CorF','CorG'):
    QF=32 if Z=='CorF' else 56
    def outb(lo,hi): return 3*lo[0]>E
    def ptok(X): return X[0]>=1 and 3*X[0]<=E and 4*X[1]<=E and E<=64*X[2]<=QF*E
elif Z in ('Cor0','Corm'):
    CC=9 if Z=='Cor0' else 40
    def outb(lo,hi): return CC*lo[0]**2*lo[2]>E**3
    def ptok(X): return X[0]>=1 and 3*X[0]<=E and 4*X[1]<=E and 0<=X[2]<=E and CC*X[0]**2*X[2]<=E**3
else:
    def outb(lo,hi): return 2187*lo[0]**7*lo[2]**NX_>E**(7+NX_)
    def ptok(X): return X[0]>=1 and T1[1]*X[0]<=T1[0]*E and 4*X[1]<=E and 1<=X[2]<=E and 2187*X[0]**7*X[2]**NX_<=E**(7+NX_)
rc=[Q(a) for a in d['root']['c']]; rh=[Q(a) for a in d['root']['h']]; LO=tuple(int((a-b)*E) for a,b in zip(rc,rh)); HI=tuple(int((a+b)*E) for a,b in zip(rc,rh)); n0=len(B)
BAN=set()
def ftest2(a,c,X): return (False,9.) if (a,c,X) in BAN or (c,a,X) in BAN else ftest(a,c,X)
class GLU(GL.Glue):
    def build(s,LO,HI):
        s.memo,s.open,s.holes={},[],[]; n,t=s._build(tuple(LO),tuple(HI),list(range(n0)),0); s._collect(t); return t
def exact_bad(G,t,lo,hi):

    if t[0] in ('leaf','out'): return []
    k,m=t[1],t[2]; o=exact_bad(G,t[-2],lo,GL.sub(hi,k,m))+exact_bad(G,t[-1],GL.sub(lo,k,m),hi)
    if t[0]=='cut':
        a,c=G.find(t[-2],t[4]),G.find(t[-1],t[4])
        if not test(a,c,t[4])[0]: o.append((a,c,t[4]))
    elif t[0]=='brg':
        for a in (G.find(t[-2],t[4]),G.find(t[-1],t[4])):
            if not test(t[3],a,t[4])[0]: o.append((t[3],a,t[4]))
    return o
REG=True; G=GLU(B,ftest2,outb if REG else None,ptok,btmax=int(os.environ.get('BTMAX','60'))); t=G.build(LO,HI); seen=set(); nbr=0
BF=[(1.3,1.7)]
def bridge(X,a,c):
    global nbr
    for sh,fc in [(8,(1.3,1.7)),(11,(1.3,1.7)),(14,(1.3,1.7)),(11,(64.,8.,2.)),(14,(1024.,128.,16.,4.)),(17,(4096.,512.,64.,8.)),(20,(65536.,4096.,512.,64.,8.)),(24,(65536.,4096.,512.,64.,8.)),(17,(1.3,1.7)),(20,(1.3,1.7))]:
        BF[0]=fc
        h=[max(1,min(C[a][1][k],C[c][1][k])>>sh) for k in range(3)]; h=[2**(v.bit_length()-1) for v in h]
        if any(X[k]-h[k]<1 for k in range(3)): continue
        v=evf(a,X)/2.0**64; c0=[str(Q(int(w),E)) for w in X]; h0=[str(Q(int(w),E)) for w in h]
        try: add([c0,h0,[[float(z[0]),float(z[1])] for z in v]])
        except AssertionError as ex_:
            if os.environ.get('DBG'): print('bridge',a,c,X,'sh',sh,'fc',fc,'no cell',str(ex_)[:80],flush=True)
            continue
        i=len(B)-1; FC.append(mkf(*C[i])); G.B.append(B[i]) if G.B is not B else None
        if ftest(i,a,X)[0] and ftest(i,c,X)[0]: nbr+=1; return i
        if os.environ.get('DBG'): print('bridge',a,c,X,'sh',sh,'fc',fc,'ratios',ftest(i,a,X),ftest(i,c,X),'rad',[float(v)/2**64 for v in C[i][3][:10]],flush=True)
        B.pop(); C.pop(); FC.pop(); cells.pop(); KT.pop(); fm.pop((i,X),None)
        if G.B is not B: G.B.pop()
    return None
for rnd in range(12):
    if not G.open:
        if G.holes: break
        bd=exact_bad(G,t,LO,HI)
        if not bd: break
        BAN.update(bd); print('exact test fails at',len(bd),'walls, built again',flush=True); nb=dict(G.bridges); G=GLU(B,ftest2,outb if REG else None,ptok,btmax=int(os.environ.get('BTMAX','60'))); G.bridges=nb; t=G.build(LO,HI); continue
    made=0
    for op in G.open:
        for X,a,c in op[-1]:
            X=tuple(X)
            if X in seen: continue
            seen.add(X)
            if max(a,c)>=len(C): continue
            if os.environ.get('DBG') and rnd>0: print('  again',op[:3],X,a,c,'known at the wall',[(Y,e) for Y,e in G.bridges.items() if Y[op[0]]==op[1]][:4],flush=True)
            z=bridge(X,a,c)
            if z is not None: G.bridges[X]=z; made+=1; break
    if os.environ.get('DBG'): print('round',rnd,'open',len(G.open),'made',made,'cells',len(B),'seen',len(seen),flush=True)
    if not made: break
    nb=dict(G.bridges); G=GLU(B,ftest2,outb if REG else None,ptok,btmax=int(os.environ.get('BTMAX','60'))); G.bridges=nb; t=G.build(LO,HI)
G.test=test; G.tc={}; ck=G.check(t,LO,HI); assert ck and not G.open and not G.holes,(ck,len(G.open),len(G.holes),[(o[:3],o[-1][:3]) for o in G.open[:2]])
def redir(t):

    if t[0] in ('leaf','out'): return t
    l,r=redir(t[-2]),redir(t[-1])
    if t[0]!='cut': return t[:-2]+(l,r)
    a,c=G.find(t[-2],t[4]),G.find(t[-1],t[4]); return ('cut',t[1],t[2],bool(sub(a,c,t[4])<=1),t[4],l,r)
t=redir(t); assert G.check(t,LO,HI)
T1U=any(k and k.startswith('T1|') for k in KT); HKU=any(k and k.startswith('HK|') for k in KT); PR='RealP' if KILL=='real' else ('C147TB.KQ2' if S3 else 'KQ2') if HKU else ('C147TB.KQ1' if S3 else 'KQ1') if T1U else 'TriHoldQ'
HB={'R2m':'HoldR3V1','R3':'HoldR3V1','R4m':'HoldR4mV1','I1':'HoldT4IV1','I2':'HoldT4IV1','A':'HoldT4ABV1','Ax':'HoldT4ABV1','B':'HoldT4ABV1','Ik':'HoldT4KV1','Jk':'HoldT4KV1','Ak':'HoldT4KV1','Xk':'HoldT4KV1'}.get(Z,'HoldR124V1')
PRQ='BGL3K.RealNK.RealQ' if KILL in ('re','im') else 'TriHoldQ' if KILL=='hold' else '(fun _ => True)'
def ktext(k): return [] if (not k and KILL in ('re','im','hold')) else ['theorem k : killedS %s %s L := %s'%(CN,PRQ,k if k else 'fun _ _ _ => True.intro'),'']
NS='C147T3' if S3 else 'C147TB'; cb='C147TB.' if S3 else ''; LT=os.environ.get('LIGHT')=='1'; import re as _re
hx=lambda t:_re.sub(r'(?<![\w.])\d{19,}',lambda m:'nat_lit 0x%x'%int(m.group(0)),t) if LT else t
mods=[]; hd=['set_option autoImplicit false','set_option maxRecDepth 1000000','set_option maxHeartbeats 0','']
for m in range(0,len(cells),NC):
    mod='%sc%02d'%(PF,m//NC); ks=[KT[i] for i in range(m,min(m+NC,len(cells))) if KT[i]]; O=(['import HPB.Cse%s_ok'%Z,'import PKLK.SideV1'] if LT else [])+(['import C147T3.Cell3V1','import C147T3.Chart%sV1'%Z,'import C147T3.Hold%sV1'%Z] if S3 else ['import '+INST if INST else 'import HPB.ChartsFBV1' if Z in ('CorB','CorC') else 'import HPB.ChartsFV1' if Z in ('CorF','CorG') else 'import HPB.HoldV1' if KILL=='hold' else 'import HPB.CellV1']+(['import C147TB.BoxRV1'] if REG else []))+(['import C147T3.Kill6V1'] if S3 and any('kill0' in k or 'killHK0' in k for k in ks) else [])+(['import C147T3.Dir%sV1'%Z] if any('tqe' in k for k in ks) else [])+(['import C147T3.T1PG4V1' if G4 else 'import C147T3.T1PS3V1'] if S3 and T1U else ['import C147TB.T1P%sV1'%('K' if Z[-1]=='k' else 'I' if Z[0]=='I' else 'AB')] if T1U else [])+[]+(['import C147TB.HoldTDKV1'] if (HKU and not S3) or any('tqd' in k for k in ks) else [])+(['import C147TB.HoldR1SV1'] if any('R1J' in k or 'R1S' in k for k in ks) else [])+(['import C147TB.HoldT4V1'] if Z[0]=='R' and any('tq' in k for k in ks) else [])+(['import C147TB.KillHKRV1'] if Z[0]=='R' and any(k.startswith('HK|') for k in ks) else [])+['']+hd+['/-! # HPBE.%s (c147bk1, generated by py/emit_end_v1.py from %s): cells of zero %s in the end chart %s -/'%(mod,os.path.basename(T),d['root']['grp'],Z),'','namespace HPBE.%s'%mod,'','open MixHoTM.V0 MixHoTM.Sem MixTM5 MixTMS MixTMKitsW192 PK2 JR4K.BIG JR4K.BIG.TG JR4K.BIG.PC %s NKTube NKTube.DC10 GBC127A1.TP'%NS,'']
    for i in range(m,min(m+NC,len(cells))):
        c,r,A=cells[i]; c0,h0=C[i][0],C[i][1]; sd='(fun _ _ _ _ => trivial)' if Z in NOS else '(side_Y D rfl (by decide +kernel) (by decide +kernel))'
        O+=(['open HPB',''] if i==m else [])+['/-! box %d: centre %s, half widths %s -/'%(i,' '.join(c[0]),' '.join(c[1])),'namespace C%d'%i,'','noncomputable def cenSt : List (List (ℕ × ℕ)) := ['+hx(',\n  '.join(pairs_lean(st) for st in r['cen_st']))+']','',
            'noncomputable def ySt : List (List (List (ℕ × ℕ))) := ['+hx(',\n  '.join('['+', '.join(pairs_lean(e) for e in row)+']' for row in r['Y_st']))+']','',
            'noncomputable def D : Cell := ⟨K8, 96, ts6, tsY, fun b => %s.getD b 0, fun b => %s.getD b 0, cenSt, [%s]⟩'%(il(c0),il(h0),', '.join(str(a) for a in r['radN'])),'',
            ('theorem chkF : PKL.Fast.rowRinF K8 K6 10 6 96 ts6 tsY D.pcs Cell.parSt [] D.cenSt ySt D.radN D.radN 10 HPB.Cse%s.prog2 HPB.Cse%s.out2 = true := by decide +kernel\n\ntheorem chk : rowChk HPB.Ch%s.body HPB.Ch%s.outB D ySt = true := C0DZL.rowChk_of_cse HPB.Cse%s.cse D ySt chkF'%((Z,)*5) if LT else 'theorem chk : rowChk Ch%s.body Ch%s.outB D ySt = true := by decide +kernel'%(Z,Z)),'',
            'noncomputable def L : Lf := ⟨D, ⟨%s, %s⟩⟩'%(tr(B[i][0]),tr(B[i][1])),'','theorem o : okS %s L := %s %s D _ ySt rfl rfl '%(CN,'okP_of_chk' if ZP else 'okI_of_chk',IN)+('(PKLK.hpcs_of K8 _ (by decide +kernel))' if LT else '(by decide +kernel)')+' Ch%s.hwf Ch%s.hout Ch%s.prog_ok Ch%s.out_len chk (by decide +kernel) (by decide +kernel) (by unfold lbox; decide +kernel) (by decide +kernel)'%((Z,)*4),'']+ktext(KT[i])+['end C%d'%i,'']
    open('%s/%s.lean'%(SD,mod),'w').write('\n'.join(O+['end HPBE.%s'%mod,''])); mods.append('HPBE.'+mod)
cm=lambda i:'HPBE.%sc%02d.C%d'%(PF,i//NC,i); N=L.NEXP[Z]; g='GFS %s'%CN; fl=os.path.basename(T)
Bt=lambda b:'true' if b else 'false'
def leaves(t): return 1 if t[0] in ('leaf','out') else leaves(t[-2])+leaves(t[-1])+(1 if t[0]=='brg' else 0)
def cellset(t): return set() if t[0]=='out' else {t[1]} if t[0]=='leaf' else cellset(t[-2])|cellset(t[-1])|({t[3]} if t[0]=='brg' else set())
subs=[]; nodes=[]
sb=lambda t,k,v:t[:k]+(v,)+t[k+1:]
def ref(x): return 'S%d.'%x[1] if x[0]=='sub' else ''
def part(t,lo,hi):
    if leaves(t)<=SUB: subs.append((t,lo,hi)); return ('sub',len(subs)-1)
    k,m=t[1],t[2]; l=part(t[-2],lo,sb(hi,k,m)); r=part(t[-1],sb(lo,k,m),hi); nodes.append((t,l,r,lo,hi)); return ('top',len(nodes)-1)
RT=part(t,LO,HI); files=[]; w=0
for i,s0 in enumerate(subs):
    n=leaves(s0[0])
    if files and w+n<=SUB: files[-1].append(i); w+=n
    else: files.append([i]); w=n
OP=['open MixTMKitsW192 PK2 JR4K.BIG JR4K.BIG.TG JR4K.BIG.PC HPB NKTube NKTube.DC10 GBC127A1.TP','']
def subtext(i):
    t0,lo,hi=subs[i]
    return ['namespace S%d'%i,'noncomputable def tree : BT Lf :=\n  '+G.lean(t0,lambda j:cm(j)+'.L'),'def root : Bx := ⟨%s, %s⟩'%(tr(lo),tr(hi)),'theorem chk_ok : chk (%s) tree root = true := by decide +kernel'%g,
     'theorem ok_all : OkT (%s) tree :=\n  %s'%(g,G.lean_ok(t0,lambda j:cm(j)+'.o')),'theorem k_all : AllZ (killedS %s %s) tree :=\n  %s'%(CN,PRQ,lk(t0)),'end S%d'%i,'']
def lk(t):
    if t[0]=='leaf': return cm(t[1])+'.k'
    if t[0]=='out': return 'True.intro'
    return '(And.intro %s %s)'%(lk(t[-2]),lk(t[-1]))
cells_of=lambda ts:sorted({j//NC for t0 in ts for j in cellset(t0)}); imp=lambda js:(['import C147T3.Cell3V1'] if S3 else ['import C147TB.BoxRV1'] if REG else [])+(['import C147T3.T1P3V1' if S3 else 'import C147TB.T1PGenV1'] if T1U else [])+(['import C147T3.Kill4V1' if S3 else 'import C147TB.KillHKV1'] if HKU else [])+['import HPBE.%sc%02d'%(PF,j) for j in js]; smods=[]
if len(files)>1:
    for f,ii in enumerate(files):
        mod='%ss%02d'%(PF,f); O=imp(cells_of([subs[i][0] for i in ii]))+['']+hd+['/-! # HPBE.%s (hpExt4b, generated by hpb/py/emit_hpb_v11.py): sub-trees %s of zero %s -/'%(mod,' '.join(map(str,ii)),d['root']['grp']),'','namespace HPBE.%sT'%PF,'']+OP
        for i in ii: O+=subtext(i)
        open('%s/%s.lean'%(SD,mod),'w').write('\n'.join(O+['end HPBE.%sT'%PF,''])); smods.append('HPBE.'+mod)
nm=lambda x,a:('S%d.%s'%(x[1],{'t':'tree','b':'root','c':'chk_ok','o':'ok_all','k':'k_all'}[a])) if x[0]=='sub' else '%s%d'%(a,x[1])
mod=PF+'T'; O=(['import '+m for m in smods]+['import HPBE.%sc%02d'%(PF,j) for j in sorted({q[0][3]//NC for q in nodes if q[0][0]=='brg'})] if smods else imp(cells_of([subs[0][0]])))+['']+hd+['/-! # HPBE.%s (hpExt4b, generated by hpb/py/emit_hpb_v11.py from %s): zero %s over the whole root box, chart %s, %d cells, %d sub-trees -/'%(mod,fl,d['root']['grp'],Z,len(cells),len(subs)),'','namespace HPBE.%s'%mod,'']+OP
if not smods:
    for i in range(len(subs)): O+=subtext(i)
for j,(t0,l,r,lo,hi) in enumerate(nodes):
    k,m=t0[1],t0[2]; a='%d %d'%(k,m)
    if t0[0]=='cut': a+=' %s %s'%(Bt(t0[3]),tr(t0[4]))
    if t0[0]=='brg': a+=' %s.L %s'%(cm(t0[3]),tr(t0[4]))
    O+=['noncomputable def t%d : BT Lf := .%s %s %s %s'%(j,t0[0],a,nm(l,'t'),nm(r,'t')),'def b%d : Bx := ⟨%s, %s⟩'%(j,tr(lo),tr(hi)),
        'theorem c%d : chk (%s) t%d b%d = true := chk_%s (%s) %s %s %s b%d %s %s %s %s rfl rfl (by decide +kernel)'%(j,g,j,j,t0[0],g,a,nm(l,'t'),nm(r,'t'),j,nm(l,'b'),nm(r,'b'),nm(l,'c'),nm(r,'c')),
        'theorem o%d : OkT (%s) t%d := %s'%(j,g,j,('And.intro %s.o (And.intro %s %s)'%(cm(t0[3]),nm(l,'o'),nm(r,'o'))) if t0[0]=='brg' else 'And.intro %s %s'%(nm(l,'o'),nm(r,'o'))),
        'theorem k%d : AllZ (killedS %s %s) t%d := And.intro %s %s'%(j,CN,PRQ,j,nm(l,'k'),nm(r,'k')),'']
nmk='real' if KILL in ('re','im') else 'hold' if KILL=='hold' else 'nokill'; tt,bb,cc_,oo,kk=[nm(RT,a) for a in 'tbcok']
O+=['noncomputable def tree : BT Lf := %s'%tt,'def root : Bx := %s'%bb,'','/-- **exactly one zero over every mass of the root box** -/','theorem piece : Piece (TS (%s) tree root) (MBk %s root) := blockS %s tree root %s %s'%(g,CN,CN,cc_,oo),'',
  '/-- %s -/'%('a real zero' if KILL in ('re','im') else 'HOLD in all rotations' if KILL=='hold' else 'no kill here'),'theorem %s : ∀ y ∈ TS (%s) tree root, Z10 y.1 y.2 → %s y := allS %s %s tree root %s'%(nmk,g,PRQ,CN,PRQ,kk),'',
  'theorem root_eq : root = ⟨%s, %s⟩ := rfl'%(tr(LO),tr(HI)),'','end HPBE.%s'%mod,'','#print axioms HPBE.%s.piece'%mod,'#print axioms HPBE.%s.%s'%(mod,nmk)]
open('%s/%s.lean'%(SD,mod),'w').write('\n'.join(O)+'\n'); open(LST,'w').write('\n'.join(mods)+'\n'); open(LST+'.sub','w').write('\n'.join(smods)+'\n' if smods else ''); open(LST+'.top','w').write('HPBE.'+mod+'\n')
json.dump(dict(reg=REG,kill=KILL,kinds=KS.stat,grp=d['root']['grp'],Z=Z,lo=LO,hi=HI,n0=L.N0.get(Z,1),n1=L.N1.get(Z,1),n=N,cells=len(cells),bridges=nbr,subs=len(subs),nodes=leaves(t)),open(LST+'.json','w')); print(d['root']['grp'],KS.stat,'cells',nin,'->',n0,'bridges',nbr,'leaf nodes',leaves(t),'sub-trees',len(subs),'cell modules',len(mods),'tree modules',len(smods)+1,'root',[str(Q(v,E)) for v in LO+HI])
