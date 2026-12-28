import os as os_; HERE_ = os_.path.dirname(os_.path.abspath(__file__))
import sys, json, os
sys.path.insert(0,HERE_); sys.set_int_max_str_digits(0)
import numpy as np, pk2fast_v4 as F
from fractions import Fraction as Q
MS=[tuple(m) for m in F.MT.monos(6)]; E=2**64; MASK=(1<<96)-1
def dec(s): return [(-((f+1)>>1) if f&1 else f>>1) for f in [(int(s)>>(96*i))&MASK for i in range(len(MS))]]
NEXP={'Cor0':1,'Corm':1,'WIIp':2,'WIIm':2,'WIp':3,'WIm':3,'Q4':4,'R1':6,'R2':6,'R4':18,'R2m':6,'R3':10,'R4m':18,'I1':6,'I2':6,'A':2,'Ax':2,'B':1,'Ik':3,'Jk':3,'Ak':1,'Xk':1}
N0={'Q4':1,'R1':1,'R2':1,'R4':1,'R2m':3,'R3':3,'R4m':1,'I1':1,'I2':1,'A':1,'Ax':1,'B':1,'Ik':1,'Jk':1,'Ak':1,'Xk':1}
VER={'Cor0':'v1','Corm':'v1','WIIp':'v1','WIIm':'v1','WIp':'v1','WIm':'v1','Q4':'v1','R1':'v2','R2':'v2','R4':'v2','R2m':'v3','R3':'v3','R4m':'v2','I1':'v1','I2':'v1','A':'v1','Ax':'v1','B':'v1','Ik':'v1','Jk':'v1','Ak':'v1','Xk':'v1'}
HC=('R2m','R3','R4m')
def kernel(z): return F.Kernel(HERE_ + '/rows/rows_k%s_%s.py'%(z,VER[z]))
G=F.G; XT=F.XT; SD=F.SD

def cell_floor(s, p0, H, x0, fl, facs=(1.3, 1.7), certout=False, its=5):
    N = s.N; x0, r0 = s.zero(p0, x0)
    if not r0 < 1e-9: return dict(rc=2, worst=np.inf, why='centre')
    nd = s.nodes(p0, H, x0)
    if nd is None or not np.all(np.isfinite(nd[0])) or np.max(nd[1]) > 1e-6 * max(1., np.max(np.abs(nd[0]))): return dict(rc=2, worst=np.inf, why='nodes', x0=x0)
    Z, _, J = nd; Ys = np.linalg.inv(J); sc = s.PC @ Z; sy = s.PY @ Ys.reshape(len(Z), N * N); cen = [G.dy_poly({m: sc[i, l] for i, m in enumerate(s.msC)}) for l in range(N)]; Yd = [[G.dy_poly({m: sy[i, a * N + j] for i, m in enumerate(s.msY)}) for j in range(N)] for a in range(N)]
    fit = float(np.max(np.abs(Z - np.linalg.pinv(s.PC) @ sc))) if False else 0.
    pdy = [G.dy_poly({(0, 0, 0): complex(p0[b]), tuple(1 if i == b else 0 for i in range(3)): complex(H[b])}) for b in range(3)]; d = s.pack(cen, Yd, pdy); A = s.normA(d)
    if A is None: return dict(rc=4, worst=np.inf, why='range A', x0=x0)
    Af = np.array([a / 2.0 ** SD for a in A] * 2); best = None; tr = []
    for f in facs:
        rad = np.maximum(1.2 * f * Af + 1e-18, fl)
        for it in range(its):
            radN = [max(1, int(np.ceil(r * 2.0 ** SD)) + 1) for r in rad]; B = s.normB(d, radN)
            if B is None: tr.append('range'); break
            ok, w, rin = s.test(A, B, radN); tr.append(round(w, 3)); Bf = np.array([b / 2.0 ** SD for b in B]).reshape(N, N); Bf = np.block([[Bf, Bf], [Bf, Bf]])
            if best is None or w < best[0]: best = (w, ok, radN, rin, float(np.max(np.abs(np.linalg.eigvals(Bf)))))
            if ok or not np.max(np.abs(np.linalg.eigvals(Bf))) < 1: break
            rad = np.maximum(f * np.linalg.solve(np.eye(2 * N) - Bf, Af), fl)
        if best and best[1]: break
    if best is None: return dict(rc=4, worst=np.inf, why='range B', x0=x0, Amax=float(np.max(Af)))
    w, ok, radN, rin, rho = best; r = dict(rc=0 if ok else 3, worst=w, x0=x0, Amax=float(np.max(Af)), rho=rho, tr=tr, sc=sc, d=d, radN=radN)
    if ok and certout:
        st = lambda dp, ts: [XT.enc_stream(96, ts, dp[0]), XT.enc_stream(96, ts, dp[1])]
        r['cert'] = dict(rows=s.rows, point='', N=N, p0=[float(a) for a in p0], H=[float(a) for a in H], DC=s.DC, DY=s.DY, radN=radN, row_ok=True, worst=w, float_rho=rho, float_rmax=0., rinN=rin, RADMUL=1.0, engine='mixtm5', builder='XGSingleV1.buildProg1', params='ppoly', gen='pk2fast_v2', prog=s.prog, out=s.out, body=s.body, outB=s.outB,
                         pcs=[[[list(t), int(c)] for t, c in sorted(pdy[b][0].items())] for b in range(3)], par_st=[[] for _ in range(N)], lam_st=[], cen_st=[[st(cen[l], s.ts6)] for l in range(N)], Y_st=[[[st(Yd[a][j], s.tsY)] for j in range(N)] for a in range(N)], LR=s.LR, LM=s.LM, SDATA=SD, wd=96, WD=96)
    return r
FL=np.zeros(20); FL[9]=FL[19]=1e-6
REC=None
def recorded(c):
    global REC
    if REC is None:
        import lzma; REC={}
        for l in lzma.open(os.environ['RECORDED'],'rt'): q=json.loads(l); REC[tuple(q['c']),tuple(q['h'])]=q
    q=REC.get((tuple(c[0]),tuple(c[1])))
    if q is None: return None
    pc=[[[[0,0,0],int(Q(q['c'][b])*E)],[[int(j==b) for j in range(3)],int(Q(q['h'][b])*E)]] for b in range(3)]; z=[[int(x,16),int(y,16)] for x,y in q['cen']]; y=[[int(u,16),int(v,16)] for u,v in q['Y']]
    return dict(pcs=pc,LR=8,LM=6,DC=6,DY=3,cen_st=[[s] for s in z],Y_st=[[[y[10*i+j]] for j in range(10)] for i in range(10)],radN=q['rad'])
def cert(K,c,facs=(1.3,1.7),floor=True):
    if os.environ.get('RECORDED') and recorded(c): return recorded(c)
    p0=[Q(a) for a in c[0]]; H=[Q(a) for a in c[1]]; r=cell_floor(K,[float(a) for a in p0],[float(a) for a in H],np.array([complex(*a) for a in c[2]]),FL if floor else 0*FL,facs=facs,certout=True); assert r['rc']==0, r.get('why')
    return r['cert']
class Aff:
    def __init__(s,C,c):
        s.cen=[[dec(v) for v in C['cen_st'][j][0]] for j in range(10)]; s.rad=[int(v) for v in C['radN']]; p0=[Q(a) for a in c[0]]; H=[Q(a) for a in c[1]]; s.wh=p0[2]+H[2]; s.ch=p0[1]+H[1]; s.mh=p0[0]+H[0]
        s.a=[];s.b=[];s.d=[];s.n=[]; i0=MS.index((0,0,0)); i1=[MS.index(tuple(int(j==k) for j in range(3))) for k in range(3)]
        for j in range(10):
            R,I=s.cen[j]; l2=sum(abs(v) for k,v in enumerate(R) if k!=i0 and k not in i1)+sum(abs(v) for k,v in enumerate(I) if k!=i0 and k not in i1); r=Q(l2+s.rad[j]+s.rad[10+j],E)
            gR=sum(abs(R[k]) for k in i1); gI=sum(abs(I[k]) for k in i1); a,b=Q(R[i0],E),Q(I[i0],E); d=Q(gR,E)+r+Q(gI,E)+r; s.a.append(a); s.b.append(b); s.d.append(d); s.n.append(abs(a)+abs(b)+d)
            if j==5: s.side=(a-Q(gR,E)-r>0) and ((b-Q(gI,E)-r>0) or (b+Q(gI,E)+r<0))
def pb_n(p): return abs(p[0])+abs(p[1])+p[2]
def pb_W(p): return p[0]+p[2]+p[3]*pb_n(p)<=0
def pb_N(p): return abs(p[0]-1)+abs(p[1])+p[2]+p[3]*pb_n(p)<=Q(1,4)
def pb_v(p): return Q(1) if pb_W(p) else -p[4]/2
def pb_ok(p): return (pb_W(p) or pb_N(p)) and (1+p[3])*pb_n(p)<=2
def hb(z,A):
    w,c,a,b,d,n=A.wh,A.ch,A.a,A.b,A.d,A.n
    if z=='R1':
        B=n[0]+w**2*n[1]
        return [(a[5],b[5],d[5],w**2*(n[0]*n[2]),w**2*(n[0]*n[2])),(a[6],b[6],d[6],c*(w**2*(n[0]*n[3])),w**2*(n[0]*n[3])),(a[5],b[5],d[5]+w**2*n[7],w**2*(B*n[2]),w**2*(B*n[2])),
                (a[6],b[6],d[6]+w**2*n[8],c*(w**2*(B*n[3])),w**2*(B*n[3])),(a[9],b[9],d[9],c*(w**6*(w**4*(n[2]*n[3]))),w**4*(n[2]*n[3]))],w**6+(w**6+n[0]*B)*(w**4*n[4])
    e=w**4 if z=='R2' else w**8; s5=abs(a[5])+abs(b[5]); t=a[5]-1; st=abs(t)+abs(b[5])
    r02=(a[5]*a[5]-b[5]*b[5],2*a[5]*b[5],d[5]*(n[5]+s5)+e*n[6]); r03=(t*t-b[5]*b[5],2*t*b[5],d[5]*((st+d[5])+st)+e*(n[7]+n[6]))
    p02=r02+(e*(n[0]*n[2]),)*2; p03=r03+(c*(e*(n[0]*n[3])),e*(n[0]*n[3]))
    if z=='R2':
        n02=n[5]**2+e*n[6]; R1=n02+n[8]+n[5]*(n[8]+n[9]+(1+e*n[7]))+w**2*n[4]
        return [p02,p03,(a[8],b[8],d[8],w**6*(n[1]*n[2]),w**6*(n[1]*n[2])),(a[9],b[9],d[9],c*(w**6*(n[1]*n[3])),w**6*(n[1]*n[3])),(Q(1),Q(0),e*n[7],c*(w**6*(w**4*(n[2]*n[3]))),w**4*(n[2]*n[3]))],w**6+w**6*((1+n[0]*n[1])*R1)
    return [p02,p03,(Q(1),Q(0),e*n[8],e*(w**4*(n[1]*n[2])),e*(w**4*(n[1]*n[2]))),(Q(1),Q(0),e*n[9],c*(e*(w**4*(n[1]*n[3]))),e*(w**4*(n[1]*n[3]))),(Q(1),Q(0),e*n[7],c*(w**18*(e*(n[2]*n[3]))),e*(n[2]*n[3]))],w**18+w**12*((w**6+n[0]*n[1])*(w**4*n[4]))
def pb_v0(p): return Q(0) if pb_W(p) else -p[4]/2
def hbC(z,A):
    w,c,mu,a,b,d,n=A.wh,A.ch,A.mh,A.a,A.b,A.d,A.n; s5=abs(a[5])+abs(b[5]); t=a[5]-1; st=abs(t)+abs(b[5])
    if z=='R2m':
        e=(w**2*mu)**2
        return [(a[8],b[8],d[8],w**6*(n[0]*n[2]),w**6*(n[0]*n[2])),(a[9],b[9],d[9],c*(w**6*(n[0]*n[3])),w**6*(n[0]*n[3])),
                (a[5]*a[5]-b[5]*b[5],2*a[5]*b[5],d[5]*(n[5]+s5)+e*n[6],e*(n[1]*n[2]),e*(n[1]*n[2])),(t*t-b[5]*b[5],2*t*b[5],d[5]*((st+d[5])+st)+e*(n[7]+n[6]),e*(c*(n[1]*n[3])),Q(0)),
                (Q(1),Q(0),e*n[7],e*(c*(w**6*(n[2]*n[3]))),e*(n[2]*n[3]))],w**6+w**6*((1+n[0]*n[1])*(n[8]+(n[5]**2+e*n[6])+n[5]*(n[8]+n[9]+(1+e*n[7]))+w**2*mu*n[4]))
    if z=='R4m':
        e=w**8; return [(Q(1),Q(0),e*n[8],e*(w**4*(n[0]*n[2])),e*(w**4*(n[0]*n[2]))),(Q(1),Q(0),e*n[9],c*(e*(w**4*(n[0]*n[3]))),e*(w**4*(n[0]*n[3]))),
                (a[5]*a[5]-b[5]*b[5],2*a[5]*b[5],d[5]*(n[5]+s5)+e*n[6],e*(n[1]*n[2]),e*(n[1]*n[2])),(t*t-b[5]*b[5],2*t*b[5],d[5]*((st+d[5])+st)+e*(n[7]+n[6]),c*(e*(n[1]*n[3])),Q(0)),
                (Q(1),Q(0),e*n[7],c*(w**18*(e*(n[2]*n[3]))),e*(n[2]*n[3]))],w**18+w**12*((w**6+n[0]*n[1])*(w**4*n[4]))
    f=w**4*mu**2; dy=d[5]+w**4*n[7]; ny=n[5]+w**4*n[7]; nk=w**4*n[7]**2+n[4]+mu*n[6]; r2=(a[5]*a[5]-b[5]*b[5],2*a[5]*b[5]); r3=(t*t-b[5]*b[5],2*t*b[5])
    return [r2+(dy*(ny+s5)+w**4*nk,w**4*(n[0]*n[2]),w**4*(n[0]*n[2])),r3+(dy*((st+dy)+st)+w**4*(nk+mu**2*n[9]),c*(w**4*(n[0]*n[3])),w**4*(n[0]*n[3])),
            r2+(d[5]*(n[5]+s5)+f*n[8],f*(n[1]*n[2]),Q(0)),r3+(d[5]*((st+d[5])+st)+f*(n[8]+n[9]),f*(c*(n[1]*n[3])),Q(0)),(Q(1),Q(0),f*n[9],f*(c*(w**10*(n[2]*n[3]))),f*(n[2]*n[3]))],w**10+w**4*((w**6+n[0]*n[1])*(w**4*n[4]))
def holdC(z,A):
    P,kap=hbC(z,A); v=[pb_v0(p) for p in P[:2]]; x=P[4][4]/2
    return all(pb_ok(p) for p in P[:4]) and pb_W(P[2]) and pb_W(P[3]) and pb_N(P[4]) and x<=1 and kap<=1 and x+kap<=sum(v)+2 and A.ch<=1 and A.wh**NEXP[z]<=Q(1,16), dict(types=''.join('W' if pb_W(p) else 'N' if pb_N(p) else '-' for p in P),slack=float(sum(v)+2-x-kap),kap=float(kap),x23=float(x),pn=[round(float((1+p[3])*pb_n(p)),3) for p in P],e=[round(float(p[2]),4) for p in P])
def hold(z,A):
    if z in HC: return holdC(z,A)
    P,kap=hb(z,A); v=[pb_v(p) for p in P[:4]]; x=P[4][4]/2
    return all(pb_ok(p) for p in P[:4]) and pb_N(P[4]) and x<=1 and kap<=1 and x+kap<=sum(v) and A.ch<=1 and A.wh**NEXP[z]<=Q(1,16), dict(types=''.join('W' if pb_W(p) else 'N' if pb_N(p) else '-' for p in P),slack=float(sum(v)-x-kap),kap=float(kap),x23=float(x),pn=[round(float((1+p[3])*pb_n(p)),3) for p in P])

def holdJ(A):
    P,kap=hb('R1',A); w,c,n=A.wh,A.ch,A.n; B=n[0]+w**2*n[1]; wj=-(w**4*(n[1]*n[3])/3+Q(3,10)*(c*((w**2*(n[0]*n[3]))**2+(w**2*(B*n[3]))**2))); x=P[4][4]/2
    return all(pb_ok(p) for p in P[:4]) and pb_N(P[1]) and pb_N(P[3]) and pb_N(P[4]) and x<=1 and kap<=1 and x+kap<=pb_v(P[0])+pb_v(P[2])+wj and A.ch<=1 and A.wh**6<=Q(1,16), float(pb_v(P[0])+pb_v(P[2])+wj-x-kap)
def holdS(A,r):
    import trs_v1 as T
    P,kap=hb('R1',A); low=Q(r[0],2**30)-Q(r[2],E)
    return all(pb_N(p) for p in P) and P[4][4]/2<=1 and kap<=1 and A.ch<=1 and A.wh**6<=Q(1,16) and T.err9(A)<=low, float(low-T.err9(A))
def symB(A): return all(all(v==0 for v in A.cen[j][0 if j<4 else 1]) for j in range(10))
