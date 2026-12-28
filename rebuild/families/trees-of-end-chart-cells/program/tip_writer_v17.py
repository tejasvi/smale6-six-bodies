import os as os_; HERE_ = os_.path.dirname(os_.path.abspath(__file__))
import sys, os, importlib.util
from fractions import Fraction as Fr
RHK = lambda k: max(k[1], k[2], k[3], k[4]) ** 2
HERE = HERE_; sys.path[:0] = [HERE]; MYROWS = HERE_ + '/rows'; TIPS = ('TW2', 'TC2', 'TV2', 'TW3', 'TC3', 'TR3'); RWS = lambda z: HERE_ + '/rows/rows_kTR3_v1.py' if z == 'TR3' else MYROWS + '/rows_k%s_v1.py' % z
import endlib_hpb_v3 as L
L.MS = [tuple(m) for m in L.F.MT.monos(8)]
for z in TIPS: L.NEXP[z] = 1; L.VER[z] = 'v1'
_k0 = L.kernel
L.kernel = lambda z: L.F.Kernel(RWS(z)) if z in TIPS else _k0(z)
import khpb_v1 as KH
_l0 = KH.load
def _load(ch):
    if ch in TIPS:
        s = importlib.util.spec_from_file_location('r', RWS(ch)); o = importlib.util.module_from_spec(s); s.loader.exec_module(o); return o
    return _l0(ch)
KH.load = _load
CH = sys.argv[2]
TND = {'TW2': (224, 878, 1000, 518, 1000, 106000, 0, 1, 0, 1, 1), 'TC2': (224, 878, 1000, 518, 1000, 106000, 0, 1, 1, 16, 16), 'TV2': (224, 878, 1000, 518, 1000, 106000, 0, 1, 0, 3, 32),
       'TW3': (224, 878, 1000, 518, 1000, 106000, 0, 1, 0, 1, 1), 'TC3': (224, 878, 1000, 518, 1000, 106000, 0, 1, 0, 1, 1)}
TN = tuple(int(v) for v in os.environ['TN'].split(',')) if os.environ.get('TN') else TND.get(CH, TND['TC3'])
ec, ea, eb, ka, kb, Mm, za, zb, a0, a1, ad = TN; E = 2 ** 64
def rgQ(x): return eb ** 2 * E ** 16 <= 4 * x ** 16 * eb ** 2 + ea ** 2 * E ** 16 and 4 * x ** 16 * eb ** 2 + ec ** 2 * E ** 16 <= eb ** 2 * E ** 16
def outQ(lo, hi): return 4 * hi ** 16 * eb ** 2 + ea ** 2 * E ** 16 < eb ** 2 * E ** 16 or eb ** 2 * E ** 16 < 4 * lo ** 16 * eb ** 2 + ec ** 2 * E ** 16
def fN(a, c): return 8 * (a ** 27 * E ** 4) + 3 * (a ** 15 * c ** 16)
if CH == 'TW2':
    def TPT(X): return X[0] > 0 and X[1] > 0 and rgQ(X[1]) and X[2] > 0 and X[2] <= E and kb * X[0] ** 12 <= ka * E ** 12 and Mm * (X[1] ** 80 * (X[2] ** 2 * X[0] ** 28)) <= E ** 110 and za * (X[2] ** 2 * X[0] ** 28) <= zb * E ** 30
    def TOUT(lo, hi): return ka * E ** 12 < kb * lo[0] ** 12 or E ** 110 < Mm * (lo[1] ** 80 * (lo[2] ** 2 * lo[0] ** 28)) or zb * E ** 30 < za * (lo[2] ** 2 * lo[0] ** 28) or outQ(lo[1], hi[1])
elif CH == 'TC2':
    def TPT(X): return a0 * E <= ad * X[0] and ad * X[0] <= a1 * E and X[1] > 0 and rgQ(X[1]) and X[2] > 0 and kb * (X[0] * X[2] ** 12) <= ka * E ** 13 and Mm * (X[1] ** 80 * X[2] ** 28) <= E ** 108 and za * X[2] ** 28 <= zb * E ** 28
    def TOUT(lo, hi): return ad * hi[0] < a0 * E or a1 * E < ad * lo[0] or ka * E ** 13 < kb * (lo[0] * lo[2] ** 12) or E ** 108 < Mm * (lo[1] ** 80 * lo[2] ** 28) or zb * E ** 28 < za * lo[2] ** 28 or outQ(lo[1], hi[1])
elif CH == 'TV2':
    def TPT(X): return ad * (X[1] ** 19 * X[0]) <= a1 * E ** 20 and X[1] > 0 and rgQ(X[1]) and X[2] > 0 and kb * (X[1] ** 19 * X[0] * X[2] ** 12) <= ka * E ** 32 and Mm * (X[1] ** 80 * X[2] ** 28) <= E ** 108 and za * X[2] ** 28 <= zb * E ** 28
    def TOUT(lo, hi): return a1 * E ** 20 < ad * (lo[1] ** 19 * lo[0]) or ka * E ** 32 < kb * (lo[1] ** 19 * lo[0] * lo[2] ** 12) or E ** 108 < Mm * (lo[1] ** 80 * lo[2] ** 28) or zb * E ** 28 < za * lo[2] ** 28 or outQ(lo[1], hi[1])
elif CH == 'TC3':
    def TPT(X): return a0 * E <= ad * X[0] and ad * X[0] <= a1 * E and X[1] > 0 and rgQ(X[1]) and X[2] > 0 and kb * (X[0] * fN(X[2], X[1])) <= ka * (8 * E ** 32) and Mm * (X[1] ** 84 * X[2] ** 30) <= E ** 114 and za * X[2] ** 30 <= zb * E ** 30
    def TOUT(lo, hi): return ad * hi[0] < a0 * E or a1 * E < ad * lo[0] or ka * (8 * E ** 32) < kb * (lo[0] * fN(lo[2], lo[1])) or E ** 114 < Mm * (lo[1] ** 84 * lo[2] ** 30) or zb * E ** 30 < za * lo[2] ** 30 or outQ(lo[1], hi[1])
elif CH == 'TW3':
    def TPT(X): return X[0] > 0 and X[1] > 0 and rgQ(X[1]) and X[2] > 0 and X[2] <= E and kb * fN(X[0], X[1]) <= ka * (8 * E ** 31) and Mm * (X[1] ** 84 * (X[2] ** 3 * X[0] ** 30)) <= E ** 117 and za * (X[2] ** 3 * X[0] ** 30) <= zb * E ** 33
    def TOUT(lo, hi): return ka * (8 * E ** 31) < kb * fN(lo[0], lo[1]) or E ** 117 < Mm * (lo[1] ** 84 * (lo[2] ** 3 * lo[0] ** 30)) or zb * E ** 33 < za * (lo[2] ** 3 * lo[0] ** 30) or outQ(lo[1], hi[1])
if os.environ.get("TXK"):
    ke, kf = (int(v) for v in os.environ["TXK"].split(","))
    def TPT(X): return X[0] > 0 and X[1] > 0 and rgQ(X[1]) and X[2] > 0 and kb * fN(X[0], X[1]) <= ka * (8 * E ** 31) and Mm * (X[1] ** 84 * (X[2] ** 3 * X[0] ** 30)) <= E ** 117 and za * (X[2] ** 3 * X[0] ** 30) <= zb * E ** 33 and 64 * ke * (X[1] ** 36 * X[2] ** 3) <= kf * ((8 * (X[0] ** 12 * E ** 4) + 3 * X[1] ** 16) ** 2 * E ** 7)
    def TOUT(lo, hi): return ka * (8 * E ** 31) < kb * fN(lo[0], lo[1]) or E ** 117 < Mm * (lo[1] ** 84 * (lo[2] ** 3 * lo[0] ** 30)) or zb * E ** 33 < za * (lo[2] ** 3 * lo[0] ** 30) or outQ(lo[1], hi[1]) or (lo[1] > 0 and kf * ((8 * (hi[0] ** 12 * E ** 4) + 3 * lo[1] ** 16) ** 2 * E ** 7) < 64 * ke * (lo[1] ** 36 * lo[2] ** 3))
if CH == 'TR3':
    l0_, l1_, ld_, v0_, v1_, vd_, MM_, ZZ_, a0_, b0_, a1_, b1_ = (int(v) for v in os.environ['R3N'].split(','))
    def TPT(X):
        return l0_ * E <= ld_ * X[0] <= l1_ * E and v0_ * E <= vd_ * X[1] <= v1_ * E and X[2] > 0 and MM_ * X[2] ** 30 <= E ** 30 and ZZ_ * X[2] ** 30 <= X[1] ** 2 * E ** 28 and X[1] <= E and (a0_ == 0 or a0_ * (X[1] ** 26 * X[2] ** 60) <= b0_ * ((E ** 2 - X[1] ** 2) ** 15 * E ** 56)) and (b1_ == 0 or b1_ * ((E ** 2 - X[1] ** 2) ** 15 * E ** 56) <= a1_ * (X[1] ** 26 * X[2] ** 60))
    def TOUT(lo, hi):
        return ld_ * hi[0] < l0_ * E or l1_ * E < ld_ * lo[0] or vd_ * hi[1] < v0_ * E or v1_ * E < vd_ * lo[1] or E ** 30 < MM_ * lo[2] ** 30 or hi[1] ** 2 * E ** 28 < ZZ_ * lo[2] ** 30 or (a0_ != 0 and b0_ * (max(0, E ** 2 - lo[1] ** 2) ** 15 * E ** 56) < a0_ * (lo[1] ** 26 * lo[2] ** 60)) or (b1_ != 0 and hi[1] <= E and a1_ * (hi[1] ** 26 * hi[2] ** 60) < b1_ * ((E ** 2 - hi[1] ** 2) ** 15 * E ** 56))
src = open(HERE + '/emit_hpb_v13.py').read().split('\n')
src = [l.replace("assert r['LR']==8 and r['LM']==6 and r['DC']==6 and r['DY']==3", "pass") for l in src]
src = [l.replace("with mp.get_context('fork').Pool(NP) as po:", "sys.modules['__main__'].work=work\n    with mp.get_context('fork').Pool(NP) as po:") for l in src]
src = [l.replace("pw=[[q[k]**e for e in range(7)] for k in range(3)]", "pw=[[q[k]**e for e in range(9)] for k in range(3)]") for l in src]
src = [l.replace("    nb=dict(G.bridges); G=GLU(B,ftest2,outb if REG else None,ptok,btmax=int(os.environ.get('BTMAX','60'))); G.bridges=nb; t=G.build(LO,HI)", "    nb=dict(G.bridges); tc_=G.tc; G=GLU(B,ftest2,outb if REG else None,ptok,btmax=int(os.environ.get('BTMAX','60'))); G.tc=tc_; G.bridges=nb; t=G.build(LO,HI)   # v9: wall tests kept between bridge rounds") for l in src]
assert sum("G.tc=tc_" in l for l in src) == 1, "tc patch"
ir = [i for i, l in enumerate(src) if l.startswith("rc=[Q(a) for a in d['root']['c']]")]; assert len(ir) == 1
src[ir[0]] = "outb=TOUT; ptok=TPT\n" + src[ir[0]]
def one_line(p, q=None):
    r = [i for i, l in enumerate(src) if l.startswith(p) and (q is None or q in l)]; assert len(r) == 1, (p, r); return r[0]
def rep(i, x, y):
    assert src[i].count(x) == 1, (x, src[i][:200]); src[i] = src[i].replace(x, y)
WFAC = tuple(float(q) for q in os.environ.get('WFAC', '30,20,12,8,5,3,2,1.3,1.7').split(','))
def holdk(A, c):
    if CH != 'TR3': return True
    S = float(Fr(c[0][2]) + Fr(c[1][2])); n = [sum(sum(abs(float(v)) for v in A.cen[j][z]) + float(A.rad[10 * z + j]) for z in (0, 1)) / 2. ** 64 for j in range(10)]
    k = [S ** 48 * n[3], S ** 3 * n[4], S ** 9 * n[5], S ** 3 * n[4] + S ** 12 * n[6], S ** 9 * n[5] + S ** 24 * n[7], S ** 6 * n[8]]; rh = RHK(k)
    return max(rh, k[0], k[5] / MM_, k[5] / (8 * (1 - rh)) if rh < 1 else 9.) <= .99
def sideok(A):
    i0 = L.MS.index((0, 0, 0)); sp = lambda j, z: (sum(abs(float(v)) for k, v in enumerate(A.cen[j][z]) if k != i0) + float(A.rad[10 * z + j])) / 2. ** 64; c0 = lambda j, z: float(A.cen[j][z][i0]) / 2. ** 64
    return (1.02 * sp(0, 0) < abs(c0(0, 0)) or 1.02 * sp(0, 1) < abs(c0(0, 1))) and (CH == 'TR3' or c0(9, 0) + 1.02 * sp(9, 0) < 2)
i = one_line("        try: r=L.cert(K,c,(8.,5.,3.,2.,1.3,1.7) if par else FACS); break"); src[i] = """        for wf_ in range(len(WFAC)):
            try: r=L.cert(K,c,WFAC[wf_:] if wf_<len(WFAC)-2 else FACS)
            except AssertionError: r=None; break
            if sideok(L.Aff(r,c)) and holdk(L.Aff(r,c),c) and all(int(a_)+1<=int(b_) for a_,b_ in zip(r['rinN'],r['radN'])): break
            r=None
        if r is not None: break"""
i = one_line("        except AssertionError: pass"); src[i] = ""
i = one_line("FC=[mkf(*q) for q in C]"); src[i] += """
SMALL={}; print('cells certified',len(PRE),'widest radius',max(float(max(q[3]))/2.0**64 for q in C),flush=True)
for i in range(len(PRE)):
    rs=[int(a_)+1 for a_ in cells[i][1]['rinN']]; C.append((C[i][0],C[i][1],C[i][2],rs)); B.append(B[i]); cells.append(('small',i,None)); KT.append(None); FC.append(mkf(*C[-1])); SMALL[len(C)-1]=i
CNT={'same':0,'wide':0,'small':0,'known':0,'new':0,'none':0}"""
i = one_line("rc=[Q(a) for a in d['root']['c']]") if not any(l.startswith("outb=TOUT") for l in src) else one_line("outb=TOUT"); rep(i, "n0=len(B)", "n0=n0c")
i = one_line("class GLU(GL.Glue):"); src[i] += """
    def wall(s,k,m,L_,R_,lo,hi):
        u,v=[],[]; s._face(L_,lo,GL.sub(hi,k,m),k,m,True,u); s._face(R_,GL.sub(lo,k,m),hi,k,m,False,v); ts=[j for j in range(3) if j!=k]; cand=[]; sm=None; pk=[]
        for a,l1,h1 in u:
            for c,l2,h2 in v:
                r=[(max(l1[j],l2[j]),min(h1[j],h2[j])) for j in ts]
                if all(x<y for x,y in r): cand.append((a!=c,-float(r[0][1]-r[0][0])*float(r[1][1]-r[1][0]),a,c,r))
        cand.sort(key=lambda q:q[:4])
        for _,_,a,c,r in cand[:16]:
            PX=[X for X in GL.pts(r,ts,k,m,GL.NINE) if s.point(X)]
            if not PX:
                for X in GL.pts(r,ts,k,m,GL.DENSE):
                    if s.point(X):
                        PX.append(X)
                        if len(PX)>=6: break
            for X in PX:
                if a==c: CNT['same']+=1; return (X,True,a,c,0.)
                if len(pk)<6 and (not pk or pk[-1][1:]!=(a,c)): pk.append((X,a,c))
                for d_,(p,q) in ((True,(a,c)),(False,(c,a))):
                    ok,mg=s._t(p,q,X)
                    if ok: CNT['wide']+=1; return (X,d_,a,c,mg)
                if sm is None:
                    for e in (n0+a,n0+c):
                        if s._t(e,a,X)[0] and s._t(e,c,X)[0]: sm=(X,None,e,None,max(s._t(e,a,X)[1],s._t(e,c,X)[1])); break
            if sm is not None: CNT['small']+=1; return sm
        for X,e in s.bridges.items():
            if X[k]==m and all(x<=y<=z for x,y,z in zip(GL.sub(lo,k,m),X,GL.sub(hi,k,m))) and s.point(X):
                a,c=s.find(L_,X),s.find(R_,X)
                if a is not None and c is not None and s._t(e,a,X)[0] and s._t(e,c,X)[0]: CNT['known']+=1; return (X,None,e,None,max(s._t(e,a,X)[1],s._t(e,c,X)[1]))
        for X,a,c in pk:
            if X in s.bridges: continue
            z=bridge(X,a,c)
            if z is not None: s.bridges[X]=z; CNT['new']+=1; return (X,None,z,None,max(s._t(z,a,X)[1],s._t(z,c,X)[1]))
        CNT['none']+=1; return super().wall(k,m,L_,R_,lo,hi)"""
i = one_line("class GLU(GL.Glue):"); src[i] += """
    def _build(s,lo,hi,S,dep):
        S=[i for i in S if all(a<y and x<b for a,b,x,y in zip(s.B[i][0],s.B[i][1],lo,hi))]
        if s.out(lo,hi): return 0,('out',)
        for i in S:
            if all(a<=x and y<=b for a,b,x,y in zip(s.B[i][0],s.B[i][1],lo,hi)): return 0,('leaf',i)
        if (lo,hi) in s.memo: return s.memo[lo,hi]
        P=[i for i in S if all(min(b,y)-max(a,x)>=min(y-x,(b-a)//16) for a,b,x,y in zip(s.B[i][0],s.B[i][1],lo,hi))]
        ps=(s._planes(lo,hi,P) or s._planes(lo,hi,S)) if S else []
        if not S or not ps:
            k=max(range(3),key=lambda j:hi[j]-lo[j])
            if dep>=1000+6 or hi[k]-lo[k]<2: return 1,('hole',lo,hi)
            ps,dep=[(0,0,k,(lo[k]+hi[k])//2)],max(dep,1000)
        best=None; ax={}
        for _,_,k,m in ps:
            if ax.get(k,0)>=6: continue
            ax[k]=ax.get(k,0)+1; d2=dep+1 if dep>=1000 else dep
            nL,L_=s._build(lo,GL.sub(hi,k,m),S,d2); nR,R_=s._build(GL.sub(lo,k,m),hi,S,d2); own,t=s.join(k,m,L_,R_,lo,hi); n=own+nL+nR
            if best is None or n<best[0]: best=(n,t)
            if n==0 or own==0: break
        if best[0]>0 and own>0 and getattr(s,'xd',0)<2:
            s.xd=getattr(s,'xd',0)+1
            for f_ in (4,2,6,1,3,5,7):
                for k in range(3):
                    m=lo[k]+(hi[k]-lo[k])*f_//8
                    if best[0]==0 or not lo[k]<m<hi[k]: continue
                    nL,L_=s._build(lo,GL.sub(hi,k,m),S,dep); nR,R_=s._build(GL.sub(lo,k,m),hi,S,dep); own2,t=s.join(k,m,L_,R_,lo,hi); n=own2+nL+nR
                    if n<best[0]: best=(n,t)
            s.xd-=1
            if best[0]==0: print('extra plane closed node',lo,hi,flush=True)
        s.memo[lo,hi]=best; return best"""
i = one_line("REG=True; G=GLU(B,ftest2"); rep(i, "t=G.build(LO,HI); ", "")
i = one_line("for rnd in range(12):"); src[i] = "t=G.build(LO,HI); print('first build',CNT,'bridge cells',nbr,'open',len(G.open),'holes',len(G.holes),flush=True)\n" + src[i]
i = one_line("    return None"); src[i] = """    dd=np.abs(evf(a,X)-evf(c,X)); R0=np.max(np.maximum(FC[a][3],FC[c][3])+dd,axis=1); f0=type(K).normA      # shaped bridge: radii at least R0 in every unknown
    for sh in (8,11,14,17,20,24):
        h=[max(1,min(C[a][1][k],C[c][1][k])>>sh) for k in range(3)]; h=[2**(v.bit_length()-1) for v in h]
        if any(X[k]-h[k]<1 for k in range(3)): continue
        v=(evf(a,X)+evf(c,X))/2.0**65; cc=[[str(Q(int(w),E)) for w in X],[str(Q(int(w),E)) for w in h],[[float(z[0]),float(z[1])] for z in v]]
        for mg in (1.02,1.1,1.3,1.6):
            K.normA=lambda d,mg=mg: (lambda A_: None if A_ is None else [max(q,int(R0[j]*mg/1.56)+1) for j,q in enumerate(A_)])(f0(K,d))
            try: r=L.cert(K,cc,(1.3,),False); add(cc,r,L.Aff(r,cc))
            except AssertionError as e: continue
            finally: del K.normA
            i=len(B)-1; FC.append(mkf(*C[i])); G.B.append(B[i]) if G.B is not B else None
            if ftest(i,a,X)[0] and ftest(i,c,X)[0]: nbr+=1; return i
            B.pop(); C.pop(); FC.pop(); cells.pop(); KT.pop(); fm.pop((i,X),None)
            if G.B is not B: G.B.pop()
    return None"""
i = one_line("    for sh,fc in [(8,(1.3,1.7)),(11,(1.3,1.7))"); src[i] = "    for sh,fc in [(8,(1.3,1.7)),(11,(1.3,1.7)),(14,(1.3,1.7)),(17,(1.3,1.7))]:"

i = one_line("for m in range(0,len(cells),NC):"); src[i] = "REAL=[i for i in range(len(cells)) if cells[i][0]!='small']; pos={i:n for n,i in enumerate(REAL)}; bs_=lambda i:SMALL.get(i,i)\nfor m in range(0,len(REAL),NC):\n    idx=REAL[m:m+NC]"
i = one_line("    mod='%sc%02d'%(PF,m//NC); ks="); rep(i, "[KT[i] for i in range(m,min(m+NC,len(cells))) if KT[i]]", "[KT[i] for i in idx if KT[i]]"); rep(i, "['import HPB.Cse%s_ok'%Z,'import PKLK.SideV1']", "['import HPB.Cse%s_ok'%Z,'import PKLK.SideV1','import HPBIN.InnerSV1']")
i = one_line("    for i in range(m,min(m+NC,len(cells))):"); src[i] = "    for i in idx:"
i = one_line("        O+=(['open HPB',''] if i==m else [])"); rep(i, "if i==m else", "if i==idx[0] else")
i = one_line("            ('theorem chkF : "); src[i] = """            'def rin : List ℕ := [%s]'%', '.join(str(int(v)) for v in r['rinN']),'def rS : List ℕ := [%s]'%', '.join(str(int(v)+1) for v in r['rinN']),'',
            'theorem chkF : PKL.Fast.rowRinF K8 K6 10 6 96 ts6 tsY D.pcs Cell.parSt [] D.cenSt ySt D.radN rin 10 HPB.Cse%s.prog2 HPB.Cse%s.out2 = true := by decide +kernel'%(Z,Z),'',
            'theorem chk : TBIN.rowRinB HPB.Ch%s.body HPB.Ch%s.outB D ySt rin = true := TBIN.rowRin_of_cse HPB.Cse%s.cse D ySt rin chkF'%(Z,Z,Z),'','theorem bt : TBIN.between rin rS D.radN = true := by decide +kernel','',"""
i = one_line("            'noncomputable def L : Lf := "); src[i] = """            'noncomputable def L : Lf := ⟨D, ⟨%s, %s⟩⟩'%(tr(B[i][0]),tr(B[i][1])),'noncomputable def Ls : Lf := ⟨TBIN.sm D rS, ⟨%s, %s⟩⟩'%(tr(B[i][0]),tr(B[i][1])),'',
            'theorem oo : okS %s L ∧ okS %s Ls := okI_of_chk %s D _ ySt rin rS rfl rfl (PKLK.hpcs_of K8 _ (by decide +kernel))'%(CN,CN,IN)+' Ch%s.hwf Ch%s.hout Ch%s.prog_ok Ch%s.out_len chk bt (by decide +kernel) (by decide +kernel) (by unfold lbox; decide +kernel) (by decide +kernel)'%((Z,)*4),'',
            'theorem o : okS %s L := oo.1'%CN,'theorem os : okS %s Ls := oo.2'%CN,'']+ktext(KT[i])+['end C%d'%i,'']"""
i = one_line("cm=lambda i:'HPBE.%sc%02d.C%d'%(PF,i//NC,i)"); rep(i, "cm=lambda i:'HPBE.%sc%02d.C%d'%(PF,i//NC,i)", "cm=lambda i:'HPBE.%sc%02d.C%d'%(PF,pos[bs_(i)]//NC,bs_(i)); nL=lambda i:cm(i)+('.Ls' if i in SMALL else '.L'); nO=lambda i:cm(i)+('.os' if i in SMALL else '.o')")
i = one_line("    return ['namespace S%d'%i"); rep(i, "G.lean(t0,lambda j:cm(j)+'.L')", "G.lean(t0,nL)")
i = one_line("     'theorem ok_all : OkT"); rep(i, "G.lean_ok(t0,lambda j:cm(j)+'.o')", "G.lean_ok(t0,nO)")
i = one_line("cells_of=lambda ts:sorted({j//NC"); rep(i, "sorted({j//NC for t0 in ts for j in cellset(t0)})", "sorted({pos[bs_(j)]//NC for t0 in ts for j in cellset(t0)})")
i = one_line("mod=PF+'T'; O="); rep(i, "sorted({q[0][3]//NC for q in nodes if q[0][0]=='brg'})", "sorted({pos[bs_(q[0][3])]//NC for q in nodes if q[0][0]=='brg'})")
i = one_line("    if t0[0]=='brg': a+=' %s.L %s'"); rep(i, "a+=' %s.L %s'%(cm(t0[3]),tr(t0[4]))", "a+=' %s %s'%(nL(t0[3]),tr(t0[4]))")
i = one_line("        'theorem o%d : OkT"); rep(i, "'And.intro %s.o (And.intro %s %s)'%(cm(t0[3]),", "'And.intro %s (And.intro %s %s)'%(nO(t0[3]),")
ix = [i for i, l in enumerate(src) if l.startswith("G.test=test; G.tc={}; ck=G.check(t,LO,HI)")]; assert len(ix) == 1
src[ix[0]] = open(HERE_ + "/extra_bridges.txt").read() + "\n" + src[ix[0]]
ih = next(i for i, l in enumerate(src) if l.startswith('def kids(c,k)'))
os.environ["KILL"] = "hold"; os.environ["INST"] = ""; os.environ["LIGHT"] = "1"
RT = {'TW2': '0,61/64,107/128,117/128,0,1', 'TC2': '1/16,1,107/128,117/128,0,9/8', 'TV2': '0,3,107/128,117/128,0,9/8', 'TW3': '0,63/64,107/128,117/128,0,1', 'TC3': '0,1,107/128,117/128,0,37/32'}
if not os.environ.get('ROOT'): os.environ['ROOT'] = RT[CH]
g = {'__name__': '__main__', '__file__': HERE + '/emit_hpb_v13.py', 'TOUT': TOUT, 'TPT': TPT, 'WFAC': WFAC, 'sideok': sideok, 'holdk': holdk}; sys.argv = ['emit'] + sys.argv[1:8]
exec(compile('\n'.join(src[:ih]), 'emit_head', 'exec'), g)
FX_ = (2, 3, 6, 9, 12, 17, 18, 19, 20, 21, 22, 24, 27, 40, 48, 80, 100); G1_ = g['GL'].G1; g['GL'].DENSE = g['GL'].DENSE + [(x_, y_) for x_ in FX_ for y_ in G1_ + FX_] + [(y_, x_) for x_ in FX_ for y_ in G1_]
g['NOS'] = tuple(g['NOS']) + TIPS
g['holdn'] = lambda A, c: 1.0
_KS = {}
def kern(st):
    k = tuple(st)
    if k not in _KS: _KS[k] = L.F.Kernel(RWS(g['Z']), *st)
    return _KS[k]
_one = g['one']
def one_set(c):
    st = [6, 3, 8, 6]; g["K"] = kern(st); res = _one(c)
    g["K"] = kern([6, 3, 8, 6])
    return res
g['one'] = one_set
exec(compile('\n'.join(src[ih:]), 'emit_rest', 'exec'), g)
