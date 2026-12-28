""
import sys,os,time,json,math
AV=list(sys.argv); sys.argv=['x','dbg0']; sys.path.insert(0,'@KIT@/kb/src/s31/creg/py'); sys.path.insert(0,'@KIT@/kb/src/s07/py'); import pf_twin_v1 as PT; sys.argv=AV
from fractions import Fraction as Fr
import mpmath as mp
X,G,E1,EN,EM=PT.X,PT.G,PT.E1,PT.EN,PT.EM; import kroot_gen_v3 as KG3, creg_sz_v1 as CZ, creg_phi_v3 as P3, creg_phi_v1 as P1F
EL,GR,KC,TW,C,F=KG3.EL,KG3.GR,KG3.KC,KG3.TW,KG3.C,KG3.F; LW=X.LW; SC=X.SC; assert SC==2**80; mp.mp.dps=60; T=G.T
cM,cA,cN=PT.cM,PT.cA,PT.cN; V=lambda i:['var',i]; ONE=['cst',SC,0]; cc=lambda re,im=0:['cst',int(mp.nint(mp.mpf(re)*SC)),int(mp.nint(mp.mpf(im)*SC))]
LP=CZ.build(); BASEN=os.environ.get('SZ_BASE','pT'); PF=BASEN in ('pF','pFT','pFR','pFP'); TF=BASEN=='pFT'; RF=BASEN in ('pFR','pFP','pTP'); PH=BASEN in ('pFP','pTP')
def tform(P):
    """letters of the T form (T = m5 t; every number regular at m5 = 0), slots 224 ..: the relations keep their form with m5 -> 1"""
    L=P.let; g=P.V.__getitem__; fy=L('fyT',g('m1')*(g('Yp')+g('f3s'))-(g('r')*g('k'))*(g('m1')*(g('Yp')-g('f3s')))); out=[]
    for j in (1,2):
        n=lambda s: '%s_%d'%(s,j); q3=L(n('q3T'),(3*g(n('al2')))*g(n('D2'))); L(n('VPT'),q3*g('PU')); L(n('VFT'),q3*fy); mg=L(n('mgT'),((3*g('m5'))*g(n('FS')))*g(n('a3'))); L(n('JT'),mg*g(n('D2'))); L(n('K1T'),mg*g('kh2')); L(n('H1T'),g(n('hh'))*fy); L(n('a3m'),g(n('a3'))*g('m5'))
        for sg,t in ((1,'p'),(-1,'m')):
            I=P.ix.__getitem__; out.append((j,sg,dict(X1=(I('X1_%d%s'%(j,t)),1),X2=(I('D_%d'%j),1),V0=(I('V0_%d%s'%(j,t)),1),VP=(I('VPT_%d'%j),1),VF=(I('VFT_%d'%j),1),J=(I('JT_%d'%j),sg),K2=(I('G3_%d%s'%(j,t)),1),K1=(I('K1T_%d'%j),sg),H0=(I('H0_%d'%j),1),H1=(I('H1T_%d'%j),1),a3=(I('a3m_%d'%j),sg),op=(I('op'),1))))
    return out
def rform(P):
    """THE FINAL LETTERS (Lean: P1SZ.LetRV1.letR), slots 224 .. 280: the size relations divided by m5 (Yb = m5 m1 (1 + r2 e^3 y2 + r3 f^3 y3)) and xi = 2^20 c t = 2^20 X1 / D with its cube, for the phases"""
    L=P.let; g=P.V.__getitem__; I=P.ix.__getitem__; pp=L('ppR',(g('Yp')-1)+g('m1')*(1+(g('r2c')*(g('e3')*g('y2'))+g('r3c')*(g('f3')*g('y3'))))); Uf=L('UfR',g('m1')*(1+(g('X2')+g('r3c')*g('a3')))); PU=L('PUR',pp*Uf)
    FY=L('FYR',g('m1')*(g('Yp')+g('f3s'))-(g('r')*g('k'))*(g('m1')*(g('Yp')-g('f3s')))); L('opm',g('op')*g('m1')); out=[]; assert I('ppR')==224
    for j in (1,2):
        n=lambda s: '%s_%d'%(s,j); q3=L(n('q3R'),(3*g(n('al2')))*g(n('D2'))); L(n('VPR'),q3*PU); L(n('VFR'),q3*FY); mg=L(n('mgR'),(3*g(n('FS')))*g(n('a3'))); L(n('JR'),mg*g(n('D2'))); k1=L(n('k1R'),mg*g('kh2')); L(n('H0R'),g(n('hh'))*PU); L(n('H1R'),g(n('hh'))*FY)
        ay=L(n('ayR'),g(n('a3'))*(g('Yp')-1)); L(n('a3m1'),g(n('a3'))*g('m1')); L(n('k1m1'),k1*g('m1')); k=P.st+len(P.sl); P.sl.append((n('iD'),('rcp',I(n('D'))))); P.ix[n('iD')]=k; P.V[n('iD')]=CZ.X(('v',k))
        for sg,t in ((1,'p'),(-1,'m')):
            q=lambda s: '%s_%d%s'%(s,j,t); OF=L(q('OFR'),g(n('Om'))*((pp-ay) if sg==1 else (pp+ay))); x=L(q('X1R'),OF*g('kh')); L(q('V0R'),g(q('G3'))*(OF*OF)); xi=L(q('xi'),((2**20)*x)*g(n('iD'))); x2=L(q('xi2'),xi*xi); L(q('xi3'),xi*x2); L(q('G3m1'),g(q('G3'))*g('m1'))
            out.append((j,sg,dict(X1=(I(q('X1R')),1),X2=(I(n('D')),1),V0=(I(q('V0R')),1),VP=(I(n('VPR')),1),VF=(I(n('VFR')),1),J=(I(n('JR')),sg),H0=(I(n('H0R')),1),H1=(I(n('H1R')),1),a3=(I(n('a3')),sg),m5=(I('m5'),1),op=(I('op'),1),G3=(I(q('G3')),1),k1=(I(n('k1R')),sg),xi=(I(q('xi')),1),xi3=(I(q('xi3')),1),a3m=(I(n('a3m1')),sg),opm=(I('opm'),1),k1m=(I(n('k1m1')),sg),G3m=(I(q('G3m1')),1))))
    return out
LR=rform(LP) if RF else tform(LP) if TF else CZ.rows(LP); IX=LP.ix; NST=LP.st+len(LP.sl); LOW=((58,83,89) if PF else (58,83,89,122))+((172,200) if PH else ()); ROWS=sorted({38,39}|set(LOW)|{q for _,_,d in LR for q,_ in d.values()}); NAMES=('X1','X2','V0','VP','VF','J','K2','K1','H0','H1','a3','m5','op')
def conv(t):
    o=t[0]
    if o=='v': return ['var',t[1]]
    if o=='c': return ['cst',t[1]*SC,0]
    if o=='n': return ['neg',conv(t[1])]
    return [{'+':'add','-':'sub','*':'mul'}[o],conv(t[1]),conv(t[2])]
def shx(x):
    if x[0]=='var': return ['var',x[1]+5 if x[1]>=9 else x[1]]
    if x[0]=='cst': return x
    return [x[0]]+[shx(y) for y in x[1:]]
_ST={}
def steps(sgn):
    if sgn not in _ST:
        old=X.steps(sgn)[:21]; st=[dict(s) for s in old]; B=(P1F if PF else P3).build()
        for i,(n,t) in enumerate(B.sl): st.append(dict(slot=30+i,kind='rcp',x=t[1]) if t[0]=='rcp' else dict(slot=30+i,kind='ce',x=conv(t)))
        st=[dict(slot=s['slot']+5,kind=s['kind'],x=(s['x']+5 if s['x']>=9 else s['x']) if s['kind']=='rcp' else shx(s['x'])) for s in st]
        st+=[dict(slot=LP.st+i,kind='rcp',x=t[1]) if t[0]=='rcp' else dict(slot=LP.st+i,kind='ce',x=conv(t)) for i,(n,t) in enumerate(LP.sl)]; assert [s['slot'] for s in st]==list(range(14,NST)); _ST[sgn]=st
    return _ST[sgn]
def cen(K,z): return mp.mpc(mp.mpf(KG3.E.c0(K,z[0]))/2**K.S,mp.mpf(KG3.E.c0(K,z[1]))/2**K.S)
def rcb(K,ex,hd): return tuple(Fr(x) for x in E1.row_cb(K.S,ex,hd))
uB,lB=X.uB,X.lB
W3=mp.mpc(-0.5,mp.sqrt(3)/2); ZT=[mp.mpc(1),W3,mp.conj(W3)]; Y1C=math.isqrt(3*SC*SC//4)
assert 4*Y1C**2<=3*SC**2<=4*(Y1C+1)**2
def ceL(x):
    if x[0]=='var': return '(.var %d)'%x[1]
    if x[0]=='cst': return '(.cst %s %s)'%(zz(x[1]),zz(x[2]))
    return '(.%s %s)'%(x[0],' '.join(ceL(y) for y in x[1:]))
zz=lambda n: '%d'%n if n>=0 else '(%d)'%n
def regs(K,O,e9):
    """register data of PHSZ.regChk and the 5 registers"""
    s0=cen(K,e9[2]).real; cs=[]
    for z in ZT:
        co=mp.taylor(lambda s: mp.sqrt((1+s*s)*(1+s*s*z))/s,s0,5); dd=['sub',V(2),cc(s0)]; e=cc(co[5].real,co[5].imag)
        for k in (4,3,2,1,0): e=['add',cc(co[k].real,co[k].imag),['mul',dd,e]]
        cs.append(e)
    hf=SC//2; res=lambda A,w: ['sub',['mul',V(9),['mul',V(A),V(A)]],['mul',V(10),['add',ONE,(['mul',V(9),V(w)] if w else V(9))]]]
    st=[['mul',V(2),V(2)],['add',ONE,V(9)]]+cs+[['cst',-hf,Y1C],['cst',-hf,-Y1C],res(11,0),res(12,14),res(13,15)]; st=[dict(slot=9+i,kind='ce',x=x) for i,x in enumerate(st)]
    kins,regof=KC.compile_prog(st,9); rg,f,ff=TW.run_kins(K,O,list(e9),[tuple(x) for x in kins])
    if not f: return None
    hd={k:KG3.hd_of(K,O,rg,regof,k) for k in (9,10,11,12,13,16,17,18)}; cb={k:rcb(K,0,h) for k,h in hd.items()}; dj=[]
    for j in range(3):
        if not (cb[9][0]>0 and lB(cb[11+j])>0): return None
        need=(uB(cb[16+j])+uB(cb[9])*uB(cb[10])/SC)/(cb[9][0]*lB(cb[11+j])); dj.append(int(-((-need*2**K.S)//1)))
    dw=1; assert Fr(1,SC)<=Fr(dw,2**K.S); r=lambda k: C.tget(O,rg,regof[k]); ex=[T.caddErr(r(11+j),dj[j],dj[j]) for j in range(3)]+[T.caddErr(r(14),dw,dw),T.caddErr(r(15),dw,dw)]
    tx='{ c0 := %s, c1 := %s, c2 := %s, y1 := %d, rows := [%s], d0 := %d, d1 := %d, d2 := %d, dw := %d }'%(ceL(cs[0]),ceL(cs[1]),ceL(cs[2]),Y1C,', '.join(G.hull([regof[k]]+list(hd[k])) for k in (9,10,11,12,13,16,17,18)),dj[0],dj[1],dj[2],dw)
    return ex,tx
# ---------------------------------------------------------------- the cover (PHSZ.CovV1)
def lo1(l,h): return max(0,l,-h)
def U2(b): return max(b[0]**2,b[1]**2)+max(b[2]**2,b[3]**2)
def L2(b): return lo1(b[0],b[1])**2+lo1(b[2],b[3])**2
def nopos(z,w):
    """z conj(w) is not a real number > 0 on the rectangles"""
    p=lambda a,b,c,d: (min(a*c,a*d,b*c,b*d),max(a*c,a*d,b*c,b*d)); rr=p(z[0],z[1],w[0],w[1]); ii=p(z[2],z[3],w[2],w[3]); ir=p(z[2],z[3],w[0],w[1]); ri=p(z[0],z[1],w[2],w[3])
    return ir[0]-ri[1]>0 or ir[1]-ri[0]<0 or rr[1]+ii[1]<0
def cj(z): return (z[0],z[1],-z[3],-z[2])
def segOK(R,a,b,kd):
    cT=(a,b,0*a,0*a);
    if kd==4: return nopos(R['xi3'],cA(R['a3m'],cM(R['opm'],cT)))          # xi = C c t: xi^3 = C^3 t^3 mu m1 (a3 + op t), mu = m5 / m1 > 0
    if kd==5: return nopos(cM(R['xi'],cA(R['H0'],cM(R['H1'],cT))),cA(cM(R['G3m'],cT),cN(R['k1m'])))          # xi (H0 + H1 t) = C t^2 mu m1 (G3 t - k1)
    q=cA(R['a3'],cM(R['op'],cT))
    if kd==0: return U2(R['X2'])**3*b**6*(U2(R['m5'])*U2(q))<L2(R['X1'])**3
    if kd==1: return U2(R['X1'])**3<L2(R['X2'])**3*a**6*(L2(R['m5'])*L2(q))
    if kd==2: return U2(R['J'])**3*b**6*(U2(R['m5'])*U2(q))**2<L2(cA(R['V0'],cN(cM(q,cA(R['VP'],cM(R['VF'],cT))))))**3
    return U2(R['m5'])*U2(q)*U2(cA(R['H0'],cM(R['H1'],cT)))**3<L2(cA(cM(R['K2'],cT),cN(R['K1'])))**3*a**6
def tailOK(R,T0,kd):
    if T0<=0: return False
    cI=(0*T0,1/T0,0*T0,0*T0)
    if kd==3: return nopos(R['xi3'],cA(R['opm'],cM(R['a3m'],cI)))
    if kd==4: return nopos(cM(R['xi'],cA(R['H1'],cM(R['H0'],cI))),cA(R['G3m'],cN(cM(R['k1m'],cI))))
    if kd==2:      # tail of the reduced form (m5 may hold 0): |H1| - |H0| / t <= |X1|^2 (|G3| + |k1| / t) / (|X2|^2 t (op t - |a3|)) fails from T0 on
        g=R['op'][0]*T0-uB(R['a3']); h=lB(R['H1'])-uB(R['H0'])/T0; return R['op'][0]>=0 and g>0 and h>0 and lB(R['X2'])>0 and uB(R['X1'])**2*(uB(R['G3'])+uB(R['k1'])/T0)<h*lB(R['X2'])**2*T0*g
    if kd==0: g=R['a3'][0]+R['op'][0]*T0; return R['op'][0]>=0 and g>0 and U2(R['X1'])**3<L2(R['X2'])**3*T0**6*(L2(R['m5'])*g**2)
    k=lB(R['K2'])-uB(R['K1'])/T0; return k>0 and uB(R['m5'])*(uB(R['a3'])/T0**3+uB(R['op'])/T0**2)*(uB(R['H0'])/T0+uB(R['H1']))**3<k**3
def dy(x,n=9):
    """short dyadic just below x > 0"""
    m,e=math.frexp(x); return Fr(int(m*2**n))*Fr(2)**(e-n)
def flo(R):
    out={}
    for k,b in R.items(): out[k]=tuple(float(x) for x in b)
    m=max(abs(x) for x in out['X1'])or 1.0; s=lambda ks,f: [out.__setitem__(k,tuple(x*f for x in out[k])) for k in ks]
    s(('X1','X2'),1/m); m=max(abs(x) for x in out['V0']+out['VP']) or 1.0; s(('V0','VP','VF','J'),1/m); m=max(abs(x) for x in out['K2']+out['K1']) or 1.0; s(('K2','K1','H0','H1')+(('G3','k1') if RF else ()),1/m); return out
def segF(f,a,b,kd):
    try: return segOK(f,a,b,kd)
    except OverflowError: return False
def tailF(f,T0,kd):
    try: return tailOK(f,T0,kd)
    except (OverflowError,ZeroDivisionError): return False
def cover(R):
    """greedy cover: (segments [(b, kind)], tail kind) with exact check, or (None, first open t)"""
    try: f=flo(R)
    except OverflowError: return None,0.0
    segs=[]; a=0.0; aF=Fr(0)
    for it in range(400):
        if a>0:
            for tk in ((3,4,2,0,1) if PH else (2,0,1) if RF else (0,1)):
                if tailF(f,a,tk) and tailOK(R,aF,tk): return segs,tk
        best=None
        for kd in (((0,2,4,5) if a==0 else (0,1,2,3,4,5)) if PH else (0,2) if a==0 else (0,1,2,3)):
            hi=None
            if a==0:
                b=1e30
                while b>1e-30 and not segF(f,0.0,b,kd): b/=16.0
                if b<=1e-30: continue
                lo_=b; up=b*16
            else:
                if not segF(f,a,a*1.0005,kd): continue
                lo_=a*1.0005; fac=1.01; 
                while fac<1e12 and segF(f,a,a*fac,kd): lo_=a*fac; fac=fac**2 if fac>1.3 else 1+(fac-1)*2
                up=a*fac
            for _ in range(12):
                m=math.sqrt(lo_*up)
                if segF(f,a,m,kd): lo_=m
                else: up=m
            if best is None or lo_>best[0]: best=(lo_,kd)
        if best is None: return None,a
        b,kd=best; ok=False
        for sh in (0.0,1e-3,4e-3,2e-2,.1):
            x=a+(b-a)*(1-sh)-1e-9*b if a>0 else b*(1-sh)*(1-1e-9)
            for n in (9,14,22):
                bF=dy(x,n)
                if bF>aF and segOK(R,aF,bF,kd): ok=True; break
            if ok: break
        if not ok: return None,a
        segs.append((bF,kd)); a,aF=float(bF),bF
    return None,a
num=X.num
def flip(K,e,ch):
    """environment of the choice ch (eps = eps3 = -1): slot 2 negated for bit 2, slot 3 negated for bit 0"""
    e=list(e)
    if ch&4: e[2]=T.cneg(e[2])
    if ch&1: e[3]=T.cneg(e[3])
    return e
def sub(K,O,e5,sgn,info):
    """one run of the program on nine registers: data text, rectangles; None if registers / flag / low slots / cover fail"""
    try: rg=regs(K,O,e5)
    except Exception as e: rg=None
    if rg is None: info['why']='registers'; return None
    ex,rtx=rg; e14=e5+ex; st=steps(sgn); ref={i:cen(K,z) for i,z in enumerate(e14)}
    try:
        EL.run_pt(st,ref); gr=GR.grade_lean(st,14,ref,ix={i:0 for i in range(14)}); kins,regof=KC.compile_prog(gr['gsteps'],14); rgs,f,ff=TW.run_kins(K,O,list(e14),[tuple(x) for x in kins])
    except Exception: f=False
    if not f: info['why']='flag'; return None
    exl=gr['exlist']; hds={k:KG3.hd_of(K,O,rgs,regof,k) for k in ROWS}; cb={k:rcb(K,exl[k] if k<len(exl) else 0,hds[k]) for k in ROWS}
    for k in LOW:
        if lB(cb[k])<=0: info['why']='slot %d holds 0'%k; info['bad']=50.0; return None
    cov=[]; bad=0.0; w=''
    for j,sg,d in LR:
        Rr={n:(cb[q] if s>0 else cN(cb[q])) for n,(q,s) in d.items()}; Rr.setdefault('m5',(Fr(1),Fr(1),Fr(0),Fr(0)))
        if PH: Rr['K2']=cM(Rr['m5'],Rr['G3']); Rr['K1']=cM(Rr['m5'],Rr['k1'])
        c,x=cover(Rr)
        if c is None: bad+=1+sum(min(9.0,float((Rr[n][1]-Rr[n][0]+Rr[n][3]-Rr[n][2]))/(2*math.sqrt(float(U2(Rr[n])))+1e-300) if 0<U2(Rr[n])<1e300 else 1.0) for n in (('X1','X2','H0','G3','xi3') if PH else ('X1','V0','K2','X2')))/40; w+=' (%d,%+d) open at %.3g'%(j,sg,x)
        cov.append((c,x))
    if bad: info['bad']=bad; info['why']='cover'+w; return cb,None
    info['segs']=info.get('segs',0)+sum(len(c) for c,_ in cov); rows=', '.join(G.hull([regof[k]]+list(hds[k])) for k in ROWS); ctx=', '.join('([%s], %d)'%(', '.join('(%s, %d)'%(num(b),kd) for b,kd in c),tk) for c,tk in cov)
    return cb,'rg := %s, exL := %s, shs := %s, rows := [%s], cov := [%s]'%(rtx,G.ilist(exl),json.dumps(gr['shs']),rows,ctx)
def try_sz(KM,K,O,env,path,sgn,info):
    e5=[T.ccast(KM,K,z) for z in env[:9]]; mt=G.try_m(K,O,e5,path,sgn)
    if mt: info['bad']=0; info['why']='mass sign'; return '.a (%s)'%mt
    info['bad']=99.0; r0=sub(K,O,e5,sgn,info)
    if r0 is None: return None
    cb,tx=r0
    if tx is None: return None
    r=cb[38]; sl,sh=EM.sqrt_lo(r[0]-1),EM.sqrt_hi(r[1]-1)
    if not EM.s_ok(r,sl,sh): info['why']='s bounds'; return None
    rX=cb[39]; lab=[int(x) for x in LW.lawLbl(rX,EM.ryof(rX,sl,sh),LW.uMix1(sl,sh),sl,sh)]
    if any((ch&18)!=18 for ch in lab): info['why']='law leaves %s'%lab; info['bad']=60.0; return None
    subs=[(18,tx)]
    for ch in lab:
        if ch in (18,26): continue          # bit 3 (sign of a3p) follows from the law
        key=ch&5
        if any((c&5)==key for c,_ in subs): continue
        i2={}; q=sub(K,O,flip(K,e5,ch),sgn,i2)
        if q is None or q[1] is None: info['why']='choice %d: %s'%(ch,i2.get('why')); info['bad']=i2.get('bad',99.0)+5; return None
        subs.append((ch,q[1])); info['ch']=info.get('ch',[])+[ch]
    info['bad']=0; info['why']='cover'
    return ('.r { b := %s, '%('true' if BASEN=='pTP' else 'false') if PH else '.sz { ')+'path := %s, sl := %s, sh := %s, subs := [%s] }'%(G.lpath(path),num(sl),num(sh),', '.join('(%d, { %s })'%(c&5,t) for c,t in subs))
TOP=[False]
def axes(path):
    """axes allowed for the next cut (FACE RULE)"""
    ns=[h for a,h in path if a==2]; nm=len(path)-len(ns)
    if TOP[0] and all(ns) and len(ns)>=FN and nm<2*(len(ns)-FN+1): return (0,1)
    return (0,1,2)
FN=int(os.environ.get('SZ_FACE','2'))
def tree(KM,K,O,env,path,sgn,DM,st):
    if time.time()>st['until']: st['open']='time at %s'%path; return None
    info={}; tx=st.pop('given',None) or try_sz(KM,K,O,env,path,sgn,info); st['n']+=1
    if tx: st['why'].append(len(path)); return '.leaf',[tx]
    if len(path)>=DM: st['open']='%s at %s'%(info.get('why'),path); return None
    best=None
    for ax in axes(path):
        ch=[]
        for half in (False,True): e=[G.RT.cres(KM,ax,half,z) for z in env]; i2={}; t=try_sz(KM,K,O,e,path+[[ax,half]],sgn,i2); ch.append((e,t,i2['bad'])); st['n']+=1
        key=(sum(1 for c in ch if c[1]),-sum(c[2] for c in ch))
        if best is None or key>best[0]: best=(key,ax,ch)
        if best[0][0]==2: break
    ax,ch=best[1],best[2]; res=[]
    for half,(e,t,_) in zip((False,True),ch):
        if t: st['why'].append(len(path)+1); r=('.leaf',[t])
        else: r=tree2(KM,K,O,e,path+[[ax,half]],sgn,DM,st)
        if r is None: return None
        res.append(r)
    return '(.node %d %s %s)'%(ax,res[0][0],res[1][0]),res[0][1]+res[1][1]
def tree2(KM,K,O,env,path,sgn,DM,st):
    """the box itself was tried and failed: split at once"""
    if time.time()>st['until']: st['open']='time at %s'%path; return None
    if len(path)>=DM: st['open']='depth at %s'%path; return None
    best=None
    for ax in axes(path):
        ch=[]
        for half in (False,True): e=[G.RT.cres(KM,ax,half,z) for z in env]; i2={}; t=try_sz(KM,K,O,e,path+[[ax,half]],sgn,i2); ch.append((e,t,i2['bad'],i2.get('why'))); st['n']+=1
        key=(sum(1 for c in ch if c[1]),-sum(c[2] for c in ch))
        if best is None or key>best[0]: best=(key,ax,ch)
        if best[0][0]==2: break
    ax,ch=best[1],best[2]; res=[]; st['last']=next((c[3] for c in ch if not c[1]),st['last'])
    for half,(e,t,_,_) in zip((False,True),ch):
        if t: st['why'].append(len(path)+1); r=('.leaf',[t])
        else: r=tree2(KM,K,O,e,path+[[ax,half]],sgn,DM,st)
        if r is None: return None
        res.append(r)
    return '(.node %d %s %s)'%(ax,res[0][0],res[1][0]),res[0][1]+res[1][1]
def part(d,p,DM,TL,ks,K,O):
    rec=p['fac'] if isinstance(p.get('fac'),dict) else p['record']; TOP[0]=int(rec['box']['pc'][2])+int(rec['box']['h'][2])>=1<<64; sgn=1 if d['lift']=='A' else -1; c=dict(pc=rec['box']['pc'],h=rec['box']['h'],x0=rec['seed']['x0'],y0=rec['seed']['Y0'],rR=rec['radii']['rR'],rI=rec['radii']['rI']); KM,OM,env=G.root_env(c,ks); st=dict(n=0,why=[],open=None,until=time.time()+TL,last=None); t0=time.time(); r=tree(KM,K,O,env,[],sgn,DM,st)
    q=dict(path=X.ppath(p.get('path') or ''),secs=round(time.time()-t0,1),runs=st['n'],open=None if r else '%s; %s'%(st['open'],st['last']),depth=max(st['why']) if st['why'] else 0)
    if r: q.update(rec=dict(box=dict(pc=c['pc'],h=c['h']),seed=dict(x0=c['x0'],Y0=c['y0']),radii=dict(rR=c['rR'],rI=c['rI'])),tree=r[0],leaves=r[1])
    return q
def head(d,n): return dict(cert=d['cert_id'],lift=d['lift'],module=d['module'],constant=X.const(d),W=d.get('W',192),K=5,n=n,census_sha256=d.get('census_sha256'),census_place=d.get('census_place'),chart=d.get('chart'))
if __name__=='__main__':
    mode=AV[1]; ks=G.kits(64,192); K=ks[int(os.environ.get('SZ_K','5'))]; O=G.C.rops(K)
    if mode=='search':
        f,out,DM,TL,n0,n1=AV[2],AV[3],int(AV[4]),float(AV[5]),int(AV[6]),int(AV[7]); o=open(out,'a')
        for n,d in enumerate(X.PA.rows(f)):
            if not n0<=n<n1: continue
            t0=time.time(); ps=[part(d,p,DM,TL,ks,K,O) for p in d['parts']]; bad=[(p['path'],p['open']) for p in ps if p['open']]; q=head(d,n); q.update(ok=not bad,parts=ps if not bad else [],why=str(bad)[:600]); o.write(json.dumps(q)+'\n'); o.flush(); print(n,d['cert_id'],d['lift'],not bad,'parts',len(ps),'leaves',sum(len(p.get('leaves',[])) for p in ps),'%.0f s'%(time.time()-t0),str(bad)[:300],flush=True)
    else:
        f,out,DM,TL,M,Rm,TT=AV[2],AV[3],int(AV[4]),float(AV[5]),int(AV[6]),int(AV[7]),float(AV[8]); T0=time.time(); done=set(); i=-1
        if os.path.exists(out):
            for l in open(out):
                try: q=json.loads(l); done.add((q['n'],q['ipart']))
                except Exception: pass
        o=open(out,'a')
        for n,d in enumerate(X.PA.rows(f)):
            if d.get('chart') not in (None,'factored_mix1','fact_mix1','mix1') and not all(isinstance(p.get('fac'),dict) for p in d['parts']): continue
            for ip,p in enumerate(d['parts']):
                i+=1
                if i%M!=Rm or (n,ip) in done: continue
                if time.time()-T0>TT: sys.exit()
                try: q0=part(d,p,DM,TL,ks,K,O)
                except Exception as e: q0=dict(path=p.get('path'),open='ERROR %r'%e,secs=0,runs=0)
                q=head(d,n); q.update(ipart=ip,nparts=len(d['parts']),part=q0); o.write(json.dumps(q)+'\n'); o.flush(); print(n,ip,d['cert_id'],d['lift'],p.get('path'),'leaves',len(q0.get('leaves',[])),'depth',q0.get('depth'),'runs',q0['runs'],q0['secs'],'s',str(q0['open'])[:200],flush=True)
