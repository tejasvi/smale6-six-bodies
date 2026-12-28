""
import json, os, re, sys, time
from fractions import Fraction as Fr
AV=list(sys.argv); BP='@KIT@/kb/src/'
sys.path.insert(0,BP+'s29/py'); sys.argv=['x','none']; import ea1_twin_v1 as E1, ean_twin_v1 as EN, eanm_twin_v1 as EM, ps_twin_v1 as PSX; LW=EM.LW if hasattr(EM,'LW') else PSX.LW
sys.argv=AV; EA=E1.EA; sys.path.insert(0,BP+'s31/creg/py'); import creg_phi_v1 as PHI, creg_parts_v1 as PA
SC=2**80; P=PHI.build(); NM=P.ix; ROWS=PHI.ROWS; J=json.load(open(BP+'s31/creg/lean/pF_steps_v1.json')); G=None
def conv(t):
    o=t[0]
    if o=='v': return ['var',t[1]]
    if o=='c': return ['cst',t[1]*SC,0]
    if o=='n': return ['neg',conv(t[1])]
    return [{'+':'add','-':'sub','*':'mul'}[o],conv(t[1]),conv(t[2])]
_ST={}
def steps(sgn):
    if sgn not in _ST:
        st=[]
        for i,s in enumerate(J['base']):
            if s.startswith('.rcp'): st.append(dict(slot=9+i,kind='rcp',x=int(s.split()[1])))
            else:
                s=s.replace('(.cst c 0)','(.cst %d 0)'%(sgn*SC)).replace('SCi',str(SC)); toks=EN._tok(s[3:]); e,n=EN._parse(toks,0); assert n==len(toks); st.append(dict(slot=9+i,kind='ce',x=e))
        for i,(n,t) in enumerate(P.sl): st.append(dict(slot=30+i,kind='rcp',x=t[1]) if t[0]=='rcp' else dict(slot=30+i,kind='ce',x=conv(t)))
        _ST[sgn]=st
    return _ST[sgn]
uB=lambda b: max(abs(b[0]),abs(b[1]))+max(abs(b[2]),abs(b[3])); lB=lambda b: max(b[0],-b[1],b[2],-b[3])
def rup(x,n=14):          # short rational above x > 0 : dyadic mantissa of n bits
    x=Fr(x)
    if x<=0: return Fr(0)
    e=0
    while x*Fr(2)**(-e)>=2**n: e+=1
    while x*Fr(2)**(-e)<2**(n-1): e-=1
    m=-((-x*Fr(2)**(-e)).__floor__()); return Fr(m)*Fr(2)**e
def rdn(x,n=14):
    x=Fr(x)
    if x<=0: return Fr(0)
    e=0
    while x*Fr(2)**(-e)>=2**n: e+=1
    while x*Fr(2)**(-e)<2**(n-1): e-=1
    m=(x*Fr(2)**(-e)).__floor__(); return Fr(m)*Fr(2)**e
FL=['phi','q','y','be','sg','l','n1','n2','w1','w2','F','u','mu1','mu2','La1','La2','de','a1','i3','j','t']
def szb(U,L,sh):
    u=lambda n: U[NM[n]]; l=lambda n: L[NM[n]]; d={}
    for n in ('N3','kh','rh','th','ta','u5','Lh','mh','Lr','w'):
        if l(n)<=0: return None,'%s holds 0'%n
    d['phi']=rdn(l('N3')/(3*u('kh')**2)); d['q']=rup(u('QK')/(3*l('kh')**2)); d['y']=rup(u('Yp')); r2,r3,a2,a3=u('r2c'),u('r3c'),u('a2c'),u('a3')
    d['be']=rup((1+r2+r3)*d['y']+r2*u('dy12')+r3*u('dy13')); d['sg']=rup(1+r2*u('A2')+r3*u('A3'))
    d['l']=rup(((1+r2+r3)*u('W1')*u('kh')+u('w')*u('rh2')*((1+r2+r3)*u('ML')+2*u('Lh')*(r2*u('P12')+r3*u('P13'))))/l('kh'))
    d['n1']=rdn(3*l('Lr')/u('kh')); d['n2']=rup(3*u('Lr')/l('kh')); d['w1']=rdn(l('w')); d['w2']=rup(u('w')); d['F']=rup(d['y']+r2*a2*(d['y']+u('dy12'))+r3*a3*(d['y']+u('dy13'))); d['u']=rup(1+r2*a2+r3*a3)
    d['mu1']=rdn(l('mh')/u('rh')**3); d['mu2']=rup(u('mh')/l('rh')**3); d['La1']=rdn(l('Lh')/u('rh')**3); d['La2']=rup(u('Lh')/l('rh')**3)
    if sh>=1: return None,'touches s = 1'
    d['de']=rdn(1-sh**4); a=Fr(int((float((1+sh**2)/sh**4)**0.25)*4096)-2,4096)
    while a**4*sh**4>1+sh**2: a-=Fr(1,1024)
    d['a1']=a; d['i3']=rup(1/a**3); d['j']=rup(1/d['mu1'])
    if d['i3']>=1: return None,'a1'
    c1=(1-d['y'])*(1-d['i3'])-d['be']*d['j']*d['i3']; g=d['de']*(1-d['i3'])*d['phi']-(2*d['be']*d['q']+4*d['sg']+2*d['l'])*d['j']*d['i3']; C2=(1+d['y'])*(1+d['i3'])+d['be']*d['j']*d['i3']; C3=1+d['y']+d['be']*d['j']
    if not (d['y']<=Fr(1,2) and c1>0 and g>0): return None,'g'
    A=lambda t: d['mu2']*d['n2']**3*d['w2']**6*(t**3+2*t**4*d['i3'])<d['de']**3*c1**3*d['La1']**4
    Bt=lambda t: 4*d['sg']<=t*d['mu1']*g and 4*C2*(2*d['F']*t+C3*d['u'])*d['La2']**2<t**3*d['mu1']**2*g*d['n1']*d['w1']**2
    T=[Fr(2)**j for j in range(-6,60)]; ok=[t for t in T if A(t) and Bt(t)]
    if not ok: return None,'no t'
    d['t']=ok[len(ok)//2]; return d,'window 2^%d'%(len(ok)-1)
def bnd_ok(U,L,d):
    """= PHCR.bndOK"""
    u=lambda n: U[NM[n]]; l=lambda n: L[NM[n]]; r2,r3=u('r2c'),u('r3c'); D=d
    return all([l('kh')>0,l('rh')>0,l('u5')>0,l('th')>0,l('ta')>0,D['phi']*(3*u('kh')**2)<=l('N3'),u('QK')<=D['q']*(3*l('kh')**2),u('Yp')<=D['y'],(1+r2+r3)*D['y']+r2*u('dy12')+r3*u('dy13')<=D['be'],1+r2*u('A2')+r3*u('A3')<=D['sg'],
        (1+r2+r3)*u('W1')*u('kh')+u('w')*u('rh2')*((1+r2+r3)*u('ML')+2*u('Lh')*(r2*u('P12')+r3*u('P13')))<=D['l']*l('kh'),D['n1']*u('kh')<=3*l('Lr'),3*u('Lr')<=D['n2']*l('kh'),D['w1']<=l('w'),u('w')<=D['w2'],
        D['y']+r2*u('a2c')*(D['y']+u('dy12'))+r3*u('a3')*(D['y']+u('dy13'))<=D['F'],1+r2*u('a2c')+r3*u('a3')<=D['u'],D['mu1']*u('rh')**3<=l('mh'),u('mh')<=D['mu2']*l('rh')**3,D['La1']*u('rh')**3<=l('Lh'),u('Lh')<=D['La2']*l('rh')**3])
def sz_ok(d,sh):
    """= SzB.ok"""
    c1=(1-d['y'])*(1-d['i3'])-d['be']*d['j']*d['i3']; g=d['de']*(1-d['i3'])*d['phi']-(2*d['be']*d['q']+4*d['sg']+2*d['l'])*d['j']*d['i3']; C2=(1+d['y'])*(1+d['i3'])+d['be']*d['j']*d['i3']; C3=1+d['y']+d['be']*d['j']; t=d['t']
    return all([0<d['de'],d['de']<=1-sh**4,0<d['a1'],d['a1']**4*sh**4<=1+sh**2,1<=d['i3']*d['a1']**3,0<d['i3']<1,all(d[x]>=0 for x in ('phi','q','y','be','sg','l','n2','w2','F','u','mu2')),d['y']<=Fr(1,2),all(d[x]>0 for x in ('n1','w1','mu1','j','La1','La2','t')),1<=d['j']*d['mu1'],c1>0,g>0,
        d['mu2']*d['n2']**3*d['w2']**6*(t**3+2*t**4*d['i3'])<d['de']**3*c1**3*d['La1']**4,4*d['sg']<=t*d['mu1']*g,4*C2*(2*d['F']*t+C3*d['u'])*d['La2']**2<t**3*d['mu1']**2*g*d['n1']*d['w1']**2])
def num(x): x=Fr(x); return '%d'%x.numerator if x.denominator==1 else '(%d / %d)'%(x.numerator,x.denominator)
def try_phi(KM,K,O,env,path,sgn,info):
    """env = the nine values in KM on the sub-box; K, O = the leaf kit; returns the Lean text of the leaf or None"""
    e5=[G.T.ccast(KM,K,z) for z in env[:9]]; mt=G.try_m(K,O,e5,path,sgn)
    if mt: info['why']='mass sign'; info['m']=1.0; return mt
    R=G.run9(K,O,e5,steps(sgn))
    if R is None: info['why']='flag'; return None
    gr,regof,regs=R; exl=gr['exlist']; hds={NM[n]:G.hd_of(K,O,regs,regof,NM[n]) for n in ROWS}; cb={k:tuple(Fr(x) for x in E1.row_cb(K.S,exl[k] if k<len(exl) else 0,hds[k])) for k in hds}
    r=cb[NM['op']]; sl,sh=EM.sqrt_lo(r[0]-1),EM.sqrt_hi(r[1]-1)
    if not EM.s_ok(r,sl,sh): info['why']='s bounds'; return None
    rX=cb[NM['X2']]; lab=LW.lawLbl(rX,EM.ryof(rX,sl,sh),LW.uMix1(sl,sh),sl,sh)
    if any(ch!=18 for ch in lab): info['why']='law leaves %s'%list(lab); return None
    U={k:uB(b) for k,b in cb.items()}; L={k:lB(b) for k,b in cb.items()}; d,why=szb(U,L,Fr(sh)); info['why']=why; info['m']=float(L[NM['N3']]/U[NM['N3']]) if U[NM['N3']]>0 else 0.0
    if d is None: return None
    if not (bnd_ok(U,L,d) and sz_ok(d,Fr(sh))): info['why']='rational check'; return None
    rows=', '.join(G.hull([regof[NM[n]]]+list(hds[NM[n]])) for n in ROWS)
    return '.phi { path := %s, exL := %s, shs := %s, rows := [%s], sl := %s, sh := %s, d := ⟨%s⟩ }'%(G.lpath(path),G.ilist(exl),json.dumps(gr['shs']),rows,num(sl),num(sh),', '.join(num(d[x]) for x in FL))
def tree(KM,K,O,env,path,sgn,DM,st):
    info={}; tx=try_phi(KM,K,O,env,path,sgn,info); st['n']+=1
    if tx: st['why'].append(info['why']); return '.leaf',[tx]
    if len(path)>=DM: st['open']=info.get('why'); return None
    best=None
    for ax in range(3):
        ch=[]
        for half in (False,True):
            e=[G.RT.cres(KM,ax,half,z) for z in env]; i2={}; t=try_phi(KM,K,O,e,path+[[ax,half]],sgn,i2); ch.append((e,t,i2.get('m',0.0)))
        key=(sum(1 for c in ch if c[1]),min(c[2] for c in ch))
        if best is None or key>best[0]: best=(key,ax,ch)
    ax,ch=best[1],best[2]; res=[]
    for half,(e,t,_) in zip((False,True),ch):
        r=('.leaf',[t]) if t else tree(KM,K,O,e,path+[[ax,half]],sgn,DM,st)
        if r is None: return None
        res.append(r)
    return '(.node %d %s %s)'%(ax,res[0][0],res[1][0]),res[0][1]+res[1][1]
def ppath(s): return [[int(x[0]),x[1]=='+'] for x in s.split(',') if x]
def const(d):
    m=d['module']; return 'MixTMCert%s.%s_data'%(m[len('MixTMCensus'):],d['cert'])
def one(d,k,DM,ks,K,O,n,o):
    t0=time.time(); sgn=1 if d['lift']=='A' else -1; ps=[]; ok=True; why=''; opn=[]
    for p in d.get('parts') or []:
        rec=p.get('record')
        if rec is None: ok=False; why='no record %s'%p.get('path'); break
        c=dict(pc=rec['box']['pc'],h=rec['box']['h'],x0=rec['seed']['x0'],y0=rec['seed']['Y0'],rR=rec['radii']['rR'],rI=rec['radii']['rI']); KM,OM,env=G.root_env(c,ks); st=dict(n=0,why=[],open=None); r=tree(KM,K,O,env,[],sgn,DM,st)
        if r is None:
            ok=False; why+='open %s: %s; '%(p.get('path'),st['open']); opn.append([p.get('path'),st['open'],max(c['rR'])/2**64])
            if os.environ.get('PHI_ALLPARTS')=='1': continue
            break
        ps.append(dict(path=ppath(p.get('path') or ''),rec=dict(box=dict(pc=c['pc'],h=c['h']),seed=dict(x0=c['x0'],Y0=c['y0']),radii=dict(rR=c['rR'],rI=c['rI'])),tree=r[0],leaves=r[1]))
    q=dict(open_parts=opn,ok=ok,cert=d['cert_id'],lift=d['lift'],module=d['module'],constant=const(d),W=d.get('W',192),K=k,why=why,parts=ps if ok else [],secs=round(time.time()-t0,1),n=n,census_sha256=d.get('census_sha256'),census_place=d.get('census_place')); o.write(json.dumps(q)+'\n'); o.flush(); print(n,d['cert_id'],d['lift'],ok,why,'parts',len(ps),'leaves',sum(len(p['leaves']) for p in ps),'phi',sum(1 for p in ps for t in p['leaves'] if t.startswith('.phi')),q['secs'],'s',flush=True)
def search():
    f,out,k,DM,n0,n1=AV[2],AV[3],int(AV[4]),int(AV[5]),int(AV[6]),int(AV[7]); o=open(out,'w'); ks=G.kits(64,192); K=ks[k]; O=G.C.rops(K)
    for n,d in enumerate(PA.rows(f)):
        if n0<=n<n1: one(d,k,DM,ks,K,O,n,o)
def lst():
    """list LIST.tsv OUT.jsonl K DMAX MOD REM [TLIM s]: rows 'n<TAB>file<TAB>row' with n % MOD == REM; stops after TLIM seconds; keys already in OUT are skipped"""
    L,out,k,DM,M,R=AV[2],AV[3],int(AV[4]),int(AV[5]),int(AV[6]),int(AV[7]); TL=float(AV[8]) if len(AV)>8 else 1e9; t0=time.time(); done=set()
    if os.path.exists(out):
        for l in open(out):
            try: done.add(json.loads(l)['n'])
            except Exception: pass
    want=[]
    for l in open(L):
        q=l.rstrip('\n').split('\t'); n=int(q[0])
        if n%M==R and n not in done: want.append((n,q[1],int(q[2])))
    ks=G.kits(64,192); K=ks[k]; O=G.C.rops(K); o=open(out,'a'); by={}
    for n,f,r in want: by.setdefault(f,{})[r]=n
    data={}
    for f in by:
        for i,d in enumerate(PA.rows(f)):
            if i in by[f]: data[by[f][i]]=d
    for n in sorted(data):
        if time.time()-t0>TL: break
        one(data[n],k,DM,ks,K,O,n,o)
if __name__=='__main__':
    PHM=E1.ph(); G=PHM.G
    if AV[1]=='search': search()
    elif AV[1]=='list': lst()
    elif AV[1]=='emit': import phi_emit_v1 as EMI; EMI.emit(G,AV[2:])
    elif AV[1]=='emit2': import phi_emit_v2 as EM2; EM2.emit(G,AV[2:])
    elif AV[1]=='emit3': import phi_emit_v3 as EM3; EM3.emit(G,AV[2:])
    elif AV[1]=='emit4': import phi_emit_v4 as EM4; EM4.emit(G,AV[2:])
