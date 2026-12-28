import sys,os; AVd=list(sys.argv); _t=open('@ROOT@/p31/creg/py/sz_one_v1.py').read(); sys.argv=['x','none']; exec(compile(_t[:_t.index("\nAV=AVo")],'sz_one_v1','exec')); sys.argv=AVd
import creg_dv_v1 as DV, z1_twin_v1 as Z1
ROWSD=DV.ROWSD; NZ=(58,83,89,122,152,180,185,205,206); _SD={}
def stepsD(sgn):
    if sgn not in _SD: _SD[sgn]=[dict(q) for q in steps(sgn)[:182]]+[dict(slot=k,kind='rcp',x=t[1]) if t[0]=='r' else dict(slot=k,kind='ce',x=DV.js(t,SC)) for k,n,t in DV.TAIL]; assert [q['slot'] for q in _SD[sgn]]==list(range(14,226))
    return _SD[sgn]
def zb(cb,sg):
    b=lambda k: Z1.ofCB(cb[k]); a=cb[171]; o=Fr(1)
    return dict(C0=(Fr(-1),Fr(0),Fr(0)),C1=Z1.neg(b(199)),C3=b(210 if sg>0 else 211),C2=Z1.neg(b(217 if sg>0 else 218)),K1=b(219 if sg>0 else 220),SL=Z1.neg(b(200)),Lh=b(225),a3l=a[0] if sg>0 else -a[1],a3h=a[1] if sg>0 else -a[0],ol=cb[38][0],oh=cb[38][1],rh=o)
def cover_dv(Z,info=None):
    try: c,w=Z1.cover(Z)
    except OverflowError: return None,0.0
    return c,w
def seg_tx(c): return '['+', '.join('(%s, %d, %s, %s)'%(num(b),k,num(p),num(q)) for b,k,p,q in c)+']'
def try_dv(K,O,e9,path,sgn,info):
    ex=regs1(K,O,e9)
    if ex is None: info['why']='registers'; info['bad']=99.0; return None
    e14=list(e9)+ex; st=stepsD(sgn); ref={i:cen(K,z) for i,z in enumerate(e14)}; info['bad']=99.0
    try:
        EL.run_pt(st,ref); gr=GR.grade_lean(st,14,ref,ix={i:0 for i in range(14)}); kins,regof=KC.compile_prog(gr['gsteps'],14); rgs,f,ff=TW.run_kins(K,O,list(e14),[tuple(x) for x in kins])
    except Exception as e: f=False; info['exc']=repr(e)
    if not f: info['why']='flag'; return None
    exl=gr['exlist']; hds={k:KG3.hd_of(K,O,rgs,regof,k) for k in ROWSD}; cb={k:rcb(K,exl[k] if k<len(exl) else 0,hds[k]) for k in ROWSD}
    for k in NZ:
        if lB(cb[k])<=0: info['why']='slot %d holds 0'%k; info['bad']=50.0; return None
    r=cb[38]; sl,sh=EM.sqrt_lo(r[0]-1),EM.sqrt_hi(r[1]-1)
    if not EM.s_ok(r,sl,sh): info['why']='s bounds'; return None
    rX=cb[39]; lab=[int(x) for x in LW.lawLbl(rX,EM.ryof(rX,sl,sh),LW.uMix1(sl,sh),sl,sh)]; rest=[x for x in lab if x!=18 and x not in NEVER]; info['law']=lab
    if rest: info['why']='law leaves %s'%lab; info['bad']=60.0; return None
    cov=[]; bad=0.0; w=''
    for sg in (1,-1):
        Z=zb(cb,sg); c,x=cover_dv(Z)
        if c is None: bad+=1+min(9.0,float(Z['C3'][2])/(abs(complex(float(Z['C3'][0]),float(Z['C3'][1])))+1e-300))/10; w+=' (%+d) open at %.4g'%(sg,x)
        cov.append(c)
    if bad: info['bad']=bad; info['why']='cover'+w; return None
    info['bad']=0; info['why']='cover'; info['segs']=sum(len(c) for c in cov); rows=', '.join(G.hull([regof[k]]+list(hds[k])) for k in ROWSD)
    return '.dv { path := %s, exL := %s, shs := %s, rows := [%s], sl := %s, sh := %s, covp := %s, covm := %s }'%(G.lpath(path),G.ilist(exl),json.dumps(gr['shs']),rows,num(sl),num(sh),seg_tx(cov[0]),seg_tx(cov[1]))
def try_sz(KM,K,O,env,path,sgn,info):
    e5=[T.ccast(KM,K,z) for z in env[:9]]; mt=G.try_m(K,O,e5,path,sgn)
    if mt: info['bad']=0; info['why']='mass sign'; return '.a (%s)'%mt
    t=try_dv(K,O,e5,path,sgn,info)
    if t: return t
    i2={}; t=try_one(K,O,e5,path,sgn,i2)
    if t: info.update(bad=0,why='size cover'); return t
    return None
AV=AVd
if __name__=='__main__': exec(compile(_s[_i:],'sz_main','exec'))
