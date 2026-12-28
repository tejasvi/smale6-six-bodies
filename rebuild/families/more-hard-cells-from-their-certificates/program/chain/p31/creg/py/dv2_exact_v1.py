import sys,os; AVw=list(sys.argv); _t2=open('@ROOT@/p31/creg/py/dv_exact_v1.py').read(); sys.argv=['x','none']; exec(compile(_t2[:_t2.index("\nAV=AVd")],'dv_exact_v1','exec')); sys.argv=AVw
import creg_dv2_v1 as DW, z1_twin_v3 as Z3, dz_prog_v9 as P9, dz_prog_v7 as P7
ROWSW=DW.ROWSW; TW_=DW.T_; MFN={'r13':1,'r12':2,'d23':3,'d12r':4,'d13r':5,'d12':6}; LFN={12:1,13:2,23:3}; IU={1:64,2:65,3:66}; IVN={3:66,4:64,5:65,6:64}; _SW={}; _SB={}
def stepsW(sgn,mode,ks,a,b):
    k0=(sgn,mode,ks)
    if k0 not in _SB:
        P=P9.build(mode,ks); assert P.ix['Gp_0m']==188; _SB[k0]=[dict(q) for q in steps(sgn)[:21]]+[dict(slot=35+i,kind='rcp',x=t[1]) if t[0]=='rcp' else dict(slot=35+i,kind='ce',x=P9.conv(t)) for i,(n,t) in enumerate(P.sl[:154])]; assert [q['slot'] for q in _SB[k0]]==list(range(14,189))
    k=k0+(a,b)
    if k not in _SW: _SW[k]=_SB[k0]+[dict(slot=q,kind='rcp',x={'$a':a,'$b':b}.get(t[1],t[1])) if t[0]=='r' else dict(slot=q,kind='ce',x=DW.js(t,SC)) for q,n,t in DW.TAIL]
    return _SW[k]
def zb3(cb,sg):
    b=lambda n: Z3.ofCB(cb[TW_[n+('p' if sg>0 else 'm')]]); a=cb[175]
    return dict(C0=Z3.neg(b('C0')),C1=Z3.neg(b('C1')),C3=b('C3'),C2=Z3.neg(b('C2')),K1=b('k'),E=Z3.neg(b('E')),a3l=a[0] if sg>0 else -a[1],a3h=a[1] if sg>0 else -a[0],ol=cb[35][0],oh=cb[35][1])
def run_dw(K,O,e14,ref0,sgn,mode,ks,a,b,info):
    st=stepsW(sgn,mode,ks,a,b); ref=dict(ref0)
    try:
        EL.run_pt(st,ref); gr=GR.grade_lean(st,14,ref,ix={i:0 for i in range(14)}); kins,regof=KC.compile_prog(gr['gsteps'],14); rgs,f,ff=TW.run_kins(K,O,list(e14),[tuple(x) for x in kins])
    except Exception as e: f=False; info['exc']=repr(e)
    if not f: return None
    exl=gr['exlist']; hds={k:KG3.hd_of(K,O,rgs,regof,k) for k in ROWSW}; cb={k:rcb(K,exl[k] if k<len(exl) else 0,hds[k]) for k in ROWSW}; return gr,regof,exl,hds,cb
NSEG=int(os.environ.get('DW_NSEG','40'))
def cov3(Z):
    try: return Z3.cover(Z,NMAX=NSEG)
    except (OverflowError,ZeroDivisionError): return None,0.0
def try_dw(K,O,e9,path,sgn,info):
    ex=regs1(K,O,e9)
    if ex is None: info['why']='registers'; info['bad']=99.0; return None
    e14=list(e9)+ex; ref={i:cen(K,z) for i,z in enumerate(e14)}; info['bad']=99.0
    try:
        v=dict(ref); EL.run_pt(steps(sgn)[:21],v); vb=lambda s: v[P7.C0.index(s)] if s in P7.C0 else v[14+P7.BASE.index(s)]; md=P9.choose({n:vb(n) for n in ('r2','r3','a22','x2','x3','y2','y3','e3','f3','d12','d13','d23')})
    except Exception as e: info['exc']=repr(e); info['why']='centre'; return None
    best=None
    for tl,ks in (((1,1),(0,0)),((0,0),(40,40))):
        mode=tuple(md)+tl; Lf=LFN[mode[0]]; mf=MFN[mode[1]]; NZW=(IU[Lf],IVN.get(mf,IU[Lf]),176); got={}; sel={}; why=''; bad=99.0
        for a,b in ((TW_['P0p'],TW_['P0m']),(TW_['P3p'],TW_['P3m'])):
            r=run_dw(K,O,e14,ref,sgn,mode,ks,a,b,info)
            if r is None: why='flag'; continue
            gr,regof,exl,hds,cb=r; z=[k for k in NZW if lB(cb[k])<=0]
            if z: why='slot %d holds 0'%z[0]; bad=50.0; break
            q=cb[35]; sl,sh=EM.sqrt_lo(q[0]-1),EM.sqrt_hi(q[1]-1)
            if not EM.s_ok(q,sl,sh): why='s bounds'; break
            rX=cb[36]; lab=[int(x) for x in LW.lawLbl(rX,EM.ryof(rX,sl,sh),LW.uMix1(sl,sh),sl,sh)]; rest=[x for x in lab if x!=18 and x not in NEVER]; info['law']=lab
            if rest: why='law leaves %s'%lab; bad=60.0; break
            nb=0.0; w=''
            for sg,c in ((1,a),(-1,b)):
                if sg in sel: continue
                Z=zb3(cb,sg); cv,x=cov3(Z)
                if cv is None: rl=lambda n: min(9.0,float(Z[n][2])/(abs(complex(float(Z[n][0]),float(Z[n][1])))+1e-300)); nb+=1+min(rl('C3'),rl('C0'))/10; w+=' (%+d) open at %.4g'%(sg,x)
                else: sel[sg]=c; got[sg]=cv
            why='cover'+w; bad=min(bad,nb)
            if len(sel)==2: break
        if len(sel)==2:
            a,b=sel[1],sel[-1]; r=run_dw(K,O,e14,ref,sgn,mode,ks,a,b,info)
            if r is None: continue
            gr,regof,exl,hds,cb=r; cov=[cov3(zb3(cb,sg))[0] for sg in (1,-1)]
            if any(c is None for c in cov) or any(lB(cb[k])<=0 for k in NZW): why='mixed normalisers'; bad=1.0
            else:
                info['bad']=0; info['why']='divided cover (stable)'; info['segs']=sum(len(c) for c in cov); info['mode']=mode; rows=', '.join(G.hull([regof[k]]+list(hds[k])) for k in ROWSW)
                q=cb[35]; sl,sh=EM.sqrt_lo(q[0]-1),EM.sqrt_hi(q[1]-1)
                return '.dw { path := %s, md := ⟨%d, %d, %d, %d, %d, %d, %d⟩, a := %d, b := %d, exL := %s, shs := %s, rows := [%s], sl := %s, sh := %s, covp := %s, covm := %s }'%(G.lpath(path),Lf,mf,mode[2],mode[3],mode[4],2**ks[0],2**ks[1],a,b,G.ilist(exl),json.dumps(gr['shs']),rows,num(sl),num(sh),seg_tx(cov[0]),seg_tx(cov[1]))
        if best is None or bad<best[0]: best=(bad,why)
        if why!='flag' and not why.startswith('slot'): break
    info['bad'],info['why']=best; return None
ONLY=os.environ.get('DW_ONLY')=='1'
def try_sz(KM,K,O,env,path,sgn,info):
    e5=[T.ccast(KM,K,z) for z in env[:9]]; mt=G.try_m(K,O,e5,path,sgn)
    if mt: info['bad']=0; info['why']='mass sign'; return '.a (%s)'%mt
    t=try_dw(K,O,e5,path,sgn,info)
    if t or ONLY: return t
    i2={}; t=try_dv(K,O,e5,path,sgn,i2)
    if t: info.update(bad=0,why='cover'); return t
    i2={}; t=try_one(K,O,e5,path,sgn,i2)
    if t: info.update(bad=0,why='size cover'); return t
    return None
AV=AVw
if __name__=='__main__': exec(compile(_s[_i:],'sz_main','exec'))
