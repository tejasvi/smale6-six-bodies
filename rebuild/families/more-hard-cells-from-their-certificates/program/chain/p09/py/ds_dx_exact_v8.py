import sys,os; AVw=list(sys.argv); _t2=open('@ROOT@/p31/creg/py/dv_exact_v1.py').read(); sys.argv=['x','none']; exec(compile(_t2[:_t2.index("\nAV=AVd")],'dv_exact_v1','exec')); sys.argv=AVw
sys.path.insert(0,'@ROOT@/p09/py'); import creg_dx_v4 as DX, z1_twin_v3 as Z3, ds_z1_twin_v9 as Z4, dz_prog_v9 as P9, dz_prog_v7 as P7
TX=DX.T_; MFN={'r13':1,'r12':2,'d23':3,'d12r':4,'d13r':5,'d12':6}; LFN={12:1,13:2,23:3}; _SX={}; _SB={}
def stepsX(sgn,mode,ks,md4):
    k0=(sgn,mode,ks)
    if k0 not in _SB:
        P=P9.build(mode,ks); assert P.ix['Gp_0m']==188; _SB[k0]=[dict(q) for q in steps(sgn)[:21]]+[dict(slot=35+i,kind='rcp',x=t[1]) if t[0]=='rcp' else dict(slot=35+i,kind='ce',x=P9.conv(t)) for i,(n,t) in enumerate(P.sl[:154])]; assert [q['slot'] for q in _SB[k0]]==list(range(14,189))
    k=k0+(md4,)
    if k not in _SX: _SX[k]=_SB[k0]+[dict(slot=q,kind='rcp',x=t[1]) if t[0]=='r' else dict(slot=q,kind='ce',x=DX.js(t,SC)) for q,n,t in DX.tail(*md4)[0]]
    return _SX[k]
def zbX(cb,sg,kk):
    s='p' if sg>0 else 'm'; b=lambda n: Z3.ofCB(cb[TX[n+s]]); a=cb[175]; k=cb[TX['kr'+s]]; o=cb[35]
    return dict(C0=Z3.neg(b('C0')),C1=Z3.neg(b('C1')),C3=b('C3'),A=b('Ax'),B=Z3.neg(b('be')),E=Z3.neg(b('Ex')),k1=k[0],k2=k[1],i1=k[2],i2=k[3],a3l=a[0] if sg>0 else -a[1],a3h=a[1] if sg>0 else -a[0],ol=o[0],oh=o[1],m1=cb[172][0],m2=cb[172][1],c3=1 if kk==0 else 0)
def margin(Z,x):
    c=lambda n: complex(float(Z[n][0]),float(Z[n][1])); r=lambda n: float(Z[n][2]); w=max(float(x),1e-3); best=99.0; o2=float(Z['o2']); lt=min(abs(c('B'))*o2/w+r('B')*o2/w,1.2*(abs(c('E'))+r('E'))**(1/3)*w*max(abs(float(Z['a3l'])+float(Z['ol'])*w),abs(float(Z['a3h'])+float(Z['oh'])*w))**(2/3))
    if Z['c3']: v=c('C0')+c('C1')*w+c('C3')*w**3; best=min(best,(r('C0')+r('C1')*w+r('C3')*w**3+lt)/(abs(v)+1e-300))
    ql=float(Z['a3l'])+float(Z['ol'])*w; qh=float(Z['a3h'])+float(Z['oh'])*w; o1,o3=float(Z['m1'])**3,float(Z['m2'])**3
    if ql>0 or qh<0: e=[o1/ql,o1/qh,o3/ql,o3/qh]; L,U=min(e),max(e); v=c('C0')+c('C1')*w+c('A')*(L+U)/2; best=min(best,(r('C0')+r('C1')*w+abs(c('A'))*(U-L)/2+r('A')*max(abs(L),abs(U))+lt)/(abs(v)+1e-300))
    return best
def run_dx(K,O,e14,ref0,sgn,mode,ks,md4,info):
    st=stepsX(sgn,mode,ks,md4); ref=dict(ref0); info['nrun']=info.get('nrun',0)+1; info['ff']=None
    try:
        EL.run_pt(st,ref); gr=GR.grade_lean(st,14,ref,ix={i:0 for i in range(14)}); kins,regof=KC.compile_prog(gr['gsteps'],14); rgs,f,ff=TW.run_kins(K,O,list(e14),[tuple(x) for x in kins]); info['ff']=ff
    except Exception as e: f=False; info['exc']=repr(e)
    if not f:
        try:
            q=KG3.hd_of(K,O,rgs,{0:ff[2]},0); c4=rcb(K,0,q); w=float(max(c4[1]-c4[0],c4[3]-c4[2])); m=abs(complex(float(c4[0]+c4[1]),float(c4[2]+c4[3]))); info['fb']=min(info.get('fb',99.0),80.0-10.0*ff[0]/len(kins)+min(9.0,w/(m+1e-300)))
        except Exception as e: info['exc2']=repr(e)
        return None
    exl=gr['exlist']; rs=sorted(set(DX.FIXK if md4[2]==1 else DX.FIX)|set(DX.dyn(LFN[mode[0]],MFN[mode[1]],*md4))); hds={k:KG3.hd_of(K,O,rgs,regof,k) for k in rs}; cb={k:rcb(K,exl[k] if k<len(exl) else 0,hds[k]) for k in rs}; return gr,regof,exl,hds,cb,rs
NSEG=int(os.environ.get('DX_NSEG','40')); TRY=((0,0),(1,0),(0,2),(1,2)); TL4=[tuple(int(c) for c in x.split(',')) for x in os.environ.get('DX_TL','1,0;0,0').split(';')]
def cov3(Z):
    try: return Z4.cover(Z,NMAX=NSEG)
    except (OverflowError,ZeroDivisionError): return None,0.0
def lawrest(cb,info):
    Q=cb[35]; sl,sh=EM.sqrt_lo(Q[0]-1),EM.sqrt_hi(Q[1]-1)
    if not EM.s_ok(Q,sl,sh): return None,None,'s bounds'
    rX=cb[36]; lab=[int(x) for x in LW.lawLbl(rX,EM.ryof(rX,sl,sh),LW.uMix1(sl,sh),sl,sh)]; rest=[x for x in lab if x!=18 and x not in NEVER]; info['law']=lab
    return sl,sh,('law leaves %s'%lab if rest else '')
def text(path,mode,ks,m4,gr,regof,exl,hds,rs,sl,sh,cv):
    rows=', '.join(G.hull([regof[k]]+list(hds[k])) for k in rs)
    return '.dx { path := %s, md := ⟨%d, %d, %d, %d, %d, %d, %d⟩, nw := ⟨%d, %d, %d⟩, exL := %s, shs := %s, rows := [%s], sl := %s, sh := %s, covp := %s, covm := %s }'%(G.lpath(path),LFN[mode[0]],MFN[mode[1]],mode[2],mode[3],mode[4],2**ks[0],2**ks[1],*m4,G.ilist(exl),json.dumps(gr['shs']),rows,num(sl),num(sh),seg_tx(cv[1]),seg_tx(cv[-1]))
rim=lambda c: float(c[3]-c[2])/(abs(float(c[2]+c[3]))+1e-300)
def scr(x): return x if x<=2 else min(9.0,2+.5*math.log2(x/2))
def try_dx(K,O,e9,path,sgn,info):
    ex=regs1(K,O,e9)
    if ex is None: info['why']='registers'; info['bad']=99.0; return None
    e14=list(e9)+ex; ref={i:cen(K,z) for i,z in enumerate(e14)}; info['bad']=99.0
    try:
        v=dict(ref); EL.run_pt(steps(sgn)[:21],v); vb=lambda s: v[P7.C0.index(s)] if s in P7.C0 else v[14+P7.BASE.index(s)]; md=P9.choose({n:vb(n) for n in ('r2','r3','a22','x2','x3','y2','y3','e3','f3','d12','d13','d23')})
    except Exception as e: info['exc']=repr(e); info['why']='centre'; return None
    best=None; KM1=(0,0,1)
    for tl in TL4:
        mode=tuple(md)+tl; ks=(0,0) if tl[0] else (40,40); info.pop('fb',None)
        r=run_dx(K,O,e14,ref,sgn,mode,ks,KM1,info); stop=False
        if r is None: why,bad='flag',info.get('fb',99.0)
        else:
            gr,regof,exl,hds,cb,rs=r; z=[k for k in [176]+DX.dyn(LFN[mode[0]],MFN[mode[1]],*KM1) if lB(cb[k])<=0]; sl,sh,w=lawrest(cb,info)
            if z: why,bad='slot %d holds 0'%z[0],50.0
            elif w: why,bad,stop=w,60.0,True
            else:
                kd={1:rim(cb[TX['krp']]),-1:rim(cb[TX['krm']])}; dead={sg:kd[sg]<1 and (cb[TX['kr'+c]][2]>0 or cb[TX['kr'+c]][3]<0) for sg,c in ((1,'p'),(-1,'m'))}
                if dead[1] and dead[-1]: info.update(bad=0,why='divided cover (number not real)',segs=0,mode=mode,m4=KM1); return text(path,mode,ks,KM1,gr,regof,exl,hds,rs,sl,sh,{1:[],-1:[]})
                why='cover ri %.3g %.3g'%(kd[1],kd[-1]); bad=2+(scr(kd[1])+scr(kd[-1]))/10
                if max(kd.values())<RMAX:
                    for kk in (0,2):
                        sel={}; done=False
                        for q in (0,1):
                            m4=(sel.get(1,q),sel.get(-1,q),kk); r=run_dx(K,O,e14,ref,sgn,mode,ks,m4,info)
                            if r is None: continue
                            gr,regof,exl,hds,cb,rs=r; z=[k for k in DX.dyn(LFN[mode[0]],MFN[mode[1]],*m4) if lB(cb[k])<=0]
                            if z: continue
                            nb=0.0; w=''; cv={}
                            for sg in (1,-1):
                                Z=zbX(cb,sg,kk); c,x=cov3(Z); cv[sg]=c
                                if c is None: mg=min(margin(Z,x),margin(Z,x*1.02+.01)); nb+=1+scr(min(kd[sg],mg))/10; w+=' (%+d) open at %.4g ri %.3g mg %.3g'%(sg,x,kd[sg],mg)
                                elif sg not in sel: sel[sg]=q
                            if nb<bad: why='cover'+w; bad=nb
                            if cv[1] is not None and cv[-1] is not None: info.update(bad=0,why='divided cover (scale-free)',segs=len(cv[1])+len(cv[-1]),mode=mode,m4=m4); return text(path,mode,ks,m4,gr,regof,exl,hds,rs,sl,sh,cv)
        if best is None or bad<best[0]: best=(bad,why)
        if stop or not (why.startswith('flag') or why.startswith('slot')): break
    info['bad'],info['why']=best; return None
ONLY=os.environ.get('DX_ONLY')=='1'; RMAX=float(os.environ.get('DX_RMAX','12'))
def try_sz(KM,K,O,env,path,sgn,info):
    e5=[T.ccast(KM,K,z) for z in env[:9]]; mt=G.try_m(K,O,e5,path,sgn)
    if mt: info['bad']=0; info['why']='mass sign'; return '.a (%s)'%mt
    t=try_dx(K,O,e5,path,sgn,info)
    if t or ONLY: return t
    i2={}; t=try_dv(K,O,e5,path,sgn,i2)
    if t: info.update(bad=0,why='cover'); return t
    i2={}; t=try_one(K,O,e5,path,sgn,i2)
    if t: info.update(bad=0,why='size cover'); return t
    return None
AV=AVw
if __name__=='__main__': exec(compile(_s[_i:],'sz_main','exec'))
