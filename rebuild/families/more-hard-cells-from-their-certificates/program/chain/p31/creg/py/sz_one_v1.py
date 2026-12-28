import sys,os; os.environ.setdefault('SZ_FACE','3'); AVo=list(sys.argv); _s=open('@ROOT@/p31/creg/py/sz_exact_v2face.py').read(); _i=_s.index("\nif __name__=='__main__':"); sys.argv=['x','none']; exec(compile(_s[:_i],'sz_exact_v1','exec')); sys.argv=AVo
sys.path.insert(0,'@ROOT@/p29/tools'); import tmfast_v5 as FT; FT.on(T)
NEVER=(0,1,4,5,8,9,12,13,2,10,16,17,19,22,26,27,31)
ROWS1=[38,39,58,83,89,122,152,171,177,178,180,181,183,184,185,188,189,190,193,194,195]; LR1=[r for r in LR if r[0]==LR[0][0]]; assert len(LR1)==2 and {q for _,_,d in LR1 for q,_ in d.values()}|set(LOW)|{38,39}==set(ROWS1)
_seg0=segOK
def segOK(R,a,b,kd):
    if kd!=4: return _seg0(R,a,b,kd)
    cT=(a,b,0*a,0*a); q=cA(R['a3'],cM(R['op'],cT)); return U2(cA(cM(R['K2'],cT),cN(R['K1'])))**3*b**6<L2(R['m5'])*L2(q)*L2(cA(R['H0'],cM(R['H1'],cT)))**3
_c=_s[_s.index("def cover(R):"):_s.index("num=X.num")]; assert _c.count("((0,2) if a==0 else (0,1,2,3))")==1
exec(compile(_c.replace("((0,2) if a==0 else (0,1,2,3))","((0,4,2) if a==0 else (0,1,2,3,4))"),'cover4','exec'))
def regs1(K,O,e9):
    st=[dict(slot=9,kind='rcp',x=2),dict(slot=10,kind='ce',x=['add',V(2),V(9)]),dict(slot=11,kind='ce',x=ONE)]; kins,regof=KC.compile_prog(st,9)
    try: rg,f,ff=TW.run_kins(K,O,list(e9),[tuple(x) for x in kins])
    except Exception: return None
    if not f: return None
    a,o=C.tget(O,rg,regof[10]),C.tget(O,rg,regof[11]); return [a,a,a,o,o]
def try_one(K,O,e9,path,sgn,info):
    ex=regs1(K,O,e9)
    if ex is None: info['why']='registers'; info['bad']=99.0; return None
    e14=list(e9)+ex; st=steps(sgn); ref={i:cen(K,z) for i,z in enumerate(e14)}; info['bad']=99.0
    try:
        EL.run_pt(st,ref); gr=GR.grade_lean(st,14,ref,ix={i:0 for i in range(14)}); kins,regof=KC.compile_prog(gr['gsteps'],14); rgs,f,ff=TW.run_kins(K,O,list(e14),[tuple(x) for x in kins])
    except Exception: f=False
    if not f: info['why']='flag'; return None
    exl=gr['exlist']; hds={k:KG3.hd_of(K,O,rgs,regof,k) for k in ROWS1}; cb={k:rcb(K,exl[k] if k<len(exl) else 0,hds[k]) for k in ROWS1}
    for k in LOW:
        if lB(cb[k])<=0: info['why']='slot %d holds 0'%k; info['bad']=50.0; return None
    r=cb[38]; sl,sh=EM.sqrt_lo(r[0]-1),EM.sqrt_hi(r[1]-1)
    if not EM.s_ok(r,sl,sh): info['why']='s bounds'; return None
    rX=cb[39]; lab=[int(x) for x in LW.lawLbl(rX,EM.ryof(rX,sl,sh),LW.uMix1(sl,sh),sl,sh)]; rest=[x for x in lab if x!=18 and x not in NEVER]; info['law']=lab
    if rest: info['why']='law leaves %s'%lab; info['bad']=60.0; return None
    cov=[]; bad=0.0; w=''
    for j,sg,d in LR1:
        Rr={n:(cb[q] if s>0 else cN(cb[q])) for n,(q,s) in d.items()}; c,x=cover(Rr)
        if c is None: bad+=1+sum(min(9.0,float((Rr[n][1]-Rr[n][0]+Rr[n][3]-Rr[n][2]))/(2*math.sqrt(float(U2(Rr[n])))+1e-300) if 0<U2(Rr[n])<1e300 else 1.0) for n in ('X1','V0','K2','X2'))/40; w+=' (%+d) open at %.4g'%(sg,x)
        cov.append((c,x))
    if bad: info['bad']=bad; info['why']='cover'+w; return None
    info['bad']=0; info['why']='cover'; info['segs']=sum(len(c) for c,_ in cov); rows=', '.join(G.hull([regof[k]]+list(hds[k])) for k in ROWS1); ctx=', '.join('([%s], %d)'%(', '.join('(%s, %d)'%(num(b),kd) for b,kd in c),tk) for c,tk in cov)
    return '.sz { path := %s, exL := %s, shs := %s, rows := [%s], sl := %s, sh := %s, cov := [%s] }'%(G.lpath(path),G.ilist(exl),json.dumps(gr['shs']),rows,num(sl),num(sh),ctx)
def try_sz(KM,K,O,env,path,sgn,info):
    e5=[T.ccast(KM,K,z) for z in env[:9]]; mt=G.try_m(K,O,e5,path,sgn)
    if mt: info['bad']=0; info['why']='mass sign'; return '.a (%s)'%mt
    return try_one(K,O,e5,path,sgn,info)
AV=AVo
if __name__=='__main__': exec(compile(_s[_i:],'sz_main','exec'))
