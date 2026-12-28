import sys,os,gzip; AVh=list(sys.argv); os.environ.setdefault('SZ_FACE','3'); _tx=open('@ROOT@/p31/creg/py/dv2_exact_v1.py').read(); sys.argv=['x','none']; exec(compile(_tx[:_tx.index("\nAV=AVw")],'dv2_exact_v1','exec'))
_ts=open('@ROOT@/p31/creg/py/sz_exact_v2face.py').read(); NS={'__name__':'szn'}; exec(compile(_ts[:_ts.index("\nif __name__=='__main__':")],'sz_exact_v2face','exec'),NS); sys.argv=AVh
RET=[(189,'r',176),(190,'r',168),(191,'*',183,189),(192,'*',187,189),(193,'*',191,191),(194,'*3',193,191,190),(195,'*',192,192),(196,'*3',195,192,190)]; _RS={}; ROWR=[35,36,64,65,66,176,194,196]
def stepsR(sgn,mode,ks):
    k=(sgn,mode,ks)
    if k not in _RS:
        stepsW(sgn,mode,ks,200,201); mv=lambda a,b: ['mul',['var',a],['var',b]]; _RS[k]=[dict(q) for q in _SB[k]]+[dict(slot=t[0],kind='rcp',x=t[2]) if t[1]=='r' else dict(slot=t[0],kind='ce',x=mv(t[2],t[3]) if t[1]=='*' else ['mul',['var',t[2]],mv(t[3],t[4])]) for t in RET]; assert [q['slot'] for q in _RS[k]]==list(range(14,197))
    return _RS[k]
def try_re(K,O,e9,path,sgn,info):
    ex=regs1(K,O,e9)
    if ex is None: info['why']='registers'; return None
    e14=list(e9)+ex; ref={i:cen(K,z) for i,z in enumerate(e14)}
    try: v=dict(ref); EL.run_pt(steps(sgn)[:21],v); vb=lambda s: v[P7.C0.index(s)] if s in P7.C0 else v[14+P7.BASE.index(s)]; md=P9.choose({n:vb(n) for n in ('r2','r3','a22','x2','x3','y2','y3','e3','f3','d12','d13','d23')})
    except Exception as e: info['why']='centre %r'%e; return None
    for tl,ks in (((1,0),(0,0)),((1,1),(0,0)),((0,0),(40,40))):
        mode=tuple(md)+tl; st=stepsR(sgn,mode,ks); rf=dict(ref)
        try: EL.run_pt(st,rf); gr=GR.grade_lean(st,14,rf,ix={i:0 for i in range(14)}); kins,regof=KC.compile_prog(gr['gsteps'],14); rgs,f,ff=TW.run_kins(K,O,list(e14),[tuple(x) for x in kins])
        except Exception as e: f=False; info['exc']=repr(e)
        if not f: info['why']='flag'; continue
        exl=gr['exlist']; hds={k:KG3.hd_of(K,O,rgs,regof,k) for k in ROWR}; cb={k:rcb(K,exl[k] if k<len(exl) else 0,hds[k]) for k in ROWR}; Lf=LFN[mode[0]]; mf=MFN[mode[1]]
        if any(lB(cb[k])<=0 for k in (IU[Lf],IVN.get(mf,IU[Lf]),176)): info['why']='slot holds 0'; continue
        q=cb[35]; sl,sh=EM.sqrt_lo(q[0]-1),EM.sqrt_hi(q[1]-1)
        if not EM.s_ok(q,sl,sh): info['why']='s bounds'; return None
        rX=cb[36]; lab=[int(x) for x in LW.lawLbl(rX,EM.ryof(rX,sl,sh),LW.uMix1(sl,sh),sl,sh)]; info['law']=lab
        if [x for x in lab if x!=18 and x not in NEVER]: info['why']='law leaves %s'%lab; return None
        if not all(cb[k][2]>0 or cb[k][3]<0 for k in (194,196)): info['why']='may be real'; continue
        info['why']='not real'; rows=', '.join(G.hull([regof[k]]+list(hds[k])) for k in ROWR)
        return '.re { path := %s, md := ⟨%d, %d, %d, %d, %d, %d, %d⟩, exL := %s, shs := %s, rows := [%s], sl := %s, sh := %s }'%(G.lpath(path),Lf,mf,mode[2],mode[3],mode[4],2**ks[0],2**ks[1],G.ilist(exl),json.dumps(gr['shs']),rows,num(sl),num(sh))
    return None
def z1leaf(K,O,e5,path,sgn,info):
    for nm,f in (('re',try_re),('dw',try_dw),('dv',try_dv)):
        i2={}; t=f(K,O,e5,path,sgn,i2); info[nm]=i2.get('why')
        if t: return t if t.startswith('.') else None
    return None
def hztree(KM,K,O,env,path,sgn,DM,st):
    e5=[T.ccast(KM,K,z) for z in env[:9]]; st['n']+=1; mt=G.try_m(K,O,e5,path,sgn)
    if mt: return '.leaf',['.dz (.a (%s))'%mt]
    i1={}; b=z1leaf(K,O,e5,path,sgn,i1); a=None
    if b:
        i2={}; a=NS['try_sz'](KM,K,O,env,path,sgn,i2); i1['sz']=i2.get('why')
        if a: return '.leaf',['.hz (%s) (%s)'%(a if a.startswith('.') else '.sz '+a,b)]
    st['last']=str(i1)[:300]
    if len(path)>=DM: return None
    for ax in ((2,0,1)[len(path)%3],):
        r=[]
        for h in (False,True):
            q=hztree(KM,K,O,[G.RT.cres(KM,ax,h,z) for z in env],path+[[ax,h]],sgn,DM,st)
            if q is None: return None
            r.append(q)
        return '(.node %d %s %s)'%(ax,r[0][0],r[1][0]),r[0][1]+r[1][1]
if __name__=='__main__':
    ks=G.kits(64,192); K=ks[5]; O=G.C.rops(K); f=AVh[1]; o=(gzip.open if AVh[2].endswith('.gz') else open)(AVh[2],'wt')
    MO,RE=(int(AVh[3]),int(AVh[4])) if len(AVh)>4 else (1,0)
    for il,l in enumerate(gzip.open(f,'rt') if f.endswith('.gz') else open(f)):
        if il%MO!=RE: continue
        d=json.loads(l); sgn=1 if d['lift']=='A' else -1; bad=0; nl=0
        for p in d['parts']:
            if p['kind']!='half': continue
            r=p['rec']; c=dict(pc=[int(x) for x in r['box']['pc']],h=[int(x) for x in r['box']['h']],x0=r['seed']['x0'],y0=r['seed']['Y0'],rR=[int(x) for x in r['radii']['rR']],rI=[int(x) for x in r['radii']['rI']]); NS['TOP'][0]=TOP[0]=c['pc'][2]+c['h'][2]>=1<<64; KM,OM,env=G.root_env(c,ks); st=dict(n=0); q=hztree(KM,K,O,env,[],sgn,4,st)
            if q is None: bad+=1; print('   OPEN',p['path'],st,flush=True); continue
            p.update(kind='hz',tree=q[0],leaves=q[1]); nl+=len(q[1])
        print(d['cert_id'],d['lift'],'half pieces',sum(x['kind'] in ('hz','half') for x in d['parts']),'leaves',nl,'open',bad,flush=True); d['form']='z' if not bad else d.get('form'); o.write(json.dumps(d)+'\n')
    o.close()
