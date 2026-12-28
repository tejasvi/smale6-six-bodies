import sys, json, glob, os, time, multiprocessing as mp
import ball as B
WD=72
def kn(r): b='true' if int(r['sign'])>0 else 'false'; return {'A':'.A','B':'.B','C':'.C '+b,'D2':'.D2 '+b,'D1':'.D1 '+b}[r['kind']]
def pack(l):
    d={tuple(m):int(v) for m,v in l}; x=0
    for i,m in enumerate(B.TS6):
        v=d.get(m,0); assert 2*abs(v)+1<1<<WD; x|=(2*abs(v)+(v<0))<<(WD*i)
    return x
def si(v): return '⟨%s, %d⟩'%('true' if v<0 else 'false',abs(v))
def rl(x): return '(.M %s %s)'%(si(x[1][0]<<54),si(x[1][1]<<54)) if x[0]=='M' else '(.S %d %d %d %d)'%x[1:]
def tr(t): return '(.lf %s %s)'%(rl(t[1]),rl(t[2])) if t[0]=='lf' else '(.nd %d %s %s)'%(t[1],tr(t[2]),tr(t[3]))
def nb(t): return 1 if t[0]=='lf' else nb(t[2])+nb(t[3])
def z(l): return '['+', '.join('(%d)'%int(v) if int(v)<0 else str(int(v)) for v in l)+']'
def text(r,t):
    n=r['rec']; rad=[int(x['rad']) for x in r['X_full']]; o='def r%d : Rc := ⟨%s, %s, %s, %s, %s, %d, [%s]⟩\n'%(n,kn(r),z(r['pc']),z(r['h']),z(rad),z(rad),WD,', '.join('(%d, %d)'%(pack(x['re']),pack(x['im'])) for x in r['X_full']))
    return o+'def t%d : Tr := %s\ntheorem c%d : chk r%d t%d = true := by decide +kernel\n'%(n,tr(t),n,n,n)
def one(a):
    r,mb=a; t0=time.time(); R=B.Rec(r); t=B.tree(R,maxb=mb); return r['rec'],r['kind'],t,(text(r,t) if t else None),time.time()-t0
if __name__=='__main__':
    DIR,PRE,OUT,NP,MB,PER,NAME=sys.argv[1:8]; pick=sys.argv[8] if len(sys.argv)>8 else '1'; J=[]
    for fn in sorted(glob.glob(DIR+'/'+PRE+'*.jsonl'),key=lambda x:int(x.split('part')[-1].split('.')[0])):
        for i,l in enumerate(open(fn)):
            if i: J.append(json.loads(l))
    if pick.startswith('@'): w=set(int(x) for x in open(pick[1:]).read().split()); J=[r for r in J if r['rec'] in w]
    elif ',' in pick: w=set(int(x) for x in pick.split(',')); J=[r for r in J if r['rec'] in w]
    else: J=J[::int(pick)]
    D=OUT+'/EKPK/'+NAME; os.makedirs(D,exist_ok=True); N=open(OUT+'/NAMES_%s.tsv'%NAME,'w'); O=open(OUT+'/OPEN_%s.tsv'%NAME,'w'); buf=[]; k=0; nok=nbx=0
    def flush():
        global buf,k
        if not buf: return
        m='B%04d'%k; k+=1
        open(D+'/%s.lean'%m,'w').write('import EKPS.TreeV1\n\nset_option autoImplicit false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n\n/-! written by a program coreA/pole/kwrite.py: records of the pole chart that die by the masses and by sizes, both lifts (meaning: EKPS.chk_sound) -/\n\nnamespace EKPK.%s.%s\nopen EKPS EBLeaf.Fine\n\n'%(NAME,m)+'\n'.join(b[1] for b in buf)+'\nend EKPK.%s.%s\n\n'%(NAME,m)+''.join('#print axioms EKPK.%s.%s.c%d\n'%(NAME,m,b[0]) for b in buf))
        for b in buf: N.write('EKPK.%s.%s\t%d\t%s\t%d\n'%(NAME,m,b[0],b[2],b[3]))
        buf=[]
    with mp.get_context('fork').Pool(int(NP)) as P:
        for rec,kind,t,x,dt in P.imap(one,[(r,int(MB)) for r in J],1):
            if t is None: O.write('%d\t%s\t%.1f\n'%(rec,kind,dt)); O.flush(); continue
            nok+=1; nbx+=nb(t); buf.append((rec,x,kind,nb(t)))
            if len(buf)>=int(PER): flush()
    flush(); N.close(); O.close(); print('records',len(J),'with a tree',nok,'boxes',nbx,'modules',k)
