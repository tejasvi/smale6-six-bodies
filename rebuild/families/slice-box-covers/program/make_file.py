"""make_pack_v1.py MODULE OUT: one packed file of the slice covers, out of data/modules.tsv (module, way, pieces of at most, mode, family, chart, groups) and data/settings.tsv (family, sid -> pick, depth)"""
import os,sys,re,importlib.util
HERE=os.path.dirname(os.path.abspath(__file__)); GEN=os.environ.get('SLICE_GEN',os.path.join(HERE,'gen')); DATA=os.environ.get('SLICE_DATA',os.path.join(HERE,'..','data')); sys.setrecursionlimit(100000)
WORD=os.environ.get('SLICE_WORD','')      # one more word in the first line of the head comment
def load(n):
    s=importlib.util.spec_from_file_location(n,os.path.join(GEN,n+'.py')); m=importlib.util.module_from_spec(s); s.loader.exec_module(m); return m
SH=load('gbip_shard_v13'); PL=load('gbip_plan_v3'); S2=SH.S2
lint=lambda x:'(%d)'%x if x<0 else '%d'%x
def digits(d,p):
    r=[]
    for _ in range(d): r.append(p%8); p//=8
    return tuple(r[::-1])
def code_p(ds):
    p=0
    for x in ds: p=8*p+x
    return p
def box_of(code,ds):
    b=list(PL.root_of_code(code))
    for x in ds: b=PL.child(b,x)
    return b
_built={}
def builder(fam,chart,pick,maxd,npiece):
    """the search of the given family with the settings of the shard (the choice is that of build_and_emit)"""
    base='Q' if fam[0]=='Q' else 'P'; root=PL2.root_of(base,chart)
    if fam=='P': c=SH.builders().BuilderPF
    elif fam=='Q': c=SH.builders().BuilderQF
    elif fam=='P11': c=SH.builders11().BuilderP11F
    else: raise SystemExit('family '+fam)
    return c(chart,root,pick=pick,maxd=maxd,npiece=npiece,max_leaves=10**7,max_fails=2048)
PL2=SH.PL
def pieces_of(fam,chart,code,path,box,s):
    """pieces of the tree over box: path of the piece from the root of the chart -> (leaves, number that codes the tree)"""
    b=builder(fam,chart,s[0],s[1],s[2]); t=b.build(box)
    if t is None or b.fails: raise SystemExit('open part in %s_%s'%(code,''.join(map(str,path))))
    if fam[0]=='Q': t=SH.norm_kills(t)
    r={}
    def walk(n):
        if n[0]=='piece': r[path+digits(n[1],n[2])]=(S2.nleaves(n[3]),hex(S2.encode(n[3])[0]))
        else: walk(n[4]); walk(n[5])
    walk(S2.cut(t,s[2])); return r
def group(fam,chart,sid,SET,prefix):
    F=SH.FAM[fam]; X=SH.LEAN_CHART[chart]; code,p=sid.split('_',1); q=tuple(int(x) for x in p) if p!='r' else (); G=box_of(code,q); P={}
    inside=[q] if (fam,sid) in SET else [q[:i] for i in range(len(q)+1) if (fam,code+'_'+''.join(map(str,q[:i]))) in SET]
    if inside: P=pieces_of(fam,chart,code,q,G,SET[fam,code+'_'+''.join(map(str,inside[0]))])
    else:
        for (f,s) in sorted(SET):
            if f==fam and s.startswith(sid): ds=tuple(int(x) for x in s.split('_',1)[1]); P.update(pieces_of(fam,chart,code,ds,box_of(code,ds),SET[f,s]))
    kids={}
    for n in P:
        for i in range(len(q),len(n)): kids.setdefault(n[:i],set()).add(n[i])
    S=prefix+X+'_'+sid; L=['namespace '+S,'','noncomputable def ROOT : Box8 := Box8.mk '+' '.join(lint(x) for x in G),'']; name={}; k=[0]; lv=[0]
    def put(n):
        if n in P:
            k[0]+=1; r=n[len(q):]; d,c=len(r),code_p(r); L.extend(['theorem p%d : %s%s ROOT %d %d :='%(k[0],F['BP'],X,d,c),'  %s%s ROOT %d %d %s (by decide +kernel)'%(F['PC'],X,d,c,P[n][1]),'']); name[n]='p%d'%k[0]; lv[0]+=P[n][0]; return
        for x in sorted(kids[n]): put(n+(x,))
    put(q)
    def glue(n):
        if n in P: return S+'.'+name[n]
        a,b=sorted(kids[n]); r=n[len(q):]; return '(%s%d_%s %s.ROOT %d %d %s %s)'%(F['GL'],a//2,X,S,len(r),code_p(r),glue(n+(a,)),glue(n+(b,)))
    L+=['end '+S,'','theorem %s : %s%s %s :='%(S,F['BC'],X,' '.join(lint(x) for x in G)),'  %s%s %s.ROOT %s'%(F['TOP'],X,S,glue(q)),'','#print axioms '+S]
    return L,lv[0]
def main():
    mod,out=sys.argv[1],sys.argv[2]; row=None
    for l in open(os.path.join(DATA,'modules.tsv')):
        if l.startswith(mod+'\t'): row=l.rstrip('\n').split('\t'); break
    if not row: sys.exit('no line for '+mod)
    _,way,LP,mode,fam,chart,prefix,sids=row; sids=sids.split(' '); SET={}
    for l in open(os.path.join(DATA,'settings.tsv')):
        a=l.rstrip('\n').split('\t')
        if a[0]==fam: SET[a[0],a[1]]=(a[2],int(a[3]),int(a[4]))
    F=SH.FAM[fam]; bodies=[]; leaves=0; pout=0
    for s in sids:
        b,n=group(fam,chart,s,SET,prefix); leaves+=n
        if way=='2': b,_,c,_=load_once('gbip_pack_v2').recut_body(b,int(LP),mode); pout+=c
        elif way=='1r': b,_=load_once('gbip_recut_v1').recut_body(b,int(LP),mode)
        bodies.append('\n'.join(b))
    imps=['import '+F['import']]
    if way=='2':
        if mode=='kp': imps=['import CaseIpB2SliceKPieceV1']+imps
        T=['/- %s (%sgbip_pack_v2, LP %s %s): %d %s:%s bodies, %d leaves, %d pieces; first %s'%(mod,WORD,LP,mode,len(sids),fam,chart,leaves,pout,sids[0]),'   last %s. -/'%sids[-1],'']
    else:
        if way=='1r' and mode=='kp': imps=['import CaseIpB2SliceKPieceV1']+imps
        code=sids[0].split('_')[0]; T=['/- %s (%sgbip_pack_v1): %d re-chunked groups of %s:%s code %s, %d leaves; group bodies'%(mod,WORD,len(sids),fam,chart,code,leaves),'   verbatim from gbip_rechunk_v2 modules (first %s, last %s). -/'%(sids[0],sids[-1]),'']
    T+=imps+['','set_option Elab.async false','','namespace '+SH.NS,'']+['open '+o for o in F['opens']]+['','\n\n'.join(bodies),'','end '+SH.NS,'']
    os.makedirs(out,exist_ok=True); p=os.path.join(out,mod+'.lean'); q=os.path.join(out,'.%s.part%d'%(mod,os.getpid())); open(q,'w').write('\n'.join(T)); os.replace(q,p)
_m={}
def load_once(n):
    if n not in _m: _m[n]=load(n)
    return _m[n]
if __name__=='__main__': main()
