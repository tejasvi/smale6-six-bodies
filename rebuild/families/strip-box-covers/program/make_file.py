"""make_file.py MODULE OUT: one Lean file of the strip covers.
data/files.tsv: file, form of the head (1 or 2), chart with the number of the part of the first coordinate, groups. A group is its path (two digits base 8 say: for each halving
2 * coordinate + side), then nothing: the search starts at this box; ':k': the search had started k halvings higher; '+a,b,..': it starts at the parts a, b, .. of the group;
'!' behind a start: where Q^3 is small the search may take all three cube roots at once (chart PiBRploS0 only)."""
import os,sys,collections
HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE); sys.setrecursionlimit(100000)
import strip_search as S
DATA=os.path.join(HERE,'..','data'); WORD=os.environ.get('STRIP_WORD','')     # one more word in the first line of the head comment
ONE=1<<40; R=446676598784
CHARTS={ # chart: name in the head, first coordinate up to, second up to, upper half of the last one too, depth of the search, imported module and its name space
'PiBCplxS0':('Cplx_s0',ONE,1<<38,True,40,'PiBCplxS0','SlicePiStripPath.PiBCplxS0'),
'PiBRnhiS0':('Rnhi_s0',ONE,R,False,36,'v1','SlicePiStripPathV1'),
'PiBRnhiS1':('Rnhi_s1',ONE,R,False,36,'PiBRnhiS1','SlicePiStripPath.PiBRnhiS1'),
'PiBRploS0':('Rplo_s0',ONE,R,False,36,'PiBRploS0','SlicePiStripPath.PiBRploS0'),
'PiBRmidS0':('Rmid_s0',962072674304,R,False,36,'PiBRmidS0D3','SlicePiStripPath.PiBRmidS0'),
'PiBRhiIu0':('Rhi_iu0',ONE,R,False,36,'PiBRhiIu0_g','SlicePiStripPath.PiBRhiIu0'),
'PiBRninfIu0':('Rninf_iu0',ONE,R,False,36,'PiBRninfIu0_g','SlicePiStripPath.PiBRninfIu0')}
PARTS=[137438953472,197568495616,257698037760,317827579904,377957122048,618475290624,858993459200,1099511627776]     # the chart PiBCplxS0 in seven parts q0 .. q6
def chart_of(tag):
    PL,_,q=tag.partition('q'); c=CHARTS[PL]; a=(PARTS[int(q)],PARTS[int(q)+1]) if q else (PARTS[0],c[1]); return PL,c,[*a,0,c[2],-ONE,ONE,-ONE,ONE if c[3] else 0]
def child(b,x):
    a,s=x//2,x%2; m=(b[2*a]+b[2*a+1])//2; c=list(b); c[2*a+(1-s)]=m; return c
def down(b,path):
    for x in path: b=child(b,int(x))
    return b
def code(ds):
    p=0
    for x in ds: p=8*p+x
    return p
lint=lambda x:'(%d)'%x if x<0 else '%d'%x
def group(name,PL,box,P):
    """the Lean text of one group; P: path of each piece from the box of the group, and its number"""
    L=['namespace '+name,'','noncomputable def ROOT : Box8 := Box8.mk '+' '.join(map(lint,box)),'']; at={}; kids=collections.defaultdict(set)
    for i,(n,N) in enumerate(P,1):
        L+=['theorem p%d : BoxClosedP_%s ROOT %d %d :='%(i,PL,len(n),code(n)),'  pieceClosed_%s ROOT %d %d %s (by decide +kernel)'%(PL,len(n),code(n),N),'']; at[n]=i
        for j in range(len(n)): kids[n[:j]].add(n[j])
    def glue(n):
        if n in at: return '%s.p%d'%(name,at[n])
        a,b=sorted(kids[n]); return '(glueP%d_%s %s.ROOT %d %d %s %s)'%(a//2,PL,name,len(n),code(n),glue(n+(a,)),glue(n+(b,)))
    return L+['end '+name,'','theorem %s : BoxClosed_%s %s :='%(name,PL,' '.join(map(lint,box))),'  boxClosed_of_P0_%s %s.ROOT %s'%(PL,name,glue(())),'','#print axioms '+name,'']
def main():
    mod,out=sys.argv[1],sys.argv[2]; row=None
    for l in open(os.path.join(DATA,'files.tsv')):
        if l.startswith(mod+'\t'): row=l.rstrip('\n').split('\t'); break
    if row is None: sys.exit('no line for '+mod)
    _,form,tag,groups=row; PL,c,root=chart_of(tag); groups=groups.split(' '); ch=S.Chart(os.path.join(DATA,'programs',PL+'.json')); first=mod[:-2] if mod.endswith(('D3','_g')) else mod; body=[]
    for g in groups:
        g,_,low=g.partition('+'); path,_,up=g.partition(':'); one='!' if g.endswith('!') else ''; path=path.rstrip('!'); up=up.rstrip('!'); box=down(root,path); P=[]
        for s in (low.split(',') if low else [one]):
            small=s.endswith('!'); s=s.rstrip('!'); t=S.Search(ch,c[4],small).build(down(box,s),d=int(up or 0)); P+=[(tuple(map(int,s))+n,N) for n,N in S.pieces(t)]
        body+=group('SgPiS_%s_%s'%(tag,path or 'r'),PL,box,sorted(P))
    if form=='2': head='rechunk v2; chart %s; %d packed groups). Pieces = unchanged Nat trees\n   from the shard modules (pistrip_shard_v1), re-based to each group root. -/'%(c[0],len(groups))
    else: head="rechunk; chart %s; group root '%s'; box %s). Pieces = unchanged Nat trees\n   from the shard modules (pistrip_shard_v1), re-based to this root. -/"%(c[0],path,box)
    N='Smale6AllMasses.CaseIpB2.'; T=['/- %s (%spistrip_prod_v1 %s'%(first,WORD,head),'','import CaseIpB2SlicePiSPath_'+c[5],'','set_option Elab.async false','','namespace '+N+'SlicePiStripProdV1','',
      'open '+N+'SlicePiStripDefs.'+PL,'open '+N+c[6],'']+body+['end '+N+'SlicePiStripProdV1','']
    os.makedirs(out,exist_ok=True); p=os.path.join(out,mod+'.lean'); q=os.path.join(out,'.%s.part%d'%(mod,os.getpid())); open(q,'w').write('\n'.join(T)); os.replace(q,p)
if __name__=='__main__': main()
