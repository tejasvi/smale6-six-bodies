"""make_sets.py PROGRAM PLAN DATA LANES : the way from the finished files G to `data/common-boxes.book.zst` (it was run once).

PLAN: one line a text: module TAB SHA-256 TAB a word TAB archive (.tar.zst) TAB name of the member. Every text is read, written again
by common_boxes.py and compared; what would not come out again goes as a finished text into DATA/rest.book.zst (there is none)."""
import sys,os,re,collections,subprocess,tarfile,hashlib,multiprocessing as mp,time
from array import array
sys.path.insert(0,sys.argv[1]); sys.dont_write_bytecode=True; sys.set_int_max_str_digits(0)
import common_boxes as C, book
PLAN,DATA,L=sys.argv[2],sys.argv[3],int(sys.argv[4]); IX=collections.defaultdict(list)
def load_index():
    for l in open(DATA+'/index.tsv'):
        a=l.rstrip('\n').split('\t'); q=a[0].split('.')
        if len(q)==3 and q[2].startswith('Data'): IX[q[1]].append(a)
CACHE={}
def package(b):
    if b not in CACHE:
        CACHE.clear(); by=collections.defaultdict(set)
        for a in IX[b]: by[(a[1],int(a[2]),int(a[3]))].add(int(a[4]))
        T=[]
        for (n,f,s),pl in by.items():
            with open(DATA+'/'+n,'rb') as h: h.seek(f); x=h.read(s)
            T+=[t for m,t in book.read_block(x,pl)]
        assert len(T)==len(IX[b])>0,(b,len(T)); CACHE[b]=C.Package(b,T)
    return CACHE[b]
def work(job):
    """share p of P of the wanted files of one archive"""
    a,want,p,P_=job; out=collections.defaultdict(list); bad=[]; left=dict(want); i=0; q=subprocess.Popen(['zstd','-dcq','--long=31',a],stdout=subprocess.PIPE)
    with tarfile.open(fileobj=q.stdout,mode='r|',bufsize=1<<22) as t:
        for e in t:
            t.members=[]; key=e.name if e.name in left else e.name[2:] if e.name.startswith('./') else e.name
            if key not in left or not e.isfile(): continue
            m,s=left[key]; raw=t.extractfile(e).read()
            if hashlib.sha256(raw).hexdigest()!=s: continue
            del left[key]; b=m.split('.')[1]; k=int(m.split('.')[2][1:])
            try: r=package(b).read(k,raw.decode())
            except Exception as x: r=None; bad.append((b,k,s,raw,repr(x)[:200]))
            else:
                if r is None: bad.append((b,k,s,raw,''))
            if r: out[b].append((k,s,r[0],[(e_[0],e_[1],e_[2],array('I',e_[3]),array('I',e_[4]),e_[5]) for e_ in r[1]]))
            if not left: break
    q.stdout.close(); q.wait(); return a,p,P_,dict(out),bad,len(left),list(left)[:2]
def jobs():
    arch=collections.OrderedDict()
    for l in open(PLAN): m,s,_,a,n=l.rstrip('\n').split('\t'); arch.setdefault(a,{})[n]=(m,s)
    out=[]
    for a,w in arch.items():
        P_=max(1,min(24,len(w)//1500)); ks=sorted(w); c=[ks[len(ks)*i//P_:len(ks)*(i+1)//P_] for i in range(P_)]
        out+=[(len(w)//P_,a,{x:w[x] for x in c[i]},i,P_) for i in range(P_)]
    out.sort(key=lambda x:-x[0]); return [x[1:] for x in out]
def pack(job):
    b,fs=job; fs.sort(key=lambda f:f[0]); d=C.write_block(b,[(k,h,[(e[0],e[1],e[2],list(e[3]),list(e[4]),e[5]) for e in en]) for k,s,h,en in fs]); return b,book.zstd(['-19','--long=27'],d),[(f[0],f[1]) for f in fs],len(d)
if __name__=='__main__':
    t0=time.time(); load_index(); got=collections.defaultdict(list); bad=[]; n=0
    with mp.Pool(L) as P:
        for a,p,P_,o,x,miss,some in P.imap_unordered(work,jobs(),chunksize=1):
            for b,v in o.items(): got[b]+=v; n+=len(v)
            bad+=[y[:4] for y in x]; print(time.strftime('%T',time.gmtime()),os.path.basename(a),p+1,'of',P_,'files',sum(map(len,o.values())),'not again',len(x),'not found',miss,some,[y[4] for y in x if y[4]][:2],flush=True)
        print('read',n,'not again',len(bad),collections.Counter(y[0] for y in bad).most_common(9),round(time.time()-t0),'s',flush=True)
        at=0; plain=0; ix=[]
        with open(DATA+'/common-boxes.book.zst','wb') as f:
            for b,z,ks,d in P.imap(pack,sorted(got.items())):
                f.write(z); plain+=d
                for pl,(k,s) in enumerate(ks): ix.append('P1CG.%s.G%d\tcommon-boxes.book.zst\t%d\t%d\t%d\t%s\n'%(b,k,at,len(z),pl,s))
                at+=len(z)
        r=0; rx=[]
        with open(DATA+'/rest.book.zst','wb') as f:
            for i in range(0,len(bad),64):
                q=[('P1CG.%s.G%d'%(b,k),x.decode()) for b,k,s,x in bad[i:i+64]]; z=book.write_block(q); f.write(z)
                for pl,(b,k,s,x) in enumerate(bad[i:i+64]): rx.append('P1CG.%s.G%d\trest.book.zst\t%d\t%d\t%d\t%s\n'%(b,k,r,len(z),pl,s))
                r+=len(z)
    open(DATA+'/index_boxes.tsv','w').writelines(sorted(ix)+sorted(rx)); print('SETS',len(ix),'files, choices',plain,'bytes, packed',at,'| rest',len(rx),'files',r,'bytes |',round(time.time()-t0),'s')
