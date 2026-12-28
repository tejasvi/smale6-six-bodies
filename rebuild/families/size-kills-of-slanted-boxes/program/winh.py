import sys,json,glob,math,time,os,collections,multiprocessing as mp
import ball as B, kwrite as K, holes as HO
import f4
from f4 import S50,con
HAIR=1e-6
WT={}
if os.environ.get('WINDOWS'):
    for l in open(os.environ['WINDOWS']):
        a=l.rstrip('\n').split('\t')
        if len(a)>=7 and a[3].isdigit(): WT['%s_%s'%(a[0],a[1])]=[int(x) for x in a[3:7]]
def window(s):
    w=s.split()
    if len(w)==4: return [int(x) for x in w]
    if WT: return WT[s]
    a=s.split('_'); i2,i3,br=int(a[0]),int(a[1]),int(a[3]); r=[(math.exp(.04*i)*(1-HAIR),math.exp(.04*(i+1))*(1+HAIR)) for i in (i2,i3)]
    if br in (3,10): r=r[::-1]
    return [int(r[0][0]*2**64),int(r[0][1]*2**64)+1,int(r[1][0]*2**64),int(r[1][1]*2**64)+1]
def zz(R,c,d):
    m=B.table(c,d); return [B.comb(R.z[j],m,f4.nN(*R.rr[j])) for j in (1,2)]
def miss(z,w):
    k=lambda n: con(n,0,0)
    for n,t in enumerate((k(w[0]).sub(z[0]),z[0].sub(k(w[1])),k(w[2]).sub(z[1]),z[1].sub(k(w[3])))):
        if B.low(t)>0 and t.nmOK: return n
    return None
def inside(z,w):
    k=lambda n: con(n,0,0)
    return all(B.low(t)>0 for t in (z[0].sub(k(w[0])),k(w[1]).sub(z[0]),z[1].sub(k(w[2])),k(w[3]).sub(z[1])))
def spread(z,w):
    0
    o=[]
    for t,a,b in ((z[0],w[0],w[1]),(z[1],w[2],w[3])):
        dx,_=t.dg(); v=sum(abs(x) for x in dx[1:]); g=[abs(dx[1+i]) for i in range(3)]; o.append((2*v/(b-a),g.index(max(g)),t))
    m=max(o,key=lambda x:x[0]); return m[0],B.cut_axis(m[2])
def run(R,w,maxb,maxd=40):
    root=[]; st=collections.deque([((0,0,0),(S50,)*3,0,root)]); n=ok=out=0; ho=[]
    while st:
        c,d,dp,nd=st.popleft(); n+=1; ax=None; lft=[1,-1]; rl={1:None,-1:None}; z=zz(R,c,d); k=miss(z,w)
        if k is not None: nd[:]=['wl',k]; out+=1; continue
        ins=inside(z,w); sp,sx=(0,0) if ins else spread(z,w); full=n+len(st)>=maxb or dp>=maxd
        try:
            D=B.letters(R,c,d); a={s:B.rules(D,s) for s in (1,-1)}; rl={s:a[s][0] for s in (1,-1)}; lft=[s for s in (1,-1) if not a[s][0]]
            if not lft: nd[:]=['ho',rl[1],rl[-1]]; ok+=1; continue
            sk=all(HO.stuck(D,s) for s in lft)
            if full or (sk and ins): nd[:]=['ho',rl[1] or None,rl[-1] or None]; ho.append((c,d,lft)); continue
            if sk or sp>1: ax=sx
            else: ax=B.cut_axis(a[[s for s in lft if not HO.stuck(D,s)][0]][1])
        except B.Bad as e:
            if full: nd[:]=['ho',None,None]; ho.append((c,d,[1,-1])); continue
            ax=sx if sp>1 else B.cut_axis(e.args[1])
        except OverflowError:
            if full: nd[:]=['ho',None,None]; ho.append((c,d,[1,-1])); continue
            ax=sx if sp>1 else (0 if d[0]*R.h[0]>=d[1]*R.h[1] else 1)
        l,r=[],[]; nd[:]=['nd',ax,l,r]
        for q,x in ((-1,l),(1,r)): c2=list(c); d2=list(d); d2[ax]=(d[ax]+1)//2; c2[ax]=c[ax]+q*d2[ax]; st.append((tuple(c2),tuple(d2),dp+1,x))
    return n,ok,out,ho,root
def run1(R,w,maxb,maxd=40):
    root=[]; st=collections.deque([((0,0,0),(S50,)*3,0,root)]); n=ok=out=0; ho=[]
    while st:
        c,d,dp,nd=st.popleft(); n+=1; ax=None; lft=[1,-1]; rl={1:None,-1:None}; z=zz(R,c,d); k=miss(z,w)
        if k is not None: nd[:]=['wl',k]; out+=1; continue
        ins=inside(z,w); sp,sx=(0,0) if ins else spread(z,w); full=n+len(st)>=maxb or dp>=maxd
        try:
            D=B.letters(R,c,d); a={s:B.rules(D,s) for s in (1,-1)}; rl={s:a[s][0] for s in (1,-1)}; lft=[s for s in (1,-1) if not a[s][0]]
            if not lft: nd[:]=['ho',rl[1],rl[-1]]; ok+=1; continue
            sk=all(HO.stuck(D,s) for s in lft)
            if full or (sk and ins): nd[:]=['ho',rl[1] or None,rl[-1] or None]; return n,ok,out,[1],root
            if sk or sp>1: ax=sx
            else: ax=B.cut_axis(a[[s for s in lft if not HO.stuck(D,s)][0]][1])
        except B.Bad as e:
            if full: nd[:]=['ho',None,None]; return n,ok,out,[1],root
            ax=sx if sp>1 else B.cut_axis(e.args[1])
        except OverflowError:
            if full: nd[:]=['ho',None,None]; return n,ok,out,[1],root
            ax=sx if sp>1 else (0 if d[0]*R.h[0]>=d[1]*R.h[1] else 1)
        l,r=[],[]; nd[:]=['nd',ax,l,r]
        for q,x in ((-1,l),(1,r)): c2=list(c); d2=list(d); d2[ax]=(d[ax]+1)//2; c2[ax]=c[ax]+q*d2[ax]; st.append((tuple(c2),tuple(d2),dp+1,x))
    return n,ok,out,ho,root
def one(a):
    r,w,mb=a; t=time.time(); n,ok,out,ho,root=run(B.Rec(r),w,mb); return dict(rec=r['rec'],kind=r['kind'],sign=int(r['sign']),w=w,looked=n,closed=ok,outside=out,tree=root,holes=[dict(c=list(c),d=list(d),lifts=l) for c,d,l in ho],sec=round(time.time()-t,1))
op=lambda x: 'none' if not x else '(some %s)'%K.rl(tuple(x))
def tr(t):
    if t[0]=='wl': return '(.wl %d)'%t[1]
    return '(.lf %s %s)'%(op(t[1]),op(t[2])) if t[0]=='ho' else '(.nd %d %s %s)'%(t[1],tr(t[2]),tr(t[3]))
def order(t,c,d,out):
    0
    if t[0]=='wl': return
    if t[0]=='ho':
        for s,x in ((1,t[1]),(-1,t[2])):
            if not x: out.append((s,)+tuple(v for p in zip(c,d) for v in p))
        return
    ax=t[1]
    for q,x in ((-1,t[2]),(1,t[3])): c2=list(c); d2=list(d); d2[ax]=(d[ax]+1)//2; c2[ax]=c[ax]+q*d2[ax]; order(x,tuple(c2),tuple(d2),out)
def text(a):
    r,x=a; n=r['rec']; o=[]; order(x['tree'],(0,0,0),(S50,)*3,o); assert len(o)==sum(len(h['lifts']) for h in x['holes'])
    t=K.text(r,('lf',('M',(0,1024)),('M',(0,1024)))).split('\ndef t')[0]+'\ndef w%d : Win := ⟨%d, %d, %d, %d⟩\ndef t%d : TrW := %s\ntheorem c%d : chkW w%d r%d t%d bo1 = true := by decide +kernel\n'%((n,)+tuple(x['w'])+(n,tr(x['tree']),n,n,n,n))
    if not o: t+='theorem h%d : holesW t%d bo1 = [] := by decide +kernel\n'%(n,n)
    return n,t,o
def recs(DIR,PRE,W):
    J=[]
    for fn in glob.glob(DIR+'/'+PRE+'*.jsonl'):
        for i,l in enumerate(open(fn)):
            if i:
                r=json.loads(l)
                if r['rec'] in W: J.append(r)
    return sorted(J,key=lambda r:r['rec'])
if __name__=='__main__':
    if sys.argv[1]=='find':
        DIR,PRE,CE,OUT,NP,MB=sys.argv[2:8]; W={}
        for l in open(CE):
            a=l.rstrip('\n').split('\t')
            if a[0].isdigit(): W[int(a[0])]=window(' '.join(a[1:]).strip())
        J=recs(DIR,PRE,W); C={}; G=open(OUT,'w')
        with mp.get_context('fork').Pool(int(NP)) as P:
            for x in P.imap_unordered(one,[(r,W[r['rec']],int(MB)) for r in J]):
                G.write(json.dumps(x)+'\n'); G.flush(); k=C.setdefault(x['kind']+('+' if x['sign']>0 else '-'),[0]*6); h=len(x['holes']); k[0]+=1; k[1]+=h==0; k[2]+=h; k[3]+=sum(len(y['lifts'])==1 for y in x['holes']); k[4]+=x['looked']; k[5]+=x['outside']
        print('kind records | no hole | holes | holes with one lift only | boxes looked at | pieces outside the cell')
        for k in sorted(C): print(k,*C[k])
        print('all',*[sum(v[i] for v in C.values()) for i in range(6)])
    else:
        DIR,PRE,HF,OUT,NAME,PER=sys.argv[2:8]; H={}
        for l in open(HF): x=json.loads(l); H[x['rec']]=x
        J=recs(DIR,PRE,H); D=OUT+'/EKPW/'+NAME; os.makedirs(D,exist_ok=True); N=open(OUT+'/NAMES_%s.tsv'%NAME,'w'); G=open(OUT+'/HOLES_%s.tsv'%NAME,'w'); G.write('rec\tmodule\tlift\tc0\td0\tc1\td1\tc2\td2\n'); T=[text((r,H[r['rec']])) for r in J]; PER=int(PER); k=0
        for a in range(0,len(T),PER):
            me='EKPW.%s.B%04d'%(NAME,k); g=T[a:a+PER]; k+=1
            open(D+'/B%04d.lean'%(k-1),'w').write('import EKPS.WinV1\n\nset_option autoImplicit false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n\n/-! written by a program coreA/pole/winh.py: records of the pole chart, masses and sizes on a tree with the windows of the cell and with holes (EKPS.WinV1); the holes are for another leaf (EKPS.WinL1) -/\n\nnamespace %s\nopen EKPS EBLeaf.Fine\n\n'%me+'\n'.join(b[1] for b in g)+'\nend %s\n\n'%me+''.join('#print axioms %s.c%d\n'%(me,b[0]) for b in g))
            for b in g:
                N.write('%s\t%d\t%d\n'%(me,b[0],len(b[2])))
                for h in b[2]: G.write('%d\t%s\t%s\n'%(b[0],me,'\t'.join(str(v) for v in h)))
        print('records',len(J),'without a hole',sum(not t[2] for t in T),'holes',sum(len(t[2]) for t in T),'modules',k)
