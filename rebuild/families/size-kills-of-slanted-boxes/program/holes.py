import sys, json, glob, time, multiprocessing as mp
import ball as B
from f4 import S50,ONE
def va(t):
    0
    dx,_=t.dg(); return dx[0],sum(abs(x) for x in dx[1:])+t.r
def stuck(D,sig):
    mu=D['mu'] if sig>0 else D['mu'].neg(); c,v=va(B.muli(mu).neg())
    r,w=va(mu)
    if abs(c)>.6*v or r+w<=0: return False
    if B.cj if False else False: pass
    M=D['M'].dg()[0][0]/2**64; m=r/2**64; k=D['k'].dg()[0][0]/2**64; N=abs(complex(*[y/2**64 for y in D['N'].c0()])); L=abs(complex(*[y/2**64 for y in D['L'].c0()])); sl=D['s'].dg()[0][0]; X,c5=B.x0(sl)
    if m<=0: return False
    return N**3*L*L*(m+M)>=(M*m+k)**3*.97 or (X/1024-1)*m>M*.97
def run(R,maxb):
    st=[((0,0,0),(S50,)*3,0)]; n=0; ok=0; ho=[]
    while st:
        c,d,dp=st.pop(); n+=1; ax=None; lft=[1,-1]
        try:
            D=B.letters(R,c,d); a={s:B.rules(D,s) for s in (1,-1)}; lft=[s for s in (1,-1) if not a[s][0]]
            if not lft: ok+=1; continue
            if all(stuck(D,s) for s in lft): ho.append((c,d,lft)); continue
            s=[s for s in lft if not stuck(D,s)][0]; ax=B.cut_axis(a[s][1])
        except B.Bad as e: ax=B.cut_axis(e.args[1])
        except OverflowError: ax=0 if d[0]*R.h[0]>=d[1]*R.h[1] else 1
        if n+len(st)>=maxb or dp>=36: ho.append((c,d,lft)); continue
        for q in (-1,1): c2=list(c); d2=list(d); d2[ax]=(d[ax]+1)//2; c2[ax]=c[ax]+q*d2[ax]; st.append((tuple(c2),tuple(d2),dp+1))
    return n,ok,ho
def one(a):
    r,mb=a; t=time.time(); n,ok,ho=run(B.Rec(r),mb); return dict(rec=r['rec'],kind=r['kind'],sign=int(r['sign']),looked=n,closed=ok,holes=[dict(c=list(c),d=list(d),lifts=l) for c,d,l in ho],sec=round(time.time()-t,1))
if __name__=='__main__':
    DIR,PRE,LS,OUT,NP,MB=sys.argv[1:7]; W=set(int(x) for x in open(LS).read().split()); J=[]
    for fn in glob.glob(DIR+'/'+PRE+'*.jsonl'):
        for i,l in enumerate(open(fn)):
            if i:
                r=json.loads(l)
                if r['rec'] in W: J.append(r)
    J.sort(key=lambda r:r['rec']); G=open(OUT+'/holes.jsonl','w'); C={}
    with mp.get_context('fork').Pool(int(NP)) as P:
        for x in P.imap_unordered(one,[(r,int(MB)) for r in J]):
            G.write(json.dumps(x)+'\n'); G.flush(); k=C.setdefault(x['kind']+('+' if x['sign']>0 else '-'),[0]*6); h=len(x['holes']); k[0]+=1; k[1]+=h==0; k[2]+=h; k[3]+=h==1; k[4]+=sum(len(y['lifts'])==1 for y in x['holes']); k[5]+=x['looked']
    print('kind records | no hole | holes | records with one hole | holes with one lift only | boxes looked at')
    for k in sorted(C): print(k,*C[k])
    print('all',*[sum(v[i] for v in C.values()) for i in range(6)])
