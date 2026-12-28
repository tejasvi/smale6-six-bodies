import os
for k in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS'): os.environ[k]='1'
import sys, json, time, math, glob, multiprocessing as mp

import f4
from f4 import T4,con,inv,ONE,tube,S50,MON
TS6=[(0,0,0),(1,0,0),(0,1,0),(0,0,1)]
PR=[]
for dg in range(2,7):
    for a in range(dg,-1,-1):
        for b in range(dg-a,-1,-1):
            c=dg-a-b; TS6.append((a,b,c))
IX={m:i for i,m in enumerate(TS6)}
for m in TS6[4:]:
    a,b,c=m
    if a: l=(a-1,b,c); g=(1,0,0)
    elif b: l=(a,b-1,c); g=(0,1,0)
    else: l=(a,b,c-1); g=(0,0,1)
    PR.append((IX[g],IX[l]))
def ism(a,p,q): return T4(p*a.x-q*a.y,p*a.y+q*a.x,(abs(p)+abs(q))*a.m,(abs(p)+abs(q))*a.r,a.ok)
def scl(a,e,f):
    s=abs(e)+abs(f); return T4(f4.red(e*a.x-f*a.y),f4.red(e*a.y+f*a.x),((s*a.m)>>64)+1,((s*a.r)>>64)+51,a.ok and s*a.m<=f4.P124)
def comb(cs,mons,r=0):
    s=None
    for (p,q),m in zip(cs,mons):
        if p or q: t=ism(m,p,q); s=t if s is None else s.add(t)
    return scl(s,1,0).wide(r)
def conj(a): return T4(a.x,-a.y,a.m,a.r,a.ok)
def muli(a): return T4(-a.y,a.x,a.m,a.r,a.ok)
def lin(i,c,d):
    xs=[0]*35; xs[0]=c; xs[1+i]=d; return tube(xs,[0]*35,0)
def table(c,d):
    m=[ONE]+[lin(i,c[i],d[i]) for i in range(3)]
    for a,b in PR: m.append(m[a].mul(m[b]))
    return m
def ai(s,k=3):
    0
    x,y=s.c0(); n2=x*x+y*y
    if n2==0: return ONE
    q=lambda v: (1 if v>0 else -1)*((abs(v)<<128)//n2); n=con(q(x),q(-y),0)
    for _ in range(k): n=n.mul(ONE.nsm(2).sub(s.mul(n)))
    return T4(n.x,n.y,n.m,0,n.ok)
class Bad(Exception): pass
def iv(s,w,k=3):
    r=inv(s,ai(s,k))
    if not r.ok: raise Bad('inverse '+w,s)
    return r
def low(a):
    0
    dx,_=a.dg(); s=sum(x if x>=0 else -x-1 for x in dx); return 2*max(dx[0],0)-s-35-a.r
def cub(a): return a.mul(a).mul(a)
class Rec:
    def __init__(s,r):
        s.kind=r['kind']; s.sg=int(r['sign']); s.pc=[int(x) for x in r['pc']]; s.h=[int(x) for x in r['h']]; s.z=[]; s.rr=[]
        for x in r['X_full']:
            c=[[0,0] for _ in TS6]
            for m,v in x['re']: c[IX[tuple(m)]][0]=int(v)
            for m,v in x['im']: c[IX[tuple(m)]][1]=int(v)
            s.z.append([tuple(t) for t in c]); s.rr.append((int(x['rad_re'] if 'rad_re' in x else x.get('radius_re',x.get('rad',0))),int(x['rad_im'] if 'rad_im' in x else x.get('radius_im',x.get('rad',0)))))
def ps(R, m):
    x, y, q = (comb([(R.pc[i], 0)] + [(R.h[i] if j == i else 0, 0) for j in range(3)], m) for i in range(3)); u1, u2, v1, v2, w1, w2, A, B_, C = R.dir
    X = x.add(ism(y.mul(y), A, 0)).add(ism(y.mul(q), B_, 0)).add(ism(q.mul(q), C, 0)); return ism(X, u1, u2).add(ism(y, v1, v2)).add(ism(q, w1, w2)), ism(q, 64, 0)
def letters(R,c,d):
    0
    m=table(c,d); p,s=ps(R,m); z=[comb(R.z[j],m,f4.nN(*R.rr[j])) for j in range(8)]
    k=R.kind; sg=(lambda t:t) if R.sg>0 else (lambda t:t.neg()); r2,r3,z0=z[1],z[2],z[0]
    p2=p.mul(p); LL=ONE.add(p2); MM=ONE.sub(p2); iL=iv(LL,'L'); iM=iv(MM,'M'); g=MM.mul(iL); x2=g.mul(g); a22=LL.mul(iM); a22=a22.mul(a22); w=iL.mul(iL).nsm(4); x3=z0.mul(z0)
    c7,c5,c6=cub(z[7]).mul(w),cub(z[5]).mul(ONE.sub(x3)),cub(z[6]).mul(x2.sub(x3))
    if k in 'AB': p3=p2.mul(p); p4=p2.mul(p2); p8=p4.mul(p4); p9=p8.mul(p)
    if k!='B': ip=iv(p,'p')
    if k=='A': f=z[4]; c12,c13,c23=p8.mul(c7),p9.mul(c5),c6; e3=p9.mul(cub(z[3])); e=p3.mul(z[3]); i3=iv(cub(z[3]),'z3^3'); Sm=r2.mul(c7).mul(ip).add(r3.mul(c5)).mul(i3)
    else:
        if k=='B': e=z[3]; f=p3.mul(z[4]); c12,c13,c23=p8.mul(c7),c5,p9.mul(c6)
        elif k=='C': e=sg(z0).add(p2.mul(z[3])); f=z[4]; c12,c13,c23=ip.mul(c7),cub(ip).mul(c5),c6
        elif k=='D2': e=z[3]; f=sg(LL.mul(z0)).add(p2.mul(z[4])).mul(iM); c12,c13,c23=ip.mul(c7),c5,cub(ip).mul(c6)
        else: e=z[3]; f=sg(LL.mul(z[3])).add(p2.mul(z[4])).mul(iM); i2=ip.mul(ip); c12,c13,c23=i2.mul(i2).mul(c7),c5,c6
        e3=cub(e); Sm=r2.mul(c12).add(r3.mul(c13)).mul(iv(e3,'e^3'))
    if k=='D1' and R.sg>0:
        dF=p2.mul(z[3].nsm(2).add(z[4])).mul(iM).mul(f.mul(f).add(f.mul(e)).add(e.mul(e)))
    else: dF=cub(f).sub(e3)
    mu=r2.add(a22).mul(c12).add(r3.mul(c13)).sub(r3.mul(a22).mul(c23)).mul(iv(dF,'f^3-e^3')); L=mu.add(Sm)
    ef=e.mul(iv(f,'f')); N=ONE.add(r2.mul(ef.mul(ef))).add(r3.mul(e.mul(e)))
    return dict(mu=mu,N=N,L=L,M=ONE.add(r2).add(r3),k=r2.add(r3).add(r2.mul(r3)),s=s)
def x0(sl):
    0
    s=sl/2**64; c5=math.ceil((1+s*s)/s*1024+1); X=max(1024,-(-16*c5//19),1252)
    while 64*(1024*X+c5*c5)>147*X*X or 343*X*X<536870912: X+=1
    return X,c5
def hp(mu,sig):
    0
    b=(-9.,None,None); dx,dy=mu.dg()
    zc=complex(dx[0],dy[0]); a=abs(zc)+1e-300; best=[]
    for w in ([1j,-1j,-sig]+[complex(-sig*math.cos(t),v*math.sin(t)) for t in (.4,.8,1.2) for v in (1,-1)]):
        if (w*zc).real>0: best.append(((w*zc).real,w))
    best.sort(key=lambda t:-t[0])
    for _,w in best[:4]:
        W=(int(round(w.real*1024)),int(round(w.imag*1024))); t=scl(mu,W[0]<<54,W[1]<<54); v=low(t)/a
        if v>b[0]: b=(v,W,t)
        if v>0: break
    return b
def cut_axis(t):
    0
    dx,_=t.dg(); v=[0,0,0]
    for m,x in zip(MON,dx):
        for i in range(3):
            if m[i]: v[i]+=abs(x)
    return max(range(3),key=lambda i:v[i])
def rules(D,sig,want=None):
    0
    mu=D['mu'] if sig>0 else D['mu'].neg(); v,W,t=hp(D['mu'],sig)
    if v>0 and t.nmOK: return ('M',W),None
    sl=D['s'].dg()[0]; sl=2*sl[0]-sum(abs(x) for x in sl)-D['s'].r-1; X,c5=x0(sl); M=D['M']; tx=M.nsm(1024).sub(mu.nsm(X-1024)); rx=low(tx)
    try:
        G=M.mul(mu).add(D['k']); iG=iv(G,'G'); N,L=D['N'],D['L']; nn=N.mul(conj(N)); ll=L.mul(conj(L)); c=abs(complex(*[y/2**64 for y in N.c0()])); K=max(1,int(round(1024/c))); K2=-(-1024*1024//K)
        NB=scl(nn,K<<53,0).add(con(K2<<53,0,0)); r=cub(NB).mul(ll).mul(mu.add(M)).mul(cub(iG)); tr=ONE.sub(r); q=low(tr)/2**64
    except Bad as e: tr=e.args[1]; q=-9.; NB=None
    s=D['s']; ss=s.nsm(c5).sub(ONE.add(s.mul(s)).nsm(1024))
    if q>0 and rx>=0 and tr.nmOK and tx.nmOK and low(ss)>=0 and X>=1024 and 16*c5<=19*X and 64*(1024*X+c5*c5)<=147*X*X and 343*X*X>=536870912 and K*K2>=1048576: return ('S',X,c5,K,K2),None
    return None,(t if t is not None and (v>-1.2 or NB is None) else (tx if rx<0 and q>0 else tr)),v,q,rx/2**74
def solve(R,maxb=200,maxd=30):
    todo=[((0,0,0),(S50,)*3,0)]; n=0; lv=[]; op=[]
    while todo:
        c,d,dp=todo.pop(); n+=1; ax=None
        try:
            D=letters(R,c,d); a=rules(D,1); b=rules(D,-1);
            if a[0] and b[0]: lv.append((c,d,a[0],b[0])); continue
            ax=cut_axis(a[1] if a[0] is None else b[1]); why=(a if a[0] is None else b)[2:]
        except Bad as e: ax=cut_axis(e.args[1]); y=muli(e.args[1]); why=e.args[0];
        if n+len(todo)>=maxb or dp>=maxd or d[ax]<=2: op.append((c,d,why)); continue
        for sgn in (-1,1): c2=list(c); d2=list(d); d2[ax]=d[ax]//2; c2[ax]=c[ax]+sgn*d2[ax]; todo.append((tuple(c2),tuple(d2),dp+1))
    return n,lv,op
def tree(R,c=(0,0,0),d=(S50,)*3,dp=0,cnt=None,maxb=200,maxd=30):
    0
    cnt=cnt if cnt is not None else [0]; cnt[0]+=1
    if cnt[0]>maxb or dp>maxd: return None
    try:
        D=letters(R,c,d); a=rules(D,1); b=rules(D,-1)
        if a[0] and b[0]: return ('lf',a[0],b[0])
        ax=cut_axis(a[1] if a[0] is None else b[1])
    except Bad as e: ax=cut_axis(e.args[1])
    o=[]
    for sgn in (-1,1):
        c2=list(c); d2=list(d); d2[ax]=(d[ax]+1)//2; c2[ax]=c[ax]+sgn*d2[ax]; s=tree(R,tuple(c2),tuple(d2),dp+1,cnt,maxb,maxd)
        if s is None: return None
        o.append(s)
    return ('nd',ax,o[0],o[1])
def one(a):
    r,maxb=a; t=time.time(); R=Rec(r); n,lv,op=solve(R,maxb); w={}
    for _,_,x,y in lv: k=x[0]+y[0]; w[k]=w.get(k,0)+1
    return dict(rec=r['rec'],kind=r['kind']+('' if r['kind'] in 'AB' else '+' if int(r['sign'])>0 else '-'),n=n,closed=len(lv),open=len(op),w=w,why=[str(o[2]) for o in op[:3]],t=round(time.time()-t,2),lv=[(c,d,x,y) for c,d,x,y in lv] if not op else [])
if __name__=='__main__':
    DIR,PRE,OUT,NP,MAXB=sys.argv[1:6]; pick=sys.argv[6] if len(sys.argv)>6 else 'all'; J=[]
    for fn in sorted(glob.glob(DIR+'/'+PRE+'*.jsonl'),key=lambda x:int(x.split('part')[-1].split('.')[0])):
        for i,l in enumerate(open(fn)):
            if i: J.append(json.loads(l))
    if pick!='all': st=int(pick); J=J[::st]
    G=open(OUT+'/ball.jsonl','w'); C={}; t0=time.time()
    with mp.get_context('fork').Pool(int(NP)) as P:
        for x in P.imap_unordered(one,[(r,int(MAXB)) for r in J]):
            G.write(json.dumps(x)+'\n'); c=C.setdefault(x['kind'],[0,0,0,0,0,0.]); c[0]+=1; c[1]+=x['n']==1 and x['open']==0; c[2]+=x['open']==0; c[3]+=x['closed'] if x['open']==0 else 0; c[4]+=x['open']; c[5]+=x['t']
    G.close(); T=[sum(c[i] for c in C.values()) for i in range(6)]
    print('kind records | whole uncut | closed with cuts | boxes of the closed | open boxes | processor seconds')
    for k in sorted(C)+['all']: print(k,*[round(v,1) for v in (T if k=='all' else C[k])])
    print('wall %.0f s'%(time.time()-t0))
