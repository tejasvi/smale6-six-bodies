#!/usr/bin/env python3

import sys,os,re,json,importlib.util
for v in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'): os.environ[v]='1'
sys.set_int_max_str_digits(0); sys.dont_write_bytecode=True
from concurrent.futures import ProcessPoolExecutor
GL_PATH=os.environ.get('GEN_LEAN',__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), 'gen_lean_v17.py'))
HK_PATH=os.environ.get('HKILL',__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), 'r1fc_p_hkill_v1.py')); DY,DM,DK=(int(x) for x in os.environ.get('TAY_ENGINE','2,3,3').split(','))
LANE,OUT,PKG,TAG,NC,CM,W=sys.argv[1],sys.argv[2],sys.argv[3],sys.argv[4],int(sys.argv[5]),int(sys.argv[6]),int(sys.argv[7]); IN=sys.argv[8:]
CL={'1w':('1 om','⟨tone, omT⟩','cls_1w'),'w1':('om 1','⟨omT, tone⟩','cls_w1'),'ww':('om om','⟨omT, omT⟩','cls_ww'),'ww2':('om (om ^ 2)','⟨omT, om2T⟩','cls_ww2')}
LB2='true' if LANE in ('N','H') else 'false'; UB,LB=16,80; HF=1<<(LB-1); G=None
def gl():
    global G
    if G is None:
        s=importlib.util.spec_from_file_location('gl17',GL_PATH); G=importlib.util.module_from_spec(s); a=sys.argv; sys.argv=['x']; s.loader.exec_module(G); sys.argv=a
        s=importlib.util.spec_from_file_location('hk',HK_PATH); K=importlib.util.module_from_spec(s); s.loader.exec_module(K); K.install(G.t4)
    return G
def parse(t):
    t=re.sub(r'⟨\s*(-?\d+)\s*,\s*(-?\d+)\s*⟩',r'(\1,\2)',t); assert not re.search(r'[^\d\s\[\](),-]',t),t[:60]; return eval(t,{'__builtins__':{}})
def tri(p,D):
    o=[]
    for i in range(D+1):
        a=p[i] if i<len(p) else []
        for j in range(D-i+1):
            b=a[j] if j<len(a) else []; o+=[b[k] if k<len(b) else (0,0) for k in range(D-i-j+1)]
    assert len(p)<=D+1 and all(len(a)<=D+1-i and all(len(b)<=D+1-i-j for j,b in enumerate(a)) for i,a in enumerate(p)); return o
def num(head,polys,w):
    L=list(head)
    for p,d in polys:
        for z in tri(p,d):
            for v in z:
                v=(v+(1<<(UB-1)))>>UB; assert abs(v)<HF; L.append(v+HF)
    L+=[w[0]+HF,w[1]+HF]; assert all(0<=v<1<<LB for v in L); return int.from_bytes(b''.join(v.to_bytes(LB//8,'little') for v in L),'little')
up=lambda r:-((-r)>>UB)+1

import numpy as np
MON={}; MG=[]
def tab(D,DK):
    if (D,DK) not in MON:
        m=[(i,j,k) for i in range(D+1) for j in range(D-i+1) for k in range(D-i-j+1)]; ix={v:n for n,v in enumerate(m)}; I,J,T,X,Y=[],[],[],[],[]
        for a,u in enumerate(m):
            for b,v in enumerate(m):
                s=tuple(p+q for p,q in zip(u,v))
                if sum(s)<=DK: I.append(a); J.append(b); T.append(ix[s])
                else: X.append(a); Y.append(b)
        MON[D,DK]=(m,ix)+tuple(np.array(q,int) for q in (I,J,T,X,Y))
    return MON[D,DK]
def direction(c,r,cls,lo,hi,D,DK,pair=None):
    m,ix,I,J,T,X,Y=tab(D,DK); N=len(m); SC=2.0**80; l1=lambda a:np.abs(a.real)+np.abs(a.imag)
    f=lambda p,e:(np.array([complex(z[0],z[1])/SC for z in tri(p,D)]),e/SC)
    def mul(a,b):
        o=np.zeros(N,complex); np.add.at(o,T,a[0][I]*b[0][J]); la,lb=l1(a[0]),l1(b[0]); return o,float((la[X]*lb[Y]).sum()+la.sum()*b[1]+lb.sum()*a[1]+a[1]*b[1])
    add=lambda *v:(sum(x[0] for x in v),sum(x[1] for x in v)); neg=lambda a:(-a[0],a[1]); three=lambda a:(3*a[0],3*a[1])
    M=[None]
    for t in range(3):
        q=np.zeros(N,complex); q[0]=(lo[t]+hi[t])/2/SC; v=[0,0,0]; v[t]=1; q[ix[tuple(v)]]=(hi[t]-lo[t])/2/SC; M.append((q,0.0))
    x=[f(p,r) for p in c]; bm=lambda j,a:a if j==0 else mul(M[j],a)
    if pair is None: g=add(*[bm(j,mul(x[j],mul(x[j],x[j]))) for j in range(4)])
    else:
        one=np.zeros(N,complex); one[0]=1; u=[(one,0.0) if i==pair else x[5+(i if i<pair else i-1)] for i in range(4)]; s=x; g_=x[4]
        g0=add(*[bm(j,mul(s[j],mul(s[j],s[j]))) for j in range(4)]); g1=three(add(*[bm(j,mul(mul(s[j],s[j]),u[j])) for j in range(4)]))
        g2=three(add(*[bm(j,mul(s[j],mul(u[j],u[j]))) for j in range(4)])); g3=add(*[bm(j,mul(u[j],mul(u[j],u[j]))) for j in range(4)])
        a=add(g0,mul(g_,g2)); b=add(g1,mul(g_,g3)); g=add(mul(a,a),neg(mul(g_,mul(b,b))))
    a,e=g; disc=abs(a[0])-l1(a[1:]).sum()-e; W=np.exp(1j*np.linspace(-np.pi,np.pi,1440,endpoint=False)); V=W[:,None]*a[None,:]; mg=V[:,0].real-np.abs(V[:,1:].real).sum(1)-e*(np.abs(W.real)+np.abs(W.imag)); i=int(np.argmax(mg))
    MG.append(max(mg[i],disc)/abs(a[0]))
    if max(mg[i],disc)<=1e-9*abs(a[0]): return None
    if disc>=mg[i]: return (0,0)
    return (round(W[i].real*2**40),round(W[i].imag*2**40))
def fields(b,ks):
    ps=[re.search(r'(?:^|[\s,{])%s := '%k,b) for k in ks]; assert all(ps); return {k:b[p.end():q.start() if q else len(b)].strip().rstrip('},').strip() for k,p,q in zip(ks,ps,ps[1:]+[None])}
def eng(*v):
    for x in v:
        m=re.match(r'T(\d|%d)y(\d)_f0m(\d)k(\d)z0',x) if isinstance(x,str) else None
        if m: return tuple(int(q) if q.isdigit() else 4 for q in m.groups())
        if isinstance(x,str) and re.match(r'T[\d%]',x): raise SystemExit('unknown engine '+x)
    return None
def cert(job):
    job,(DY,DM,DK)=job[:4],job[4]
    out=None
    for dm,dk in dict.fromkeys([(DM,DK),(DM,max(DK,4)),(max(DM,4),max(DK,4))]):
        MG.clear(); r=cert1(job,DY,dm,dk)
        if not isinstance(r,str): return r+((DY,dm,dk),min(MG,default=9.0))
        out=out or r
        if not r.startswith(('NO DIRECTION','ENGINE')): break
    return out
def cert1(job,DY,DM,DK):

    cls,lo,hi,deg=job
    try: imp,L,info=gl().emit_core('X.Y',cls,list(lo),list(hi),deg,DY,0,DM,DK)
    except Exception as e: return 'ENGINE '+type(e).__name__+' '+str(e)[:80]
    if info.get('esc'): return 'ESCAPER'
    s='\n'.join(L); R=[]; Q=[]
    for m in re.finditer(r'noncomputable def ([rp])(\d+) : (T|P)Rec :=\s*\{(.*?)\}\s*(?=\n|$)',s,re.S):
        if m.group(1)=='r':
            f=fields(m.group(4),['c','Y','Z','r','jn','kill']); k=f['kill'].split(); c,Y=parse(f['c']),parse(f['Y']); assert len(c)==4 and len(Y)==4
            r_=up(int(f['r'])); w=(0,0)
            if k[0]=='.g':
                w=direction(c,r_<<UB,cls,lo,hi,deg,DK)
                if w is None: return 'NO DIRECTION'
            R.append((int(m.group(2)),num([0 if k[0]=='.g' else 1+4*int(k[1])+int(k[2]),int(f['jn']),r_,0],[(p,deg) for p in c]+[(p,DY) for y in Y for p in y],w)))
        else:
            f=fields(m.group(4),['c','Y','r','E','j0','jn']); c,Y=parse(f['c']),parse(f['Y']); assert len(c)==11 and len(Y)==11
            r_=up(int(f['r'])); w=direction(c,r_<<UB,cls,lo,hi,deg,DK,int(f['j0']))
            if w is None: return 'NO DIRECTION PAIR'
            Q.append((int(m.group(2)),num([int(f['j0']),int(f['jn']),r_,up(int(f['E']))],[(p,deg) for p in c]+[(p,DY) for y in Y for p in y],w)))
    assert [i for i,_ in R]==list(range(len(R))) and [i for i,_ in Q]==list(range(len(Q)))
    if len(R)+2*len(Q)!=(14 if cls=='ww2' else 15): return f'COUNT {len(R)}+2*{len(Q)}'
    return [v for _,v in R],[v for _,v in Q],bool(info.get('allg') or info.get('b3'))
def groups():
    if LANE in ('N','H'):
        for p in IN:
            for l in open(p):
                r=json.loads(l); E=lambda a:eng(*a[2:],r.get('engine'),r.get('eng')); yield r['root'],r['cls'],[(tuple(a[0]),tuple(a[1]),int(a[2]) if str(a[2]).isdigit() else E(a)[0],E(a)[1:] if E(a) else (DY,DM,DK)) for a in r['accepted']],[(tuple(a[0]),tuple(a[1]),str(a[2])) for a in r['open']]+([] if LANE!='H' else [('HOLE',tuple(a[0]),tuple(a[1]),str(a[2])) for a in r.get('holes',[])]+[('HBOX',str(h[0]),tuple(int(x) for x in h[1]),tuple(int(x) for x in h[2])) for h in r.get('hole_boxes',[])])
    else:
        d={}
        for p in IN:
            for l in open(p):
                f=l.rstrip('\n').split('\t')
                if l[0]=='#' or len(f)<11: continue
                d.setdefault((f[0],f[1],f[2]),([],[]))[f[10]=='OUT'].append((tuple(int(x)<<50 for x in f[4:7]),tuple(int(x)<<50 for x in f[7:10]),'OUT' if f[10]=='OUT' else 4,(DY,DM,DK)))
        for (pl,cell,c),(L,X) in d.items(): yield f'{cell}_p{pl}',c,L,X
def tree(lo,hi,V):

    if len(V)==1:
        if (V[0][0],V[0][1])!=(lo,hi): raise ValueError('hole')
        return V[0][2]
    for t in range(3):
        c=lo[t]+hi[t]
        for m in sorted({v[1][t] for v in V if v[1][t]<hi[t]},key=lambda m:abs(2*m-c))[:3]:
            A=[v for v in V if v[1][t]<=m]; B=[v for v in V if v[0][t]>=m]
            if A and B and len(A)+len(B)==len(V):
                h1=hi[:t]+(m,)+hi[t+1:]; l2=lo[:t]+(m,)+lo[t+1:]
                try: return ('n',t,m,tree(lo,h1,A),tree(l2,hi,B))
                except ValueError: continue
    raise ValueError('no cut')
def w(p,t):
    if os.path.exists(p): raise SystemExit(f'refusing to overwrite {p}')
    os.makedirs(os.path.dirname(p),exist_ok=True); open(p,'w').write(t); return len(t)
def main():
    GR=[]; bad=[]; jobs=[]; HOL={}; HBX={}
    HT=[]
    if LANE=='H' and os.environ.get('HOLES'):
        for l in open(os.environ['HOLES']):
            if l[0]=='#' or not l.strip(): continue
            f=l.rstrip('\n').split('\t'); HT.append((f[0],tuple(int(x) for x in f[1].split(',')),tuple(int(x) for x in f[2].split(','))))
    for i,(name,c,acc,opn) in enumerate(groups()):
        hol=[a[1:] for a in opn if a[0]=='HOLE']; HBX[i]=[a[1:] for a in opn if a[0]=='HBOX']; opn=[a for a in opn if a[0] not in ('HOLE','HBOX')]; HOL[i]=hol
        V=[(a[0],a[1],('L',j)) for j,a in enumerate(acc)]+[(a[0],a[1],('O',j)) for j,a in enumerate(opn)]+[(a[0],a[1],('H',j)) for j,a in enumerate(hol)]
        if not V: continue
        lo=tuple(min(v[0][t] for v in V) for t in range(3)); hi=tuple(max(v[1][t] for v in V) for t in range(3))
        if any(x%(1<<40) for v in V for x in v[0]+v[1]): bad.append((name,c,'GRID')); continue
        try: T=tree(lo,hi,V)
        except (ValueError,RecursionError) as e: bad.append((name,c,'TREE '+str(e))); continue
        GR.append((i,name,c,acc,opn,lo,hi,T,len(jobs))); jobs+=[(c,a[0],a[1],a[2],a[3]) for a in acc]
    with ProcessPoolExecutor(W) as ex: C=list(ex.map(cert,jobs,chunksize=2))
    light=[]; buf=[]; where={}; tot=0; nl=[0,0]
    s40=lambda lo,hi:' '.join(f'({l>>40}) ({h>>40})' for l,h in zip(lo,hi))
    def flush():
        nonlocal buf,tot
        if not buf: return
        M=f'{PKG}.L.{TAG}_{len(light):04d}'; o=['import U0WS.TayH','','set_option autoImplicit false','set_option maxRecDepth 100000','set_option maxHeartbeats 0','',f'namespace {M}','','open RWKB4T U0WS.TH','']; ax=[]
        for n,c,lo,hi,deg,Ps,Qs,(dy,dm,dk) in buf:
            where[n]=M; o+=[f'noncomputable def {n}_P : List Nat := ['+', '.join(map(str,Ps))+']',f'noncomputable def {n}_Q : List Nat := ['+', '.join(map(str,Qs))+']',f'theorem {n}_ok : okH {LB2} {deg} {dy} {dm} {dk} {CL[c][1]} {s40(lo,hi)} {n}_P {n}_Q = true := by decide +kernel']; ax.append(f'#print axioms {M}.{n}_ok')
            o.append('')
        tot+=w(f'{OUT}/{PKG}/L/{TAG}_{len(light):04d}.lean','\n'.join(o+[f'end {M}','']+ax)+'\n'); light.append(M); buf=[]
    good=[]; cut={}; cr=[]
    for g in GR:
        i,name,c,acc,opn,lo,hi,T,b=g; R=C[b:b+len(acc)]; e=[r for r in R if isinstance(r,str) or (LANE in ('N','H') and not r[2])]
        if e: bad.append((name,c,f'{len(e)} leaves: {e[0] if isinstance(e[0],str) else "NO TAGS"}')); continue
        for j,(a,r) in enumerate(zip(acc,R)):
            buf.append((f'g{i}_{j}',c,a[0],a[1],a[2],r[0],r[1],r[3])); cut[f'g{i}_{j}']=r[3]; cr.append((f'g{i}_{j}',name,c,j)+r[3]+('%.2e'%r[4],bool(r[1]))+tuple(x>>50 for x in a[0]+a[1])); nl[bool(r[1])]+=1
            if len(buf)>=NC: flush()
        good.append(g)
    flush(); cm=[]; idx=[]
    for k in range(0,len(good),CM):
        M=f'{PKG}.C.{TAG}_{k//CM:03d}'; g=good[k:k+CM]; im=sorted({where[f'g{q[0]}_{j}'] for q in g for j in range(len(q[3]))}); o=['import U0WS.TayO']+(['import U0WS.TL.HoleL'] if LANE=='H' else [])+[f'import {m}' for m in im]+['','set_option autoImplicit false','set_option maxRecDepth 100000','set_option maxHeartbeats 0','',f'namespace {M}','','open P1CN.B4 RWKB4T P1CN2B3 U0WS.Cens U0WS.CO U0WS.TQ U0WS.TH','']; ax=[]
        for i,name,c,acc,opn,lo,hi,T,_ in g:
            ab,cl,hc=CL[c]; O=[]; lo40=tuple(x>>40 for x in lo); hi40=tuple(x>>40 for x in hi)
            cellH=(HBX[i] if HBX.get(i) else [h for h in HT if all(h[1][t]<=hi40[t] and lo40[t]<=h[2][t] for t in range(3))]) if LANE=='H' else []
            ln='(Or.inr ⟨by decide +kernel, rfl, rfl⟩)' if c=='ww2' else '(Or.inl (by decide +kernel))'
            def go(t,lo,hi):
                if t[0]=='n':
                    _,x,m,a,b=t; h1=hi[:x]+(m,)+hi[x+1:]; l2=lo[:x]+(m,)+lo[x+1:]
                    if LANE=='H': return f'(B4S0.nuh_c{x} ({m>>40}) {go(a,lo,h1)} {go(b,l2,hi)})'
                    return f'({"spl" if LANE=="N" else "cuo"}{x} ({m>>40}) {go(a,lo,h1)} {go(b,l2,hi)})'
                if t[0]=='H':
                    pid=HOL[i][t[1]][2]; ix=[h[0] for h in cellH].index(pid); return f'(U0WS.TL.HL.hole_h L_g{i} U_g{i} ⟨{ix}, by decide⟩ (by decide))'
                if t[0]=='O': O.append((lo,hi)); return f'(opn none {ab} {s40(lo,hi)})' if LANE=='N' else f'(cuoX {ab} {s40(lo,hi)})'
                n=f'g{i}_{t[1]}'; q=f'{where[n]}.{n}'; d=acc[t[1]][2]
                e=f'{ab} {cl} {hc} {d} {cut[n][0]} {cut[n][1]} {cut[n][2]} {s40(lo,hi)} {q}_P {q}_Q {q}_ok {ln}'
                if LANE=='H': return f'(U0WS.TL.HL.leaf_h (leafNH (M := some qq) {e}))'
                return f'(leafNH {e})' if LANE=='N' else f'(cuoL (leafUH {e}))'
            pf=go(T,lo,hi); th=f'g{i}_{name}_{c}'; v=lambda a:'!['+', '.join(f'({x>>40})' for x in a)+']'
            st=('Off none' if LANE=='N' else 'CUO')+f' {ab} {s40(lo,hi)} ['+', '.join(f'({v(a)}, {v(b)})' for a,b in O)+']'
            if LANE=='H':
                vv=lambda a:'!['+', '.join(str(x) for x in a)+']'
                o+=[f'/-- hole boxes meeting the cell (in the order of the table): '+' '.join(h[0] for h in cellH)+' -/', f'def L_g{i} : Fin {len(cellH)} → Fin 3 → ℤ := !['+', '.join(vv(h[1]) for h in cellH)+']', f'def U_g{i} : Fin {len(cellH)} → Fin 3 → ℤ := !['+', '.join(vv(h[2]) for h in cellH)+']', '']
                st=f'B4S0.NUhk (U0WS.TL.HL.HU L_g{i} U_g{i}) qq {ab} {s40(lo,hi)}'; th=f'{th} (qq : Fin 4)'
            o+=[f'theorem {th} : {st} :=\n  {pf}','']; ax.append(f'#print axioms {M}.{th.split()[0]}'); idx.append((name,c,len(acc),len(O),f'{M}.{th.split()[0]}')+tuple(x>>40 for x in lo+hi))
        w(f'{OUT}/{PKG}/C/{TAG}_{k//CM:03d}.lean','\n'.join(o+[f'end {M}','']+ax)+'\n'); cm.append(M)
    open(f'{OUT}/{TAG}.light.txt','w').write(''.join(m+'\n' for m in light)); open(f'{OUT}/{TAG}.cells.txt','w').write(''.join(m+'\n' for m in cm))
    open(f'{OUT}/{TAG}.index.tsv','w').write('# name\tclass\tleaves\topen\ttheorem\tlo40_0\tlo40_1\tlo40_2\thi40_0\thi40_1\thi40_2\n'+''.join('\t'.join(map(str,q))+'\n' for q in idx)); open(f'{OUT}/{TAG}.refused.tsv','w').write(''.join('\t'.join(map(str,b))+'\n' for b in bad))
    open(f'{OUT}/{TAG}.cuts.tsv','w').write('# leaf\tplace\tclass\tindex\tDY\tDM\tDK\tmargin\tpair\tlo30 x3\thi30 x3\n'+''.join('\t'.join(map(str,q))+'\n' for q in cr))
    print('EMITTED lane',LANE,'groups',len(good),'refused',len(bad),bad[:4],'leaves regular',nl[0],'with pairs',nl[1],'light modules',len(light),'bytes',tot,'cell modules',len(cm))
if __name__=='__main__': main()
