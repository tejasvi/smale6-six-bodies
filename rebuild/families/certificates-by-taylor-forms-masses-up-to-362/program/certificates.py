"""certificates.py OUT LANES < TASK : writes certificate files of the package CN2T, called by make.py, which sets the two settings of the numeric library in the environment before numpy is loaded.
TASK is a line of JSON: {file number: [[name, class, DM, DK, six ends], ..], ..}. OUT = "-": nothing is written. Standard output: module TAB SHA-256 of its text.
The functions from gl to cert1 are those of the writer that made the files, unchanged: engine/gen_lean_v17.py finds the solutions in the middle of the box and their Taylor polynomials, num puts one record into one whole number, direction finds the half plane of a test."""
import sys, os, re, json, hashlib, importlib.util, multiprocessing
for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS'): os.environ[v] = '1'
sys.set_int_max_str_digits(0); sys.dont_write_bytecode = True
from concurrent.futures import ProcessPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__)); GL_PATH = os.path.join(HERE, 'engine', 'gen_lean_v17.py'); HK_PATH = os.path.join(HERE, 'engine', 'half_planes.py')
UB, LB = 16, 80; HF = 1 << (LB - 1); G = None
CLASS = {'1w': '⟨tone, omT⟩', 'w1': '⟨omT, tone⟩', 'ww': '⟨omT, omT⟩', 'ww2': '⟨omT, om2T⟩'}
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

def lines(job):
    """the four lines of one certificate and the line behind the end that names its axioms"""
    module, (name, cls, dm, dk, ends) = job
    r = cert1((cls, tuple(x << 40 for x in ends[0::2]), tuple(x << 40 for x in ends[1::2]), 4), 2, dm, dk)
    if isinstance(r, str): raise RuntimeError('%s %s: the engine gave no certificate (%s)' % (module, name, r))
    box = ' '.join('(%d) (%d)' % (a, b) for a, b in zip(ends[0::2], ends[1::2]))
    return ['noncomputable def %s_P : List Nat := [%s]' % (name, ', '.join(map(str, r[0]))), 'noncomputable def %s_Q : List Nat := [%s]' % (name, ', '.join(map(str, r[1]))),
            'theorem %s_ok : okH false 4 2 %d %d %s %s %s_P %s_Q = true := by decide +kernel' % (name, dm, dk, CLASS[cls], box, name, name), ''], '#print axioms %s.%s_ok' % (module, name)


def text(module, parts):
    top = ['import U0WS.TayH', '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', '', 'namespace ' + module, '', 'open RWKB4T U0WS.TH', '']
    return ('\n'.join(top + [l for p, _ in parts for l in p] + ['end ' + module, ''] + [a for _, a in parts]) + '\n').encode()


def put(out, module, t):
    if out != '-':
        p = os.path.join(out, *module.split('.')) + '.lean'; os.makedirs(os.path.dirname(p), exist_ok=True)
        with open('%s.%d' % (p, os.getpid()), 'wb') as f: f.write(t)
        os.replace('%s.%d' % (p, os.getpid()), p)      # one step, so that calls side by side do not meet
    return module, hashlib.sha256(t).hexdigest()


def whole(job):
    out, module, certs = job
    return put(out, module, text(module, [lines((module, c)) for c in certs]))


if __name__ == '__main__':
    out, lanes = sys.argv[1], int(sys.argv[2]); T = json.load(sys.stdin); M = sorted(T)
    with ProcessPoolExecutor(lanes, mp_context=multiprocessing.get_context('fork')) as x:
        if len(M) >= lanes:
            for m, s in x.map(whole, [(out, m, T[m]) for m in M]): print(m, s, sep='\t', flush=True)
        else:      # few files: the certificates of a file side by side
            for m in M: print(*put(out, m, text(m, list(x.map(lines, [(m, c) for c in T[m]])))), sep='\t', flush=True)
