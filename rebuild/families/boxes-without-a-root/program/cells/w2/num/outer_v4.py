import sys
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from emit_joint_v4 import *
def radiiof(tt):
    nu=abs(cen(tt.B.nu)); nu2=abs(cen(tt.B2.nu)); a=abs(cen(tt.B.a)); e0=max(.1*(a/.577)**(1/3),(2.5*max(nu,nu2))**(1/3)); X0=max(1.5,2.0*math.sqrt(a)); return min(e0,1.15 if J2.LIGHT3[0] else .78),round(X0*8)/8
def cheapest(bx,U,lim,bes,fe):
    tt=AF.atab(bx,U); e0,X0=radiiof(tt); r=None; why=[]; lm=(1.5*max(abs(cen(tt.B.nu)),abs(cen(tt.B2.nu))))**(1/3)
    for f in fe:
        e=max(e0*f,min(1.02*lm,1.15 if J2.LIGHT3[0] else .78))
        for be in bes:
            o,w=cell4(bx,U,e,X0,.3,be,lim)
            if o is None: why.append(w); continue
            if r is None or o['nodes']<r[1]['nodes']: r=((e,X0,be),o)
    return r,why
def halves(bx,i): j=2*i; m=(bx[j]+bx[j+1])>>1; a=list(bx); a[j+1]=m; b=list(bx); b[j]=m; return m,tuple(a),tuple(b)
def plan(bx,U,lim=60000,bes=(.5,),fe=(1.0,),maxn=120000,depth=0,log=None,dmax=12):
    why=''
    try:
        q,w=cheapest(bx,U,lim,bes,fe); why=str(w)[:160]
        if q and q[1]['nodes']<=maxn:
            if log: log(depth,'cell',bx,q[0],q[1]['nodes'],q[1]['bases'])
            return ('cell',bx,q[0],q[1])
    except NoTab as e: why='no table %s'%e
    if depth>=dmax: raise Stop('outer depth '+why)
    n=Node4(bx,U,(1,0,1,1)); w=dirs(n) if n.pre else [ (bx[1]-bx[0])*4, bx[3]-bx[2], (bx[5]-bx[4])*.45 ]
    i=max(range(3),key=lambda i:w[i]); m,a,b=halves(bx,i)
    if log: log(depth,'cut','sat'[i],why)
    return ('cut',bx,'sat'[i],m,[plan(a,U,lim,bes,fe,maxn,depth+1,log,dmax),plan(b,U,lim,bes,fe,maxn,depth+1,log,dmax)])
def total(p): return (p[3]['nodes'],1) if p[0]=='cell' else tuple(sum(v) for v in zip(*(total(q) for q in p[4])))
def emit_outer(ns,p,U):
    ls=[HEAD4]; w=ls.append; k=[0]; cnt={}; w('namespace %s\n\nopen S0EX CSFR S0EJ S0EH S0EA\n\ndef V : D := %s\n'%(ns,dl(U)))
    def go(p):
        k[0]+=1; me=k[0]; bx=p[1]
        if p[0]=='cell':
            s,c=emit4('p%d'%me,p[3],60,False); w(s)
            for q in c: cnt[q]=cnt.get(q,0)+c[q]
            w('def Q%d : BX := ⟨%s⟩\ntheorem ex%d : Ex (PtR fun _ => True) Q%d V := p%d.ex\n'%(me,', '.join(z(q) for q in bx),me,me,me)); return me
        a,b=[go(q) for q in p[4]]; w('def Q%d : BX := ⟨%s⟩\ntheorem ex%d : Ex (PtR fun _ => True) Q%d V := cutB (T.c%s %s (T.use Q%d V) (T.use Q%d V)) (by decide +kernel) ⟨ex%d, ex%d⟩\n'%(me,', '.join(z(q) for q in bx),me,me,p[2],z(p[3]),a,b,a,b)); return me
    r=go(p); w('/-- no lead point over the base box has its root `u2` in the disc -/\ntheorem ex : Ex (PtR fun _ => True) ⟨%s⟩ %s := ex%d\n\nend %s\n\nend\n\n#print axioms %s.ex\n'%(', '.join(z(q) for q in p[1]),dl(U),r,ns,ns)); cnt['cells']=total(p)[1]; return '\n'.join(ls),cnt
if __name__=='__main__':
    import json
    from ring1 import rows,boxof,rootdisc,u3of,Fr
    from hpt1 import roots
    nm=sys.argv[1]; fac=float(sys.argv[2]) if len(sys.argv)>2 else 1.5; r=rows[nm]; bx=boxof(r); s,A,T=[(bx[2*q]+bx[2*q+1])/2/P40 for q in range(3)]; c3=complex(float(Fr(r[11])),float(Fr(r[12]))); rr=[v for v in roots(s,A,T) if abs(v)>1e-3]; u0=min(rr,key=lambda v:abs(u3of(s,A,T,v)-c3)); c,rad=rootdisc(bx,u0); U=(round(c.real*P40),round(c.imag*P40),int(fac*rad*P40)); nw=FR.nw(FR.mkCo(bx),U); print('newton',nw and (nw[0][2]/P40,abs(cen(nw[0])-c)),'U',U[2]/P40)
    p=plan(bx,U,log=lambda *a: print('  '*a[0],*a[1:],flush=True)); print('total',total(p)); tx,cn=emit_outer('S0EAB.%s'%nm,p,U); open('x%s.lean'%nm,'w').write(tx); print(cn)
    json.dump(dict(name=nm,mod='S0EAB.%s'%nm,thm='S0EAB.%s.ex'%nm,bx=bx,u=U,nodes=total(p)[0],bases=cn['bases'],cells=cn['cells']),open('x%s.jsonl'%nm,'w'))
