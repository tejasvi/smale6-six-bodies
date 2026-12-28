import sys; _a=list(sys.argv); sys.argv=['x']; sys.path[:0]=['@ROOT@/p05/py','@ROOT@/p31/creg/py']; import dz_prog_v9 as D9; sys.argv=_a
IX=D9.build().ix; Z0=IX['Gp_0m']+1; assert Z0==189
C=lambda n:('c',n); ONE=C(1)
def tail(qa,qb,kk):
    T_={}; TL=[]
    def W(a): return a if isinstance(a,tuple) else ('v',T_[a] if a in T_ else IX[a])
    M=lambda a,b:('*',W(a),W(b))
    def L(n,t): assert n not in IX,n; T_[n]=Z0+len(TL); TL.append((T_[n],n,t))
    R=lambda n,of: L(n,('r',W(of)[1])); RC=lambda c,n,of: R(n,of) if c else L(n,ONE)
    R('iX2','X2_0'); R('iM5','M5'); RC(kk!=1,'ith','th'); RC(kk!=1,'iel','ell'); L('al3x',M(C(3),'a2_0')); RC(kk!=1,'i3a','al3x'); RC(kk==0,'iHT','HT')
    L('fhp',M('OF_0p','iX2')); L('fhm',M('OF_0m','iX2')); L('fp',M('X1_0p','iX2')); L('fm',M('X1_0m','iX2')); L('w2',M(M(C(3),M('m5h','FS_0')),M('iel','i3a'))); L('gA',M(M('m5h','iel'),M('i3a','ith'))); L('gC',M(M('em','iHT'),'i3a')); L('M52',M('M5','M5'))
    for s,q in (('p',qa),('m',qb)):
        RC(q<2 and kk!=1,'n'+s,('PU','FY5','PU')[q]); RC(kk==0,'ph'+s,'f'+s); L('C0'+s,ONE if q==0 and kk!=1 else M('PU','n'+s)); L('C1'+s,ONE if q==1 and kk!=1 else M('FY5','n'+s)); L('C3'+s,M(M('gC','Gp_0'+s),M('ph'+s,'n'+s))); L('Ax'+s,M(M('gA','Gp_0'+s),M(M('fh'+s,'fh'+s),'n'+s)))
        L('bq'+s,M('w2','n'+s)); L('f2'+s,M('f'+s,'f'+s)); L('be'+s,M('bq'+s,'f2'+s)); L('kr'+s,M('f2'+s,M('f'+s,'iM5'))); L('Ex'+s,M(M('bq'+s,M('bq'+s,'bq'+s)),'M52'))
    return TL,T_
TL0,T_=tail(0,0,0); N=len(TL0); END=Z0+N
for m in ((1,2,0),(0,1,1),(2,0,2)): assert [x[:2] for x in tail(*m)[0]]==[x[:2] for x in TL0]
FIXK=sorted({IX['op'],IX['X2r'],IX['X2_0'],T_['krp'],T_['krm']})
FIX=sorted(set(FIXK)|{IX['a3_0'],IX['Om_0']}|{T_[n+s] for n in ('C0','C1','C3','Ax','be','Ex') for s in 'pm'})
def dyn(Lf,mf,qa,qb,kk):
    iu={1:64,2:65,3:66}[Lf]; iv={3:66,4:64,5:65,6:64}.get(mf,iu); d=[iu,iv]
    if kk==0: d+=[IX['HT'],T_['fp'],T_['fm']]
    if kk!=1: d+=[IX[('PU','FY5')[q]] for q in (qa,qb) if q<2]
    return d
def js(t,SC):
    o=t[0]
    if o=='v': return ['var',t[1]]
    if o=='c': return ['cst',t[1]*SC,0]
    return [{'*':'mul','+':'add','-':'sub'}[o],js(t[1],SC),js(t[2],SC)]
if __name__=='__main__': print(N,'end',END,T_); print('rows',FIXK,FIX)
