import sys; _a=list(sys.argv); sys.argv=['x']; sys.path[:0]=['@ROOT@/p05/py','@ROOT@/p31/creg/py']; import dz_prog_v9 as D9; sys.argv=_a
IX=D9.build().ix; Z0=IX['Gp_0m']+1; assert Z0==189
v=lambda k:('v',IX[k] if isinstance(k,str) and k in IX else T_[k] if isinstance(k,str) else k); W=lambda a: a if isinstance(a,tuple) else v(a); M=lambda a,b:('*',W(a),W(b)); C=lambda n:('c',n)
TAIL=[]; T_={}
def L(n,t): T_[n]=Z0+len(TAIL); TAIL.append((T_[n],n,t))
def R(n,of): L(n,('r',of if isinstance(of,str) and of in ('$a','$b') else W(of)[1]))
R('iX2','X2_0'); R('iM5','M5'); L('gp',M('X1_0p','iX2')); L('gm',M('X1_0m','iX2')); L('FT',M('FS_0','HT')); L('b0',M(M(C(3),'m5h'),'FT')); L('eem',M('ell','em')); L('P3p',M('eem','Gp_0p')); L('P3m',M('eem','Gp_0m')); L('eH0',M('ell','H0_0')); L('eH1',M('ell','H1_0'))
L('P0p',M('gp','eH0')); L('P0m',M('gm','eH0')); R('np','$a'); R('nm','$b'); L('C3p',M('P3p','np')); L('C3m',M('P3m','nm')); L('C0p',M('P0p','np')); L('C0m',M('P0m','nm')); L('C1p',M(M('gp','eH1'),'np')); L('C1m',M(M('gm','eH1'),'nm'))
L('yp',M('Om_0','gp')); L('ym',M('Om_0','gm')); L('y2p',M('yp','yp')); L('y2m',M('ym','ym')); L('bp',M(M('b0','gp'),'np')); L('bm',M(M('b0','gm'),'nm')); L('C2p',M('bp','y2p')); L('C2m',M('bm','y2m')); L('kp',M('y2p',M('yp','iM5'))); L('km',M('y2m',M('ym','iM5')))
L('M52',M('M5','M5')); L('Ep',M(M('bp',M('bp','bp')),'M52')); L('Em',M(M('bm',M('bm','bm')),'M52'))
SL=lambda n: IX[n] if n in IX else T_[n]
ROWSW=sorted({IX['op'],IX['X2r'],IX['ub2'],IX['ub3'],IX['ub23'],IX['X2_0'],IX['a3_0']}|{T_[n] for n in ('C3p','C3m','C0p','C0m','C1p','C1m','C2p','C2m','kp','km','Ep','Em')})
def js(t,SC):
    o=t[0]
    if o=='v': return ['var',t[1]]
    if o=='c': return ['cst',t[1]*SC,0]
    return [{'*':'mul','+':'add','-':'sub'}[o],js(t[1],SC),js(t[2],SC)]
def ce(t):
    o=t[0]; return '(.var %d)'%t[1] if o=='v' else '(.cst (%d * SCi) 0)'%t[1] if o=='c' else '(.mul %s %s)'%(ce(t[1]),ce(t[2]))
def ex(t):
    o=t[0]; return 'S %d'%t[1] if o=='v' else '%d'%t[1] if o=='c' else '(%s * %s)'%(ex(t[1]),ex(t[2]))
if __name__=='__main__': print(len(TAIL),'last',TAIL[-1][0],{n:k for k,n,_ in TAIL}); print('rows',ROWSW)
