import os, json
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = {}
for _m, _sfx in (('U', ''), ('I', '_I')):
    _J = json.load(open(os.path.join(HERE, f'normk_steps{_sfx}_v1.json')))
    _D = json.load(open(os.path.join(HERE, f'normk_dp_steps{_sfx}_v1.json')))
    DATA[_m] = {'steps': _J['steps'], 'kills': _J['kills'], 'q3': _J.get('q3field', 'p36'), 'dp': _D}
L = None

def bind(lib):
    global L
    L = lib

def _T(a):
    return L.pTighten(a)

def _sq(a):
    return L.pMul(a, a)
SCALAR = {'pMul': lambda a, b: L.pMul(a, b), 'pAdd': lambda a, b: L.pAdd(a, b), 'pSub': lambda a, b: L.pSub(a, b), 'pAddT': lambda a, b: _T(L.pAdd(a, b)), 'pSubT': lambda a, b: _T(L.pSub(a, b)), 'pMulT': lambda a, b: _T(L.pMul(a, b)), 'pSq': _sq, 'pSqT': lambda a: _T(_sq(a)), 'pPow3': lambda a: L.pMul(_sq(a), a), 'pPow5': lambda a: L.pMul(_sq(_sq(a)), a), 'pNeg': lambda a: L.pNeg(a), 'pMulI': lambda a: L.pMulI(a), 'pInvT': lambda a: _invT(a)}

def _invT(a):
    r, ok = L.pInvQuad(a)
    return r if ok else L.TM2P(L.BM10, L.BM10, 0, 0, 0, 0, False)

def run_scalar(steps, env):
    vals = {}

    def get(t):
        if t in vals:
            return vals[t]
        return env[t]
    for s in steps:
        vals[s['name']] = SCALAR[s['op']](*[get(t) for t in s['args']])
    return vals

def oMul(a, b):
    return None if a is None or b is None else L.pTighten(L.pMul(a, b))

def oAdd(a, b):
    if a is None:
        return b
    if b is None:
        return a
    return L.pTighten(L.pAdd(a, b))

def oSub(a, b):
    if b is None:
        return a
    if a is None:
        return L.pNeg(b)
    return L.pTighten(L.pSub(a, b))

def oNeg(a):
    return None if a is None else L.pNeg(a)

def oMulI(a):
    return None if a is None else L.pMulI(a)

def oScale(n, a):
    return None if a is None else L.pScaleNat(n, a)

def oHi(a):
    return 0 if a is None else L.pHi(a)

def tMul(q3, x, y):
    return (oAdd(oMul(x[0], y[0]), oMul(q3, oAdd(oMul(x[1], y[2]), oMul(x[2], y[1])))), oAdd(oAdd(oMul(x[0], y[1]), oMul(x[1], y[0])), oMul(q3, oMul(x[2], y[2]))), oAdd(oAdd(oMul(x[0], y[2]), oMul(x[1], y[1])), oMul(x[2], y[0])))

def tSq(q3, x):
    return tMul(q3, x, x)

def tPow5(q3, x):
    return tMul(q3, tSq(q3, tSq(q3, x)), x)

def tAdd(x, y):
    return (oAdd(x[0], y[0]), oAdd(x[1], y[1]), oAdd(x[2], y[2]))

def tSub(x, y):
    return (oSub(x[0], y[0]), oSub(x[1], y[1]), oSub(x[2], y[2]))

def tNeg(x):
    return (oNeg(x[0]), oNeg(x[1]), oNeg(x[2]))

def tMulI(x):
    return (oMulI(x[0]), oMulI(x[1]), oMulI(x[2]))

def normN(q3, a, b, c):
    return oSub(oAdd(oAdd(oMul(oMul(a, a), a), oMul(q3, oMul(oMul(b, b), b))), oMul(oMul(q3, q3), oMul(oMul(c, c), c))), oScale(3, oMul(q3, oMul(oMul(a, b), c))))

def shiftFor(m, fuel, k):
    lim = L.SCALE // 1024
    while fuel > 0:
        if m * 2 ** k < lim:
            k += 1
            fuel -= 1
        else:
            return k
    return k

def shiftUp(m, fuel, k):
    while fuel > 0:
        if m * 2 ** (k + 1) < L.SCALE:
            k += 1
            fuel -= 1
        else:
            return k
    return k

def normScale(t):
    return 2 ** shiftUp(max(oHi(t[0]), max(oHi(t[1]), oHi(t[2]))), 120, 0)

def normT(q3, t):
    n = normScale(t)
    N = normN(q3, oScale(n, t[0]), oScale(n, t[1]), oScale(n, t[2]))
    return N is not None and L.pNz(N)

def box_var(lo, hi):
    m = (lo + hi) // 2
    return (m, hi - m if hi - m >= m - lo else m - lo)

def P_tm(rlo, rhi, ilo, ihi):
    mr, rr = box_var(rlo, rhi)
    mi, ri = box_var(ilo, ihi)
    return L.pVar3(mr, mi, L.cNormHi(rr, ri))

def records(pg, gval, rlo, rhi, ilo, ihi):
    _D = DATA[pg.mode]['dp']
    xv = {f: gval[n.uid] for f, n in pg.inodes.items()}
    env = {f'x.{f}': v for f, v in xv.items()}
    env['pOne'] = L.P_ONE
    dv = run_scalar(_D['dv'], env)
    denv = dict(env)
    for v in _D['dv_fields']:
        denv[f'd.d{v[1:]}'] = dv[v]
    Ptm = P_tm(rlo, rhi, ilo, ihi)
    denv['P'] = Ptm
    pv = run_scalar(_D['pp'], denv)
    rec = dict(denv)
    for v in _D['pp_fields']:
        if v == 'P':
            rec['p.P'] = Ptm
        else:
            rec[f'p.p{v[1:]}'] = pv[v]
    return rec

def chain(rec, mode='U'):
    STEPS = DATA[mode]['steps']
    KILLS = DATA[mode]['kills']
    q3 = rec['p.' + DATA[mode]['q3']]
    vals = {}

    def opnd(tok):
        if tok == 'Q':
            return (None, L.P_ONE, None)
        if tok == 'pOne':
            return (L.P_ONE, None, None)
        if tok.startswith('v'):
            return vals[tok]
        return (rec[tok], None, None)
    for s in STEPS:
        a = [opnd(t) for t in s['args']]
        op = s['op']
        if op == 'pMul':
            v = tMul(q3, a[0], a[1])
        elif op == 'pSq':
            v = tSq(q3, a[0])
        elif op == 'pPow5':
            v = tPow5(q3, a[0])
        elif op in ('pAdd', 'pAddT'):
            v = tAdd(a[0], a[1])
        elif op in ('pSub', 'pSubT'):
            v = tSub(a[0], a[1])
        elif op == 'pNeg':
            v = tNeg(a[0])
        elif op == 'pMulI':
            v = tMulI(a[0])
        else:
            raise ValueError(op)
        vals[s['name']] = v
    return (q3, {k: vals[v] for k, v in KILLS.items()})

def normU_box(pg, gval, rlo, rhi, ilo, ihi, k):
    q3, tri = chain(records(pg, gval, rlo, rhi, ilo, ihi), pg.mode)
    return normT(q3, tri[k])

def norm_kill_box(pg, gval, rlo, rhi, ilo, ihi, order=('f13', 'f23', 'f1323')):
    q3, tri = chain(records(pg, gval, rlo, rhi, ilo, ihi), pg.mode)
    for k in order:
        if normT(q3, tri[k]):
            return k
    return None
