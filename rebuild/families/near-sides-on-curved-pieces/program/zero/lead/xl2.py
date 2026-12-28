from xlean import *
from endw import End
_wt = inspect.getsource(L1.Lab1.walk); _wt = _wt[_wt.index('        E = s.E;'):]
_a = _wt.index('BS.sort('); _hd = _wt[:_a].rstrip() + '\n'; _hd = '\n'.join(l[4:] for l in _hd.split('\n'))
_fn = 'def _scales(s):\n' + _hd + '    return BS, pts, at\n'; _l4 = dict(L1.__dict__); exec(_fn, _l4); _scales = _l4['_scales']
GS2 = (1e8, 1e6, 1e5, 1e4, 1e3, 100., 30., 10., 5., 3., 2.4, 2., 1.7, 1.5, 1.35, 1.25, 1.17, 1.1, 1.04, .98, .92, .86, .8, .74, .67, .6, .5, .4, .3, .2, .1, .03, .01, 1e-3, 1e-4, 1e-5, 1e-6)
def walkE(s, en, lo0, need=.004, mxw=14):

    BS, pts, at = _scales(s); lo = lo0; wins = []; mm = 9.; T_ = (('A', s.tA), ('B', s.tB), ('F', s.tF)); bad = None
    BS = sorted(BS, key=lambda z: -sum(at((z[0], None, z[1]), p) for p in pts)); cands = []
    for e, c in BS:
        for f in GS2:
            v = c * f
            if not 1e-60 < v < 1e60: continue
            cf = Fr(v).limit_denominator(10 ** 6) if v > 1e-2 else rup(Fr(v), 3); cands.append((e, cf, float(cf)))
    def tryw(lo, hi):
        for nm, f in T_:
            m, v = f(lo, hi)
            if m > need:
                x = s.exact(nm, lo, hi, v)
                if x is not None: return nm, m, x
        return None
    while True:
        if lo is not None:
            v = en.val(lo)
            if v is not None and v < 1: return True, min(mm, float(1 - v)), wins, lo, ''
        if len(wins) >= mxw: return False, mm, wins, lo, 'many windows'
        got = None; order = []
        for z in cands:
            pr = [(at(z, p) - at(lo, p)) if lo else at(z, p) for p in pts]
            if lo and (max(pr) < .03 or min(pr) < -1.): continue
            order.append((min(pr), z))
        order.sort(key=lambda z: -z[0])

        good = [z for _, z in order if (lambda v: v is not None and v < .97)(en.val(z))]
        for z in reversed(good):
            g = tryw(lo, z)
            if g: got = g; break
            break
        if not got:
            for _, z in order:
                got = tryw(lo, z)
                if got: break
        if not got: return False, -1., wins, lo, 'stuck after %d windows (end %s)' % (len(wins), '%.3g' % float(en.val(lo)) if lo and en.val(lo) is not None else None)
        wins.append(got[2]); mm = min(mm, got[1]); lo = (got[2]['hi'][0], got[2]['hi'][1], float(got[2]['hi'][1]))
def pieceE(st, e, B, r, kind, KM=8., ref=3, net=None):

    try: own1(st, e, B, r); own = own2(st, e, B, r, ref)
    except EN.Fail as x: return dict(ok=False, why='block %s' % x)
    X, U, O0, Cd, td, E, rho2, rho3, R5, Jm = own; env = C.block2(X, rho2, rho3, R5, Jm); c = nets(env)
    if not c: return dict(ok=False, why='no network')
    _, f, b, n, P_ = c[0]; A = dict({k: env[k] for k in D2.FA if k in env}, C0=n['C0'], Q=n['Q'], **P_); x = None; lo0 = None
    if kind == 'X':
        try: x = chkX1(own, A, KM)
        except No as q: return dict(ok=False, why='X ' + str(q))
        except (EN.Fail, AssertionError, ZeroDivisionError) as q: return dict(ok=False, why='X fail %s' % q)
        lo0 = x['X1']
    M.E = E
    try: LB = LL.Lab(E, td)
    except EN.Fail as q: return dict(ok=False, why='theta', x=x)
    try: z = A['r5'] * A['m1']; q = z * z; eM = e3(q); MF = cbz(q + zero(eM))
    except No as q: return dict(ok=False, why=str(q), x=x)
    lits = {}; x2 = {}; mg = 9.
    for zi in range(3):
        for pos in (False, True):
            try: L = dict(R3=LB.R3, ep=W(-1), ep3=W(-1), sb=W(-1), sc=W(1), al=LB.al(zi, pos), ze=LB.ze(zi), rK=LB.rK); Z = C.ev(D2.DA, dict(A, **L)); la = Lab1(Z, A, L, E, Fr(1), LB.Th, MF); en = End(Z, A, L, E)
            except EN.Fail as q: return dict(ok=False, why='inverse %s' % q, x=x)
            g, m, ws, X2, t = walkE(la, en, lo0)
            if not g: return dict(ok=False, why='z%d%s %s' % (zi, '+' if pos else '-', t), x=x, q=rr(en.q))
            lits[zi, pos] = ws; x2[zi, pos] = X2; mg = min(mg, m)
    return dict(ok=True, kind=kind, fb=f + b, MF=MF, eM=eM, lits=lits, x2=x2, marg=mg, nw=sum(len(v) for v in lits.values()), x=x, why='')
