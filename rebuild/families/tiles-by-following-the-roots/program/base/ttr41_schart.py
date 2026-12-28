#
# Every row f(x, y) becomes F(s, v) = v^d f(s / v, 1 / v) by ex_homog (twin of TTR41CX.HomogDef.Ex.homog: var 0 -> (var 0, 1),
# var 1 -> (cst 1, 1), var i >= 2 -> (var i, 0), cst -> (cst, 0); add / sub pad the lower degree by (* (var 1)^j), j > 0 only;
# mul adds degrees; neg keeps; pow k multiplies by k). Ratio pairs (phiN, phiD), (enN, enD) are padded to a common degree.
# rhoS = -((r2 z2) s^3 + r3 z3)  (v^3 = rhoS(s) on the cubic 1 + mu2 A2 x^3 + mu3 A3 y^3 = 0).
from tra1_mirror import V
_memo = {}
def padv(f, j): return f if j == 0 else ('mul', f, ('pow', ('var', 1), j))
def ex_homog(e):
    r = _memo.get(id(e))
    if r is not None and r[0] is e: return r[1]
    k = e[0]
    if k == 'var':
        out = (('var', 0), 1) if e[1] == 0 else ((('cst', False, 1), 1) if e[1] == 1 else (e, 0))
    elif k == 'cst': out = (e, 0)
    elif k in ('add', 'sub'):
        fa, da = ex_homog(e[1]); fb, db = ex_homog(e[2]); d = max(da, db)
        out = ((k, padv(fa, d - da), padv(fb, d - db)), d)
    elif k == 'mul':
        fa, da = ex_homog(e[1]); fb, db = ex_homog(e[2]); out = (('mul', fa, fb), da + db)
    elif k == 'neg':
        fa, da = ex_homog(e[1]); out = (('neg', fa), da)
    elif k == 'pow':
        fa, da = ex_homog(e[1]); out = (('pow', fa, e[2]), e[2] * da)
    else: raise ValueError(k)
    _memo[id(e)] = (e, out)
    return out
def homog_pair(n, d):
    fn, dn = ex_homog(n); fd, dd = ex_homog(d); m = max(dn, dd)
    return padv(fn, m - dn), padv(fd, m - dd), m
t2, r2, r3, z2, z3 = V(0), V(2), V(3), V(4), V(5)
rhoS = -((r2 * z2) * t2 ** 3 + r3 * z3)
def rows_s(R):
    """R: dict of AST tuples (quart, rho, main, check, phiN, phiD, enN, enD) of the x-chart -> the ratio-chart rows"""
    pN, pD, _ = homog_pair(R['phiN'], R['phiD']); eN, eD, _ = homog_pair(R['enN'], R['enD'])
    return {'quart': R['quart'], 'rho': rhoS.t, 'main': ex_homog(R['main'])[0], 'check': ex_homog(R['check'])[0],
            'phiN': pN, 'phiD': pD, 'enN': eN, 'enD': eD}
