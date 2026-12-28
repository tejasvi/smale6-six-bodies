#!/usr/bin/env python3
# tm2x.py: exact integer twin of HA1.GK.TM2 (TM2GK.TM) for k = 3: tmul, tmag, cteval, slopes, YF, Mm of a KDataT; used to check float bounds
S80 = 1 << 80
IDXX = [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]
cdiv_ = lambda x, d: -((-x) // d)
class XT2:
    def __init__(s, h):
        s.h = h; s.hh = [h[i] * h[j] for i, j in IDXX]; s.hs = sum(cdiv_(x, S80) + 1 for x in h) if True else 0; s.qs = sum(cdiv_(x, S80 * S80) + 1 for x in s.hh)
    def cst(s, x): return (x, (0, 0, 0), (0,) * 6, 0)
    def la(s, a): return cdiv_(sum(abs(x) * y for x, y in zip(a[1], s.h)), S80)
    def qa(s, a): return cdiv_(sum(abs(x) * y for x, y in zip(a[2], s.hh)), S80 * S80)
    def add(s, a, b): return (a[0] + b[0], tuple(x + y for x, y in zip(a[1], b[1])), tuple(x + y for x, y in zip(a[2], b[2])), a[3] + b[3])
    def neg(s, a): return (-a[0], tuple(-x for x in a[1]), tuple(-x for x in a[2]), a[3])
    def sub(s, a, b): return s.add(a, s.neg(b))
    def mul(s, a, b):
        ac, al, aq, ae = a; bc, bl, bq, be = b; q = []
        for k, (i, j) in enumerate(IDXX): q.append((ac * bq[k] + bc * aq[k] + (al[i] * bl[j] if i == j else al[i] * bl[j] + al[j] * bl[i])) // S80)
        La, Lb = s.la(a), s.la(b); Ta, Tb = La + s.qa(a) + ae, Lb + s.qa(b) + be
        return (ac * bc // S80, tuple((ac * y + bc * x) // S80 for x, y in zip(al, bl)), tuple(q), cdiv_(abs(ac) * be + abs(bc) * ae + Ta * Tb - La * Lb, S80) + 1 + s.hs + s.qs)
    def mag(s, a): return abs(a[0]) + s.la(a) + s.qa(a) + a[3]
    def cmul(s, z, w): return (s.sub(s.mul(z[0], w[0]), s.mul(z[1], w[1])), s.add(s.mul(z[0], w[1]), s.mul(z[1], w[0])))
    def ev(s, c, env, m):
        i = id(c)
        if i in m: return m[i]
        t = c[0]
        if t == 'c': r = (s.cst(int(c[1] * S80)), s.cst(int(c[2] * S80)))
        elif t == 'v': r = env[c[1]]
        elif t == 'add': a, b = s.ev(c[1], env, m), s.ev(c[2], env, m); r = (s.add(a[0], b[0]), s.add(a[1], b[1]))
        elif t == 'sub': a, b = s.ev(c[1], env, m), s.ev(c[2], env, m); r = (s.sub(a[0], b[0]), s.sub(a[1], b[1]))
        elif t == 'mul': r = s.cmul(s.ev(c[1], env, m), s.ev(c[2], env, m))
        elif t == 'neg': a = s.ev(c[1], env, m); r = (s.neg(a[0]), s.neg(a[1]))
        else: a = s.ev(c[1], env, m); r = (a[0], s.neg(a[1]))
        m[i] = r; return r
def envof_(D, rad):
    u = lambda t: tuple(S80 if i == t else 0 for i in range(3)); z = (0, (0, 0, 0), (0,) * 6, 0)
    return [((D['pc'][t], u(t), (0,) * 6, 0), z) for t in range(3)] + [((D['cR'][j], tuple(D['V'][j]), (0,) * 6, D['rR'][j] if rad else 0), (D['cI'][j], tuple(D['V'][6 + j]), (0,) * 6, D['rI'][j] if rad else 0)) for j in range(6)]
def Mm_(D, F):
    E = XT2(D['h']); env = envof_(D, True); vm = {}; S = [[None] * 6 for _ in range(6)]
    def dv(c, j, m):
        i = id(c)
        if i in m: return m[i]
        t = c[0]
        if t == 'c': r = None
        elif t == 'v': r = (E.cst(S80), E.cst(0)) if c[1] == 3 + j else None
        elif t in ('add', 'sub'):
            a, b = dv(c[1], j, m), dv(c[2], j, m)
            if b is not None and t == 'sub': b = (E.neg(b[0]), E.neg(b[1]))
            r = b if a is None else (a if b is None else (E.add(a[0], b[0]), E.add(a[1], b[1])))
        elif t == 'mul':
            a, b = dv(c[1], j, m), dv(c[2], j, m); x = None if a is None else E.cmul(a, E.ev(c[2], env, vm)); y = None if b is None else E.cmul(E.ev(c[1], env, vm), b); r = y if x is None else (x if y is None else (E.add(x[0], y[0]), E.add(x[1], y[1])))
        else: a = dv(c[1], j, m); r = None if a is None else (E.neg(a[0]), E.neg(a[1]))
        m[i] = r; return r
    for j in range(6):
        m = {}
        for i in range(6): S[i][j] = dv(F[i], j, m) or (E.cst(0), E.cst(0))
    srv = lambda a, b: (S[a][b][0] if b < 6 else E.neg(S[a][b - 6][1])) if a < 6 else (S[a - 6][b][1] if b < 6 else S[a - 6][b - 6][0]); out = []
    for a in range(12):
        row = []
        for b in range(12):
            t = E.cst(0)
            for c in range(12): t = E.add(t, E.mul((D['Y'][a][c], tuple(D['Y1'][s][a][c] for s in range(3)), (0,) * 6, 0), srv(c, b)))
            row.append(E.sub(E.cst(S80 if a == b else 0), t))
        out.append(row)
    return E, out
if __name__ == '__main__':
    import sys
    sys.path.insert(0, sys.path[0])
    from sg_prod import *
    D = lmod(sys.argv[1])[int(sys.argv[2])]; ch = sys.argv[3]; F, fo = chart(ch); E, M = Mm_(D, F); X = np.array([[E.mag(x) / 2.0 ** 80 for x in r] for r in M]); P = Par([D]); Y = slope_bounds(P, F, np.array([0]))[0]; np.set_printoptions(precision=3, linewidth=220)
    A = 2.0 ** -57 * (1 + abs(P.Y[0]).sum(-1))[:, None]; B_ = X / (Y * 1.01 + A); print('exact over bound used'); print(B_); print('worst', B_.max(), 'at', np.unravel_index(B_.argmax(), B_.shape)); i, j = np.unravel_index(B_.argmax(), B_.shape); print('exact', X[i, j], 'float', Y[i, j], 'c l q e', M[i][j][0] / 2.0 ** 80, E.la(M[i][j]) / 2.0 ** 80, E.qa(M[i][j]) / 2.0 ** 80, M[i][j][3] / 2.0 ** 80)
