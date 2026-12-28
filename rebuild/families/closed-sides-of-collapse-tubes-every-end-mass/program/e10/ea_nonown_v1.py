import sys, os; sys.dont_write_bytecode = True; sys.path[:0] = [os.path.dirname(os.path.abspath(__file__))]
from fractions import Fraction as Q
def add(I, J): return (I[0] + J[0], I[1] + J[1])
def neg(I): return (-I[1], -I[0])
def sq(I): return (I[0] ** 2, I[1] ** 2) if I[0] >= 0 else ((I[1] ** 2, I[0] ** 2) if I[1] <= 0 else (Q(0), max(I[0] ** 2, I[1] ** 2)))
def mul(I, J): p = [a * b for a in I for b in J]; return (min(p), max(p))
def radd(R, S): return (add(R[0], S[0]), add(R[1], S[1]))
def rneg(R): return (neg(R[0]), neg(R[1]))
def rmul(R, S): return (add(mul(R[0], S[0]), neg(mul(R[1], S[1]))), add(mul(R[0], S[1]), mul(R[1], S[0])))
def nsq(R): return add(sq(R[0]), sq(R[1]))
ONE_ = ((Q(1), Q(1)), (Q(0), Q(0)))
def up(t): return ((1 - 2 * t * t, Q(1)), (Q(0), 2 * t))
def um(t): return ((1 - 2 * t * t, Q(1)), (-2 * t, Q(0)))
def yrect(cls, X, t): return radd(up(t), X) if cls == 'mix1' else (radd(ONE_, rmul(X, up(t))) if cls == 'mix2' else rmul(radd(ONE_, X), um(t)))
OWN = {'mix1': None, 'mix2': None, 'mix3': None}
def giv(k, X, Y): return add(nsq(radd(X, Y)), (Q(-1), Q(-1))) if k == 0 else (add(nsq(X), neg(nsq(radd(ONE_, Y)))) if k == 1 else add(nsq(Y), neg(nsq(radd(ONE_, X)))))
def lden(k, X, Y): return radd(radd(X, Y), rneg(ONE_)) if k == 0 else (radd(radd(ONE_, Y), rneg(X)) if k == 1 else radd(radd(ONE_, X), rneg(Y)))
def liv(k, X, Y): a = nsq(lden(k, X, Y)); return add((6859 * a[0], 6859 * a[1]), neg(nsq(radd(radd(X, Y), ONE_))))
def combos(cls, X, t):
    k = {'mix1': 0, 'mix2': 1, 'mix3': 2}[cls]; Y = yrect(cls, X, t); o = {}
    for b2 in (0, 1):
        for b3 in (0, 1):
            A, B = X if b2 else rneg(X), Y if b3 else rneg(Y); g, l = giv(k, A, B), liv(k, A, B); o[b2, b3] = (g, l, g[1] < 0 or g[0] > 0 or l[0] > 0)
    return o
def xrect(TT, kr, ki, R, ul, uh):
    S = Q(1, 2 ** 64); a = ((Q(kr) - R) * S, (Q(kr) + R) * S), ((Q(ki) - R) * S, (Q(ki) + R) * S); r = (1 / uh, 1 / ul); return (mul(r, a[0]), mul(r, a[1]))
if __name__ == '__main__':
    import ea_coll_v1 as EC, ea_leaf_v1 as LF
    for T in EC.tubes(sys.argv[1:]):
        kr, ki, R = LF.rect_disc(T); b = T.box; u0, u1 = Q(b[0] - b[1], 2 ** 64), Q(b[0] + b[1], 2 ** 64); th = Q(b[4] + b[5], 2 ** 64)
        X = xrect(T, kr, ki, R, u0, u1); o = combos(T.cls, X, th)
        print(T.name, T.cls, 'u %.5f..%.5f t %.2e a2 %.5f%+.5fi R %.1e X %.4f..%.4f' % (u0, u1, th, kr / 2 ** 64, ki / 2 ** 64, R / 2 ** 64, X[0][0], X[0][1]), {k: ('%.4f..%.4f' % (v[0][0], v[0][1]), '%.3g' % v[1][0], v[2]) for k, v in o.items()})
