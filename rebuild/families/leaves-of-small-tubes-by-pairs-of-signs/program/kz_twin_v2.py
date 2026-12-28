#!/usr/bin/env python3
"""kz_twin_v2.py: exact twin of KZK.MdlV1 / LeafZV1 (Lean): models of the state of a chart box (the certificates, unknowns P, one or two zeros) over a sub-box
with centre A and half width W (whole numbers, unit 2^-64), the polynomials cut at degree dg (the rest in the radius rd); the heavy pack with mirrors (the t3_hvm_twin_v1) on them."""
import sys, os, math, cmath
sys.dont_write_bytecode = True; HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); os.environ['T3PY'] = HERE; sys.set_int_max_str_digits(0)
import t3_twin_v8 as T, t3_hv_twin_v1 as HV, t3_hvm_twin_v1 as M
Q2 = T.Q2; K = Q2.K; S = T.S; qmul, qadd, qsub, qcst, qwid, qsup, qrsq, qinv, cok, cx, dy, k0 = T.qmul, T.qadd, T.qsub, T.qcst, T.qwid, T.qsup, T.qrsq, T.qinv, T.cok, T.cx, T.dy, T.k0
T.tubeM = lambda c: c
QV = [Q2.qlift((K.packLin(Q2.L, 64, 0, S, k), Q2.cE(0))) for k in range(3)]
ONE = T.ONE; ZERO = qcst((0, 0))
MO = [(d - i, i - j, j) for d in range(9) for i in range(d + 1) for j in range(i + 1)]
def ixT(e): d = sum(e); i = e[1] + e[2]; return d * (d + 1) * (d + 2) // 6 + i * (i + 1) // 2 + e[2]
unz = lambda f: -(f // 2) if f % 2 == 1 else f // 2
co = lambda s, e: unz((s >> (96 * ixT(e))) % (1 << 96))
def evH(f, x, l):
    r = f(l[-1])
    for c in reversed(l[:-1]): r = qadd(f(c), qmul(x, r))
    return r
class Box:
    def __init__(s, b, EX, dg=6):
        s.b, s.EX, s.dg = b, [list(map(int, r)) for r in EX], dg; C = b['C']; s.n = int(C['N']); s.J = int(b['J']) if b['kind'].lower() == 'two' else 0; s.c, s.h = [int(v) for v in b['ci']], [int(v) for v in b['hi_']]
        s.st = [int(C['cen_st'][l][0][0]) for l in range(s.n)] + [int(C['cen_st'][l][0][1]) for l in range(s.n)]; hi = [e for e in MO if sum(e) > dg]; ts = [sum(abs(co(x, e)) for e in hi) for x in s.st]; rin = [int(v) for v in C['rinN']]
        s.rin = rin; s.tl = [ts[j] + ts[s.n + j] for j in range(s.n)]; s.rd = [rin[j] + rin[s.n + j] + s.tl[j] for j in range(s.n)]
        s.cf = [[[[(co(s.st[l], (i, j, k)), co(s.st[s.n + l], (i, j, k))) for k in range(dg + 1 - i - j)] for j in range(dg + 1 - i)] for i in range(dg + 1)] for l in range(s.n)]
    def tv(s, A, W): return [qadd(qcst((A[k], 0)), qmul(qcst((W[k], 0)), QV[k])) for k in range(3)]
    def y(s, j, tv): return qwid(evH(lambda l2: evH(lambda l1: evH(qcst, tv[2], l1), tv[1], l2), tv[0], s.cf[j]), s.rd[j])
    def ys(s, A, W, js=None): tv = s.tv(A, W); return tv, {j: s.y(j, tv) for j in (js if js is not None else range(s.n))}
    def rho(s, tv):
        p = [qadd(qcst((s.c[k], 0)), qmul(qcst((s.h[k], 0)), tv[k])) for k in range(3)]; r = []
        def pr(l):
            if not l: return ONE
            x = l[-1]
            for z in reversed(l[:-1]): x = qmul(z, x)
            return x
        for j in (1, 2, 3):
            up = [p[k] for k in range(3) for _ in range(max(0, s.EX[k][j] - s.EX[k][0]))]; dn = [p[k] for k in range(3) for _ in range(max(0, s.EX[k][0] - s.EX[k][j]))]; r.append(qmul(pr(up), qinv(pr(dn))) if dn else pr(up))
        return r
    def hq(s, y): return [y[10 + j] if j < s.J else ONE if j == s.J else y[9 + j] for j in range(10)]
    def dval(s, q):   # value of D at a point q of the cube (floating point)
        r = 0.
        for i, a in enumerate(s.cf[19]):
            for j, b in enumerate(a):
                for k, c in enumerate(b): r += complex(*c) * q[0] ** i * q[1] ** j * q[2] ** k
        return r / S
    def root(s, y, seed): return qmul(y[19], qrsq(y[19], seed))
    def models(s, A, W, sh, tv=None, y=None):
        """sh: ('root', seed), ('disc', R)"""
        if y is None: tv, y = s.ys(A, W)
        h = s.hq(y)
        if sh[0] == 'disc': u = [qwid(y[j], sh[1] * qsup(h[j]) // S + 1) for j in range(10)]
        else: d = s.root(y, sh[1]); u = [qadd(y[j], qmul(d, h[j])) for j in range(10)]
        return dict(rho=s.rho(tv), u=u)
def posG(g, x): v = qsub(qmul(qcst(g), x), ONE); return cok(v) and qsup(v) < S
def rootOK(bx, y, seed, g): q = qrsq(y[19], seed); return cok(q) and posG(g, qmul(y[19], q))
def discOK(bx, y, R): return cok(y[19]) and qsup(y[19]) * S <= R * R and all(cok(v) for v in bx.hq(y))
neg = lambda z: (-z[0], -z[1])
def seeds(z):
    """seed of the inverse root and the direction g for D near z"""
    r = cmath.sqrt(z); return dy(1 / r), dy(1 / r)
def heavy(Dm, rot=0, its=(2, 3), frames=('plain', 'mirror')):
    try: B, info = M.searchX(Dm, 10 + rot, its=its, stop=1, frames=frames)
    except (M.Fail, T.Fail, Q2.Fail) as ex: return None, dict(fails=[str(ex)[:120]])
    return (None if info['fails'] else B), info
