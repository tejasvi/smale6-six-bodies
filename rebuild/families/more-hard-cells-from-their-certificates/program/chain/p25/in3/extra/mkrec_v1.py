import json, sys
AV = list(sys.argv); A_ = '@ROOT@/'; sys.path.insert(0, A_ + 'p17/szb/sh'); sys.argv = ['x']
import canc_v3 as C
sys.argv = AV; mp = C.mp; ONE = 2 ** 64


def jac(par, z):
    F = C.chart(par + z); J = mp.matrix(6, 6)
    for j in range(6):
        h = mp.mpf(10) ** -25 * (1 + abs(z[j])); w = list(z); w[j] += h; g = C.chart(par + w)
        for i in range(6): J[i, j] = (g[i] - F[i]) / h
    return J


fx = lambda z: [int(mp.nint(z.real * ONE)), int(mp.nint(z.imag * ONE))]


def rec(a, b, s, z0, h, rad=1e-9):
    par = [mp.mpc(a), mp.mpc(b), mp.mpc(s)]; z, res = C.newton(par, [mp.mpc(x) for x in z0]); Y = jac(par, z) ** -1; rr = [int(abs(x) * rad * ONE) + 1 for x in z]
    return dict(pc=[int(mp.nint(mp.mpf(x) * ONE)) for x in (a, b, s)], h=[int(mp.nint(mp.mpf(x) * ONE)) for x in h], x0=[fx(x) for x in z], y0=[[fx(Y[i, j]) for j in range(6)] for i in range(6)], rR=rr, rI=rr), z, res


if __name__ == '__main__':
    q = json.loads(open(A_ + 'p31/creg/phi/c11/hall/RECS.jsonl').readline()); par, z = C.center(q); z, res = C.newton(par, z); Y = jac(par, z) ** -1; W = q['seed']['Y0']; print('res %.0e' % res)
    d1 = max(abs(mp.mpc(int(W[i][j][0]), int(W[i][j][1])) / ONE - Y[i, j]) for i in range(6) for j in range(6)); d2 = max(abs(mp.mpc(int(W[i][j][0]), int(W[i][j][1])) / ONE - Y[j, i]) for i in range(6) for j in range(6)); print('difference to the inverse %.2e, to its transpose %.2e, size %.2e' % (d1, d2, max(abs(Y[i, j]) for i in range(6) for j in range(6))))
