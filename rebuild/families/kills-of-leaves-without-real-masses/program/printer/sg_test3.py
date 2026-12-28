#!/usr/bin/env python3
# sg_test3.py KEY [max files] [every]: sign test with REFINED radii (size of inverse x equations on the affine model, times 1.3), without and with equation rows added; floats
import sys, glob
sys.path.insert(0, sys.path[0])
from sg_test2 import *
def refine(E, env, F):
    n = E.n; pt = [env[i][0].c + 1j * env[i][1].c for i in range(9)]; J = np.zeros((n, 6, 6), complex)
    for k in range(6):
        m = {}
        for j in range(6): J[:, j, k] = jac(F[j], pt, k, m)[1]
    Y = np.linalg.inv(J); z = np.zeros(n)
    e0 = [env[i] if i < 3 else tuple(TM(a.c, a.l, a.q, z.copy()) for a in env[i]) for i in range(9)]; m = {}; f = [ev(E, F[j], e0, m) for j in range(6)]; out = list(env[:3]); rr = []
    for k in range(6):
        R = E.cst(0); I = E.cst(0)
        for j in range(6):
            a, b = Y[:, k, j].real, Y[:, k, j].imag; s = lambda x, c: TM(x.c * c, x.l * c[:, None], x.q * c[:, None], x.e * abs(c))
            R = E.add(R, E.sub(s(f[j][0], a), s(f[j][1], b))); I = E.add(I, E.add(s(f[j][1], a), s(f[j][0], b)))
        r1 = 1.3 * (abs(R.c) + E.rad(R)); r2 = 1.3 * (abs(I.c) + E.rad(I)); rr.append((r1, r2)); o = env[3 + k]
        out.append((TM(o[0].c, o[0].l, o[0].q, np.minimum(r1, o[0].e)), TM(o[1].c, o[1].l, o[1].q, np.minimum(r2, o[1].e))))
    return out, rr, J
if __name__ == '__main__':
    key = sys.argv[1]; mx = int(sys.argv[2]) if len(sys.argv) > 2 else 10 ** 9; ev_ = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    fs = sorted(glob.glob(B + 'E4/L/*/*%s*.lean' % key))[::ev_][:mx]; rows = [r for f in fs for r in leaves(f)]; print(key, len(fs), 'modules', len(rows), 'leaves')
    for ch in sorted(set(r['ch'] for r in rows)):
        rr = [r for r in rows if r['ch'] == ch]; E, env, pc, h = load(rr); d = defs(B + 'E3/K/%s.lean' % ch, ['KN', 'KD']); F = chartF(ch)
        en2, rad, J = refine(E, env, F); red = np.median(np.array([[env[3 + k][0].e / rad[k][0]] for k in range(6)]).reshape(6, -1), axis=1); res = []
        for e in (env, en2):
            m = {}; kn, kd = ev(E, d['KN'], e, m), ev(E, d['KD'], e, m); K = cmul(E, kn, (kd[0], E.neg(kd[1]))); q0 = E.rad(K[1]) / abs(K[1].c)
            lam = shifted(E, e, d, F, rr); T = K[1]
            for j in range(6):
                fj = ev(E, F[j], e, m); a, b = lam[:, j].real, lam[:, j].imag; s = lambda x, c: TM(x.c * c, x.l * c[:, None], x.q * c[:, None], x.e * abs(c))
                T = E.add(T, E.sub(s(fj[0], a), s(fj[1], b)))
            res += [q0, E.rad(T) / abs(T.c)]
        print(ch, len(rr), 'leaves; passes: delivered radii %d, with rows %d; REFINED radii %d, with rows %d; either refined %d' % tuple([int((q < 1).sum()) for q in res] + [int((np.minimum(res[2], res[3]) < 1).sum())]), '| radii smaller by (median)', np.array2string(red, precision=1))
        b = np.minimum(res[2], res[3]); bad = np.where(b >= 1)[0]
        for j in list(bad[np.argsort(-b[bad])][:4]): print('   u %.4g+-%.2g s %.4g+-%.2g t %.4g+-%.2g refined err/value %.3g with rows %.3g' % (pc[j, 0], h[j, 0], pc[j, 1], h[j, 1], pc[j, 2], h[j, 2], res[2][j], res[3][j]))
