#!/usr/bin/env python3
# sg_test2.py KEY [max files] [every]: sign test on the certified leaves of the dev charts with equation rows added: Im(KN conj KD) + Re(sum lam_j F_j), lam_j one complex constant per leaf, floats
import sys, glob
sys.path.insert(0, sys.path[0])
from sg_test1 import *
def jac(c, env, k, memo):   # value and derivative at points (complex arrays), forward mode in unknown k
    i = id(c)
    if i in memo: return memo[i]
    t = c[0]; f = lambda x: jac(x, env, k, memo)
    if t == 'c': r = (complex(c[1], c[2]), 0.0)
    elif t == 'v': r = (env[c[1]], 1.0 if c[1] == 3 + k else 0.0)
    elif t == 'add': a, b = f(c[1]), f(c[2]); r = (a[0] + b[0], a[1] + b[1])
    elif t == 'sub': a, b = f(c[1]), f(c[2]); r = (a[0] - b[0], a[1] - b[1])
    elif t == 'mul': a, b = f(c[1]), f(c[2]); r = (a[0] * b[0], a[1] * b[0] + a[0] * b[1])
    elif t == 'neg': a = f(c[1]); r = (-a[0], -a[1])
    else: raise ValueError('conj')
    memo[i] = r; return r
def chartF(ch):
    t = open(B + 'E3/Ch/%s.lean' % ch).read(); out = []
    for n in range(6):
        m = re.search(r'def r%d : CE :=\s*(\(.*?\))\s*(?:\n\s*\n|\Z)' % n, t, re.S); out.append(parse(m.group(1)))
    return out
def shifted(E, env, d, F, rr):
    n = E.n; pt = [env[i][0].c + 1j * env[i][1].c for i in range(9)]
    g = np.zeros((n, 6), complex); J = np.zeros((n, 6, 6), complex)
    for k in range(6):
        m = {}; kn, kd = jac(d['KN'], pt, k, m), jac(d['KD'], pt, k, m)
        g[:, k] = -1j * np.conj(kd[0]) * kn[1] + 1j * np.conj(kn[0]) * kd[1]
        for j in range(6): J[:, j, k] = jac(F[j], pt, k, m)[1]
    lam = -np.linalg.solve(np.transpose(J, (0, 2, 1)), g[:, :, None])[:, :, 0]   # sum_j lam_j F_{j,k} = - g_k
    return lam
if __name__ == '__main__':
    key = sys.argv[1]; mx = int(sys.argv[2]) if len(sys.argv) > 2 else 10 ** 9; ev_ = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    fs = sorted(glob.glob(B + 'E4/L/*/*%s*.lean' % key))[::ev_][:mx]; rows = [r for f in fs for r in leaves(f)]; print(key, len(fs), 'modules', len(rows), 'leaves')
    for ch in sorted(set(r['ch'] for r in rows)):
        rr = [r for r in rows if r['ch'] == ch]; E, env, pc, h = load(rr); d = defs(B + 'E3/K/%s.lean' % ch, ['KN', 'KD']); F = chartF(ch); m = {}
        kn, kd = ev(E, d['KN'], env, m), ev(E, d['KD'], env, m); K = cmul(E, kn, (kd[0], E.neg(kd[1]))); r0 = E.rad(K[1]); ok0 = abs(K[1].c) > r0
        lam = shifted(E, env, d, F, rr); T = K[1]; one = E.cst(1)
        for j in range(6):
            fj = ev(E, F[j], env, m); a, b = lam[:, j].real, lam[:, j].imag
            la = TM(a.copy(), np.zeros((E.n, 3)), np.zeros((E.n, 6)), np.zeros(E.n)); lb = TM(b.copy(), np.zeros((E.n, 3)), np.zeros((E.n, 6)), np.zeros(E.n))
            T = E.add(T, E.sub(E.mul(la, fj[0]), E.mul(lb, fj[1])))
        r1 = E.rad(T); ok1 = abs(T.c) > r1; q = r1 / abs(T.c)
        print(ch, len(rr), 'leaves: present test', int(ok0.sum()), 'with rows', int(ok1.sum()), '| worst err/value %.3g' % q.max(), 'largest lam %.3g' % abs(lam).max(), '| of the failed: err/value', np.array2string(np.sort(q[~ok1])[:6], precision=2))
        bad = np.where(~ok1)[0]
        for j in list(bad[:3]): print('   u %.4g+-%.2g s %.4g+-%.2g t %.4g+-%.2g value %.3g L %.3g Q %.3g e %.3g' % (pc[j, 0], h[j, 0], pc[j, 1], h[j, 1], pc[j, 2], h[j, 2], T.c[j], E.L(T)[j], E.Q(T)[j], T.e[j]))
