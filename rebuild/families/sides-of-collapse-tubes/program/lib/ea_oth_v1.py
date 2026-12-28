import sys, os, math; sys.dont_write_bytecode = True; sys.path[:0] = [os.path.dirname(os.path.abspath(__file__))]
import ea_side_v1 as E, ea_lin_v1 as LN
from ea_side_v1 import XT
N = 1 << 20
def oth(TT):

    u = TT.box[0] / 2 ** 64; c = [z / u for z in LN.cen(TT)]; (a1, b1), (a2, b2) = ((round(z.real * N), round(z.imag * N)) for z in c)
    A, ef, eo = TT.envs(); I = LN.PR[TT.cls] + [('kmul', 8, N, 0), ('kmul', 0, a1, b1), ('sub', 10, 11), ('kmul', 9, N, 0), ('kmul', 0, a2, b2), ('sub', 13, 14)]
    r, _ = E.exact(I, eo, None, TT.TS); z = XT.gcstD(E.IR, 0, 0, 64); R1, R2 = (int(XT.gmagN(E.IR, XT.gsub(E.IR, r[i], z))) for i in (12, 15))
    s1, s2 = (a1 * a1 + b1 * b1) << 40, (a2 * a2 + b2 * b2) << 40; k1, k2 = math.isqrt(s1), math.isqrt(s2); K1, K2 = k1 + 1, k2 + 1; l = TT.box[0] - TT.box[1]
    lo = lambda k, R: k * l - R * N; hi = lambda K, R: K * l + R * N; m1, m2 = 82.8 * lo(k1, R1) / hi(K2, R2), 82.8 * lo(k2, R2) / hi(K1, R1)
    ok = TT.box[4] + TT.box[5] <= 1 << 64 and 10 * K2 <= 828 * k1 and N * (828 * R1 + 10 * R2) < (828 * k1 - 10 * K2) * l and 10 * K1 <= 828 * k2 and N * (828 * R2 + 10 * R1) < (828 * k2 - 10 * K1) * l
    return ((a1, b1, a2, b2, R1, R2, k1, K1, k2, K2) if ok else None), (m1, m2)
def weights(TT):

    import numpy as np
    A, ef, eo = TT.envs(); fl = E.frun(A, LN.PR[TT.cls], ef); u = TT.box[0] / 2 ** 64; w = np.zeros(3)
    for i, c in zip((8, 9), LN.cen(TT)):
        g = np.array(fl[i].c[0]);
        for k, m in enumerate(A.mon):
            if m == (1, 0, 0): g[k] -= c / u * TT.box[1] / 2 ** 64
        w += np.array([sum(abs(g[k]) for k, m in enumerate(A.mon) if m[x]) for x in range(3)]) / max(abs(c), 1e-12)
    return w
if __name__ == '__main__':
    import ea_coll_v1 as EC
    for f in sys.argv[1:]:
        for T in EC.tubes([f]):
            o, m = oth(T); print(T.name, T.cls, 'ok' if o else 'FAIL', '%.3f %.3f' % m)
