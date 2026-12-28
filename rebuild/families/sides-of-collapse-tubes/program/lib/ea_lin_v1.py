import sys, os, math; sys.dont_write_bytecode = True; sys.path[:0] = [os.path.dirname(os.path.abspath(__file__))]
import ea_side_v1 as E
from ea_side_v1 import digs, XT
P0 = [('var', 0), ('var', 2), ('var', 3), ('kmul', 1, 0, 1), ('cst', 1, 0), ('sub', 4, 3)]
PR = {'mix1': P0 + [('mul', 2, 5), ('mul', 3, 0), ('add', 6, 0), ('add', 6, 7)], 'mix2': P0 + [('mul', 0, 5), ('mul', 3, 2), ('add', 6, 7), ('add', 6, 2)], 'mix3': P0 + [('mul', 3, 0), ('mul', 3, 2), ('sub', 6, 2), ('sub', 0, 7)]}
def cen(TT):
    kr, ki = (digs(w, len(TT.TS))[0] / 2 ** 64 for w in TT.cen[0][0]); a, u, t = complex(kr, ki), TT.box[0] / 2 ** 64, TT.box[4] / 2 ** 64; it = 1j * t; m = 1 - it
    return {'mix1': (a * m + u, a * m + it * u), 'mix2': (u * m + it * a, u * m + a), 'mix3': (it * u - a, u - it * a)}[TT.cls]
def lin(TT):

    A, ef, eo = TT.envs(); r, _ = E.exact(PR[TT.cls], eo, None, TT.TS); o = []
    for i, c in zip((8, 9), cen(TT)): a, b = round(c.real * 2 ** 40), round(c.imag * 2 ** 40); o.append((a, b, 40, int(XT.gmagN(E.IR, XT.gsub(E.IR, r[i], XT.gcstD(E.IR, a, b, 40)))) + 1))
    return o
def nrm(o):

    s = (o[0] ** 2 + o[1] ** 2) << 48; a = math.isqrt(s); return a - o[3], a + 1 + o[3]
def test(o): (a, A), (b, B) = nrm(o[0]), nrm(o[1]); return a > 0 and b > 0 and 6859 * a * a > B * B and 6859 * b * b > A * A, (a / 2 ** 64, A / 2 ** 64, b / 2 ** 64, B / 2 ** 64)
if __name__ == '__main__':
    import ea_coll_v1 as EC
    for f in sys.argv[1:]:
        for T in EC.tubes([f]):
            o = lin(T); ok, v = test(o); u = T.box[0] / 2 ** 64; print(T.name, T.cls, 'ok' if ok else 'FAIL', 'L1/u %.4f..%.4f L2/u %.4f..%.4f' % tuple(x / u for x in v), 'u %.4f+-%.4f t %.4f' % (u, T.box[1] / 2 ** 64, (T.box[4] + T.box[5]) / 2 ** 64))
