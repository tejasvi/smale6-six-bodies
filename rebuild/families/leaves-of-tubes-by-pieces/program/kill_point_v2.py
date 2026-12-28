import sys, types, numpy as np, os
src = open(os.path.dirname(os.path.abspath(__file__)) + '/f30_t1poly_v1.py').read().rstrip(); T = types.ModuleType('t1'); exec(compile(src[:-len('main()')], 't1', 'exec'), T.__dict__)
W = np.exp(2j * np.pi / 3); PA = T.PAIRS
def kills(rho, u):
    m = np.array([1.0, *rho]); M = m.sum(); S = sum(m[a] * m[b] for a, b in PA); E = sum(m[a] * m[b] * u[4 + k] * (1 + u[a] * u[b]) for k, (a, b) in enumerate(PA)); h = []; c = []
    for k in range(3):
        e = E * W ** k; h.append(1 - e.real / S); Mt = (262144 * e.imag ** 6 / (27 * M * M)) ** .1; et = e.real - abs(e.imag) / 3 ** .5
        c.append(1 - ((M + Mt) / M) ** (1 / 3) * et / (S + M * Mt) if abs(e.imag) > 1e-9 * abs(e) else -9.0)
    q = []
    for err, z in T.positions(u):
        X = z - (m * z).sum() / M; a = m * np.abs(X) ** -.5; q.append((a / (a.sum() - a)).max())
    return min(q) - 1, h, c, E / S
if __name__ == '__main__':
    with open(sys.argv[2], 'w') as fo:
        fo.write('name\tm1\tm2\tm3\tT1\thold0\thold1\thold2\tc71_0\tc71_1\tc71_2\tQ3\tbest\tE_re/S\tE_im/S\n')
        for ln in open(sys.argv[1]):
            f = ln.rstrip('\n').split('\t'); rho = [float(x) for x in f[2:5]]; v = np.array([float(x) for x in f[12:32]]); u = v[0::2] + 1j * v[1::2]; t, h, c, e = kills(rho, u); q3 = min(max(a, b) for a, b in zip(h, c))
            fo.write('\t'.join([f[5]] + ['%g' % x for x in rho] + ['%.4g' % x for x in [t, *h, *c, q3, max(t, q3), e.real, e.imag]]) + '\n')
