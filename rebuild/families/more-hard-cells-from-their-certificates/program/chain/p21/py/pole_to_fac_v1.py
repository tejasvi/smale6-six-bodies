import json
import sys
sys.path.insert(0, '@ROOT@/p21/py')
import refit_fac_v2 as Q
import numpy as np
T = Q.T
Z = 2. ** 64
prR, ouR = Q.RW['factored_mix1']


def plain(r2, r3, s, te, sg, z):
    t = s ** 3
    c, cb = 1 - 1j * t, 1 + 1j * t
    a2, eps, phi, lam, r13, r23 = z
    P, rc = cb + r2 * a2 * c, r3 * c
    d25, d35 = te * a2 * (1 + eps), -sg * P * (1 + phi) / rc
    d12 = lam ** -.5
    return a2, d25, d35, d12, d12 / r13, d12 / r23


def main():
    ids = None if sys.argv[3] == '-' else set(open(sys.argv[3]).read().split())
    fo = open(sys.argv[2], 'w')
    for ln in open(sys.argv[1]):
        r = json.loads(ln)
        rid = r.get('census_id') or r['id']
        if ids is not None and rid not in ids:
            continue
        pc, h = [int(v) for v in r['box']['pc'][:3]], [int(v) for v in r['box']['h'][:3]]
        par = [v / Z for v in pc]
        te, sg = int(r['box']['pc'][3]) // 2 ** 64, int(r['box']['pc'][4]) // 2 ** 64
        z = [complex(int(a), int(b)) / Z for a, b in r['seed']['x0']]
        best = None
        for s2, s3 in ((1, 1), (1, -1), (-1, 1), (-1, -1)):
            a2, d25, d35, d12, d13, d23 = plain(par[0], par[1], par[2], te, sg, z)
            x = np.array([a2, d25, d35, d12 / d25, s2 * d13 / d35, s3 * d23 / (d25 * d35)])
            f, J = Q.fval(par + list(x), prR, ouR)
            st = np.linalg.solve(J, f)
            e = float(np.abs(st / np.maximum(np.abs(x), 1e-30)).max())
            if best is None or e < best[0]:
                best = (e, x, (s2, s3))
        e, x, sgn = best
        for _ in range(8):
            f, J = Q.fval(par + list(x), prR, ouR)
            x = x - np.linalg.solve(J, f)
        f, J = Q.fval(par + list(x), prR, ouR)
        Yi = np.linalg.inv(J)
        x0 = [(int(round(v.real * Z)), int(round(v.imag * Z))) for v in x]
        y0 = [[(int(round(v.real * Z)), int(round(v.imag * Z))) for v in w] for w in Yi]
        o = r['orders']
        W = r['kit']['W']
        Ks = [T.mk_kit(g, 64, W) for g in range(max(o.values()) + 1)]
        try:
            ok, rad, A, it = Q.radii(Ks, o, pc, h, x0, y0, prR, ouR)
        except Exception as ex:
            ok, rad, it = False, [0] * 12, repr(ex)[:60]
        print(rid, 'mapping %.1e' % e, sgn, 'lam %.3g%+.3gj' % (z[3].real, z[3].imag), '|d12| %.3g |d13| %.3g |d23| %.3g |d25| %.3g |d35| %.3g' % tuple(abs(v) for v in (d12, d13, d23, d25, d35)), 'cond %.1e' % np.linalg.cond(J),
              'ok', ok, it, 'radii', ' '.join('%.1e' % (max(rad[j], rad[j + 6]) / Z) for j in range(6)), flush=True)
        if ok:
            fo.write(json.dumps(dict(id=rid + '#F', census_id=rid + '#F', cls='mix1', chart='factored_mix1', box=dict(pc=pc, h=h), seed=dict(x0=[list(v) for v in x0], Y0=[[list(v) for v in w] for w in y0]), orders=o, kit=r['kit'],
                                     radii=dict(rR=rad[:6], rI=rad[6:]), src='pole_to_fac_v1 of ' + rid)) + '\n')
            fo.flush()


if __name__ == '__main__':
    main()
