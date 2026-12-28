import json
import sys
import time
sys.path.insert(0, '@ROOT@/p21/py')
import ds_fac_tree_v2 as F
import numpy as np
G, T, C, E, R, V = F.G, F.T, F.C, F.E, F.R, F.V
MH = '@ROOT@/p24/lean/MixHoTM/'
RW = {'factored_mix1': G.read_named(MH + 'RowsFM1.lean', 'prog', 'out'), 'huge_mix1': G.read_named(MH + 'RowsHM1.lean', 'prog', 'out')}
NP = 3
Z = 2. ** 64


def fval(env, prR, ouR):
    r = []
    for i in prR:
        t = i[0]
        if t == 'v':
            g = np.zeros(6, complex)
            if i[1] >= NP:
                g[i[1] - NP] = 1
            x = (env[i[1]], g)
        elif t == 'c':
            x = (complex(i[1], i[2]), np.zeros(6, complex))
        elif t == 'a':
            x = (r[i[1]][0] + r[i[2]][0], r[i[1]][1] + r[i[2]][1])
        elif t == 's':
            x = (r[i[1]][0] - r[i[2]][0], r[i[1]][1] - r[i[2]][1])
        elif t == 'm':
            a, b = r[i[1]], r[i[2]]
            x = (a[0] * b[0], a[0] * b[1] + b[0] * a[1])
        elif t == 'n':
            x = (-r[i[1]][0], -r[i[1]][1])
        elif t == 'k':
            w = complex(i[2], i[3])
            x = (r[i[1]][0] * w, r[i[1]][1] * w)
        elif t == 'p':
            a = r[i[1]]
            x = (a[0] ** i[2], i[2] * a[0] ** (i[2] - 1) * a[1])
        else:
            raise ValueError(t)
        r.append(x)
    return np.array([r[o][0] for o in ouR]), np.array([r[o][1] for o in ouR])


def radii(Ks, o, pc, h, x0, y0, prR, ouR):
    X, Y = C.newton(Ks, NP, 6, o['cdeg'], o['ydeg'], pc, h, x0, y0, prR, ouR)
    KR, KM, KC, KY = Ks[o['gR']], Ks[o['gM']], Ks[o['cdeg']], Ks[o['ydeg']]
    rad = [1 << 20] * 12
    ok = False
    A = None
    for it in range(12):
        ok, worst, A, M, _env = E.checkE(KR, KM, KC, KY, NP, 6, prR, ouR, pc, h, rad[:6], rad[6:], X, Y, detail=True)
        if ok:
            break
        need = [A[a] + sum(M[a][b] * rad[b] for b in range(12)) // 2 ** KR.S for a in range(12)]
        rad = [max(rad[a], int(1.05 * need[a]) + 2) for a in range(12)]
    return ok, rad, A, it


def main():
    ids = None if sys.argv[3] == '-' else set(open(sys.argv[3]).read().split())
    fo = open(sys.argv[2], 'w')
    for ln in open(sys.argv[1]):
        r = json.loads(ln)
        rid = r.get('census_id') or r['id']
        if ids is not None and rid not in ids:
            continue
        o = r['orders']
        prR, ouR = RW[r['chart']]
        pc, h = [int(v) for v in r['box']['pc']], [int(v) for v in r['box']['h']]
        W = r['kit']['W']
        old = [float(v) / Z for v in r['radii']['rR'] + r['radii']['rI']]
        print(rid, 'old radii', ' '.join('%.1e' % max(old[k], old[k + 6]) for k in range(6)), flush=True)
        for mode in sys.argv[4:]:
            t0 = time.time()
            if mode[0] == 's':
                cd = int(mode[1:].split(':')[0])
                gR = int(mode.split(':')[1]) if ':' in mode else max(o['gR'], cd)
                o2 = dict(o, cdeg=cd, gR=gR)
                parts = [(pc, h, [tuple(v) for v in r['seed']['x0']], [[tuple(v) for v in w] for w in r['seed']['Y0']])]
            else:
                o2 = dict(o)
                Ks = [T.mk_kit(g, 64, W) for g in range(max(o.values()) + 1)]
                X, _ = C.newton(Ks, NP, 6, o['cdeg'], o['ydeg'], pc, h, [tuple(v) for v in r['seed']['x0']], [[tuple(v) for v in w] for w in r['seed']['Y0']], prR, ouR)
                KC = Ks[o['cdeg']]
                D = [(T.digits(KC, x[0]), T.digits(KC, x[1])) for x in X]
                ax = [int(c) for c in mode[1:]]
                parts = []
                for k in range(2 ** len(ax)):
                    u, p2, h2 = [0., 0., 0.], list(pc), list(h)
                    for j, a in enumerate(ax):
                        sg = 1 if (k >> j) & 1 else -1
                        u[a] = .5 * sg
                        h2[a] = h[a] // 2
                        p2[a] = pc[a] + sg * (h[a] - h[a] // 2)
                    x = np.array([sum(complex(a[t], b[t]) / Z * u[0] ** t[0] * u[1] ** t[1] * u[2] ** t[2] for t in a) for a, b in D])
                    par = [v / Z for v in p2]
                    for _ in range(6):
                        f, J = fval(par + list(x), prR, ouR)
                        x = x - np.linalg.solve(J, f)
                    f, J = fval(par + list(x), prR, ouR)
                    Yi = np.linalg.inv(J)
                    parts.append((p2, h2, [(int(round(v.real * Z)), int(round(v.imag * Z))) for v in x], [[(int(round(v.real * Z)), int(round(v.imag * Z))) for v in w] for w in Yi]))
            Ks = [T.mk_kit(g, 64, W) for g in range(max(o2.values()) + 1)]
            for k, (p2, h2, x0, y0) in enumerate(parts):
                ok, rad, A, it = radii(Ks, o2, p2, h2, x0, y0, prR, ouR)
                print('  ', mode, k, 'ok', ok, 'steps', it, 'radii', ' '.join('%.1e' % (max(rad[j], rad[j + 6]) / Z) for j in range(6)), 'residual', ' '.join('%.1e' % (max(A[j], A[j + 6]) / Z) for j in range(6)), 'secs %.1f' % (time.time() - t0), flush=True)
                if ok:
                    n = dict(r)
                    n['census_id'] = n['id'] = '%s#%s_%d' % (rid, mode.replace(':', 'g'), k)
                    n['box'] = dict(pc=p2, h=h2)
                    n['seed'] = dict(x0=[list(v) for v in x0], Y0=[[list(v) for v in w] for w in y0])
                    n['orders'] = o2
                    n['radii'] = dict(rR=rad[:6], rI=rad[6:])
                    fo.write(json.dumps(n) + '\n')
                    fo.flush()


if __name__ == '__main__':
    main()
