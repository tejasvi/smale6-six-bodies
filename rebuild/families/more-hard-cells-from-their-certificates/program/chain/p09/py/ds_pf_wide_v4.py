import itertools
import json
import math
import sys
sys.path.insert(0, '@ROOT@/p09/py')
sys.path.insert(0, '@ROOT@/p09/py/vendor')
sys.path.insert(0, '@ROOT@/p21/py')
import ds_pf_incl_twin_v1 as IT
import ds_pf_incl3_twin_v1 as I3
import restr_twin_v1 as RT
import pole_to_fac_v1 as PF
import numpy as np
KI, T, C, E = IT.KI, IT.T, IT.C, IT.E
S = 64


def isqrt_up(n):
    r = math.isqrt(n)
    return r if r * r == n else r + 1


def leaf_bounds(KM, regs, env):
    U2 = lambda k: T.mag1(KM, regs[k][0]) ** 2 + T.mag1(KM, regs[k][1]) ** 2
    loN = lambda x: max(2 * T.nDeg(KM, x, 0) - (T.n1(KM, x) + x.e), 0)
    L2 = lambda x: loN(x[0]) ** 2 + loN(x[1]) ** 2
    LA2, LA3, Lc3, LA4, LA5 = L2(regs[31]), L2(regs[36]), L2(env[14]), L2(regs[40]), L2(regs[45])
    if min(LA2, LA3, Lc3, LA4, LA5) <= 0:
        return None
    d = [0] * 6
    d[0] = max(T.mag1(KM, regs[49][0]), T.mag1(KM, regs[49][1]))
    d[1] = max(T.mag1(KM, regs[50][0]), T.mag1(KM, regs[50][1]))
    d[2] = isqrt_up(-(-U2(34) * 2 ** (2 * S) // LA2))
    E0 = isqrt_up(-(-U2(39) * 2 ** (4 * S) // (LA3 * Lc3)))
    Lc = math.isqrt(Lc3)
    W = isqrt_up(-(-U2(39) * 2 ** (4 * S) // LA3))
    E1 = -(-W // (2 * Lc - E0)) if 2 * Lc > E0 else E0
    E1 = min(E1, E0)
    d[3] = E1
    d[4] = -(-(E1 * isqrt_up(U2(41)) + isqrt_up(U2(44)) * 2 ** S) // math.isqrt(LA4))
    d[5] = -(-(E1 * isqrt_up(U2(31)) + isqrt_up(U2(48)) * 2 ** S) // math.isqrt(LA5))
    return d


def phi(r2, r3, s, te, sg, z):
    a2, d25, d35, d12, d13, d23 = PF.plain(r2, r3, s, te, sg, z)
    return np.array([a2, d25, d35, d12 / d25, d13 / d35, d23 / (d25 * d35)])


def main():
    polef, parf, outf, k, n = sys.argv[1:6]
    k, n = int(k), int(n)
    F = float(sys.argv[6]) if len(sys.argv) > 6 else 2.0
    sel = set(sys.argv[7].split(',')) if len(sys.argv) > 7 and sys.argv[7] != 'ALL' else None
    depth = int(sys.argv[8]) if len(sys.argv) > 8 else 2
    kmd = int(sys.argv[9]) if len(sys.argv) > 9 else 12
    pole = {}
    for f in polef.split(','):
        for ln in IT.opn(f):
            r = json.loads(ln)
            pole[r.get('census_id') or r['id']] = r
    out = open(outf, 'w')
    for i, ln in enumerate(IT.opn(parf)):
        if i % n != k:
            continue
        q = json.loads(ln)
        c = q['id'].split('#')[0]
        if sel is not None and c not in sel:
            continue
        p = pole.get(c)
        if p is None:
            continue
        o = q['orders']
        Ks = [T.mk_kit(g, 64, 192) for g in range(13)]
        KR, KC, KY = Ks[12], Ks[8], Ks[o['ydeg']]
        KMw = Ks[o['gM']]
        KI_ = Ks[kmd]
        po = p['orders']
        pcP, hP = [int(v) for v in p['box']['pc']], [int(v) for v in p['box']['h']]
        XP, _ = C.newton(Ks, 5, 6, po['cdeg'], po['ydeg'], pcP, hP, [tuple(int(v) for v in w) for w in p['seed']['x0']],
                         [[tuple(int(v) for v in w) for w in r] for r in p['seed']['Y0']], IT.PRP, IT.OUP)
        pc, h = [int(v) for v in q['box']['pc']], [int(v) for v in q['box']['h']]
        x0 = [tuple(int(v) for v in w) for w in q['seed']['x0']]
        X, Y = C.newton(Ks, 3, 6, o['cdeg'], o['ydeg'], pc, h, x0, [[tuple(int(v) for v in w) for w in r] for r in q['seed']['Y0']],
                        IT.PRF, IT.OUF)
        rRP, rIP = [int(v) for v in p['radii']['rR']], [int(v) for v in p['radii']['rI']]
        envP = E.envMof(KR, KI_, 6, pcP, hP, rRP, rIP, E.xR(KR, KC, XP))
        xF = E.xR(KR, KC, X)
        env0 = list(envP) + [T.ccast(KR, KI_, xF[j]) for j in range(6)]
        steps = [a for _ in range(depth) for a in (0, 1, 2)]
        mx, okb = [0] * 6, True
        for bits in itertools.product((False, True), repeat=len(steps)):
            env = env0
            for a, hi in zip(steps, bits):
                env = RT.envRestr(KI_, a, hi, env)
            regs, _fl = KI.kvalues(KI_, env, I3.PROG3)
            d = leaf_bounds(KI_, regs, env)
            if d is None:
                okb = False
                break
            mx = [max(mx[j], d[j]) for j in range(6)]
        par = [v / 2. ** 64 for v in pc]
        te, sg = pcP[3] // 2 ** 64, pcP[4] // 2 ** 64
        z = np.array([complex(int(a), int(b)) / 2. ** 64 for a, b in p['seed']['x0']])
        rz = np.array([(int(a) + int(b)) / 2. ** 64 for a, b in zip(p['radii']['rR'], p['radii']['rI'])])
        J = np.zeros((6, 6), complex)
        for j in range(6):
            e = 1e-6 * max(abs(z[j]), 1e-3)
            zp, zm = z.copy(), z.copy()
            zp[j] += e
            zm[j] -= e
            J[:, j] = (phi(*par, te, sg, zp) - phi(*par, te, sg, zm)) / (2 * e)
        img = np.abs(J) @ rz
        mn = [int(v) for v in q['radii']['rR'] + q['radii']['rI']]
        ok, worst = False, 'no bounds'
        wide = None
        if okb:
            BF = float(__import__("os").environ.get("PF_BF", "1.25"))
            wide = [max(mn[a], int(F * img[a % 6] * 2. ** 64) + mn[a], int(BF * mx[a % 6]) + 2) for a in range(12)]
            try:
                for _it in range(12):
                    ok, worst, A, M, _e = E.checkE(KR, KMw, KC, KY, 3, 6, IT.PRF, IT.OUF, pc, h, wide[:6], wide[6:], X, Y, detail=True)
                    if ok:
                        break
                    nd = [A[a] + sum(M[a][b] * wide[b] for b in range(12)) // 2 ** KR.S for a in range(12)]
                    if max(nd[a] / wide[a] for a in range(12)) > 50:
                        break
                    wide = [max(wide[a], int(1.05 * nd[a]) + 2) for a in range(12)]
            except Exception as ex:
                ok, worst = False, repr(ex)[:60]
        out.write(json.dumps({'cert': c, 'ok': bool(ok), 'bounds_ok': okb, 'depth': depth, 'kmd': kmd, 'bounds': mx,
                              'img': [float(v) for v in img], 'wide_rR': wide[:6] if wide else None, 'wide_rI': wide[6:] if wide else None,
                              'tight_rR': mn[:6], 'tight_rI': mn[6:], 'why': str(worst)[:40]}) + '\n')
        out.flush()


if __name__ == '__main__':
    main()
