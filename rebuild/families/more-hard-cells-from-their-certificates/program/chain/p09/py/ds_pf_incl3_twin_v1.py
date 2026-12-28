import json
import sys
sys.path.insert(0, '@ROOT@/p09/py')
import ds_pf_incl_twin_v1 as IT
KI, T, C, E = IT.KI, IT.T, IT.C, IT.E

PROG3 = [('v', i) for i in range(17)] + [
    ('c', 1, 0), ('p', 2, 3), ('k', 18, 0, 1), ('s', 17, 19), ('a', 17, 19), ('m', 0, 5), ('m', 22, 20),
    ('a', 21, 23), ('a', 17, 6), ('a', 17, 7), ('m', 3, 5), ('m', 27, 25), ('m', 4, 24), ('m', 29, 26), ('m', 20, 1),
    ('n', 30),
    ('m', 13, 31), ('s', 32, 33),
    ('m', 28, 28), ('m', 35, 8),
    ('m', 14, 14), ('m', 37, 36), ('s', 17, 38),
    ('m', 9, 32), ('m', 28, 31), ('m', 14, 41), ('m', 15, 40), ('s', 42, 43),
    ('m', 10, 32), ('m', 14, 31), ('m', 16, 45), ('s', 46, 47),
    ('s', 5, 11), ('s', 28, 12)]
assert len(PROG3) == 51


def main():
    polef, parf, widef, certs = sys.argv[1:5]
    kmd = int(sys.argv[5]) if len(sys.argv) > 5 else 7
    outf = sys.argv[6] if len(sys.argv) > 6 else None
    pole, par, wide = {}, {}, {}
    for f in polef.split(','):
        for ln in IT.opn(f):
            r = json.loads(ln)
            pole[r.get('census_id') or r['id']] = r
    for ln in IT.opn(parf):
        r = json.loads(ln)
        par[r['id'].split('#')[0]] = r
    for ln in IT.opn(widef):
        r = json.loads(ln)
        wide[r['cert']] = r
    Ks = [T.mk_kit(g, 64, 192) for g in range(13)]
    KR, KC, KM = Ks[12], Ks[8], Ks[kmd]
    S = 64
    Z = 2. ** S
    out = open(outf, 'w') if outf else None
    sel = list(par) if certs == 'ALL' else certs.split(',')
    for cert in sel:
        if cert not in pole or cert not in par:
            continue
        p, q = pole[cert], par[cert]
        po, fo = p['orders'], q['orders']
        pcP, hP = [int(v) for v in p['box']['pc']], [int(v) for v in p['box']['h']]
        XP, _ = C.newton(Ks, 5, 6, po['cdeg'], po['ydeg'], pcP, hP, [tuple(int(v) for v in w) for w in p['seed']['x0']],
                         [[tuple(int(v) for v in w) for w in r] for r in p['seed']['Y0']], IT.PRP, IT.OUP)
        pcF, hF = [int(v) for v in q['box']['pc']], [int(v) for v in q['box']['h']]
        XF, _ = C.newton(Ks, 3, 6, fo['cdeg'], fo['ydeg'], pcF, hF, [tuple(int(v) for v in w) for w in q['seed']['x0']],
                         [[tuple(int(v) for v in w) for w in r] for r in q['seed']['Y0']], IT.PRF, IT.OUF)
        envP = E.envMof(KR, KM, 6, pcP, hP, [int(v) for v in p['radii']['rR']], [int(v) for v in p['radii']['rI']], E.xR(KR, KC, XP))
        xF = E.xR(KR, KC, XF)
        env = list(envP) + [T.ccast(KR, KM, xF[j]) for j in range(6)]
        regs, flag = KI.kvalues(KM, env, PROG3)
        U = lambda k: T.mag1(KM, regs[k][0]) + T.mag1(KM, regs[k][1])
        loN = lambda x: max(2 * T.nDeg(KM, x, 0) - (T.n1(KM, x) + x.e), 0)
        L = lambda k: max(loN(regs[k][0]), loN(regs[k][1]))
        Lc3 = max(loN(env[14][0]), loN(env[14][1]))
        d = [None] * 6
        d[0] = max(T.mag1(KM, regs[49][0]), T.mag1(KM, regs[49][1]))
        d[1] = max(T.mag1(KM, regs[50][0]), T.mag1(KM, regs[50][1]))
        ok = L(31) > 0 and L(36) > 0 and Lc3 > 0 and L(40) > 0 and L(45) > 0
        if ok:
            d[2] = -(-U(34) * 2 ** S // L(31))
            D3 = -(-U(39) * 2 ** (2 * S) // (L(36) * Lc3))
            d[3] = D3
            d[4] = -(-(D3 * U(41) + U(44) * 2 ** S) // L(40))
            d[5] = -(-(D3 * U(31) + U(48) * 2 ** S) // L(45))
        w = wide.get(cert, {})
        img = w.get('img', [0] * 6)
        tight = [int(v) for v in q['radii']['rR']]
        rec = {'cert': cert, 'ok': ok, 'flag': flag, 'bounds': d, 'tight_rR': tight, 'img': img}
        if out:
            out.write(json.dumps(rec) + '\n')
        else:
            print(cert, 'ok', ok, ' '.join('j%d %.2e (img %.2e tight %.2e)' % (j, (d[j] or 0) / Z, img[j], tight[j] / Z) for j in range(6)))


if __name__ == '__main__':
    main()
