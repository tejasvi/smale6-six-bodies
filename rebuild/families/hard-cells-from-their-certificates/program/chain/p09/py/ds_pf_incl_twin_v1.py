import gzip
import json
import sys
sys.path.insert(0, '@ROOT@/p22/mixtm/py')
sys.path.insert(0, '@ROOT@/p20/mixk/py')
sys.path.insert(0, '@ROOT@/p21/py')
import mixkins_twin_v1 as KI
import mixtm4_twin_v1 as T
import mixcore_twin_v4 as C
import mixcheckE_twin_v1 as E
import refit_fac_v2 as Q

MH = '@ROOT@/p24/lean/MixHoTM/'
PRP, OUP = Q.G.read_named(MH + 'RowsPM1.lean', 'progR', 'outR')
PRF, OUF = Q.RW['factored_mix1']
opn = lambda f: gzip.open(f, 'rt') if f.endswith('.gz') else open(f)

PROG = [('v', i) for i in range(17)] + [
    ('c', 1, 0), ('p', 2, 3), ('k', 18, 0, 1), ('s', 17, 19), ('a', 17, 19), ('m', 0, 5), ('m', 22, 20),
    ('a', 21, 23), ('a', 17, 6), ('a', 17, 7), ('m', 3, 5), ('m', 27, 25), ('m', 4, 24), ('m', 29, 26), ('m', 20, 1),
    ('i', 31), ('m', 30, 32), ('n', 33), ('r', 8), ('i', 35), ('i', 28), ('m', 36, 37), ('i', 9),
    ('m', 36, 39), ('i', 34), ('m', 40, 41), ('i', 10), ('m', 36, 43), ('m', 37, 41), ('m', 44, 45), ('s', 5, 11),
    ('s', 28, 12), ('s', 34, 13), ('s', 38, 14), ('s', 42, 15), ('s', 46, 16), ('a', 38, 14), ('a', 42, 15), ('a', 46, 16)]
assert len(PROG) == 56


def out_idx(ng, j):
    return 47 + j if j < 3 else (50 + j if ng else 47 + j)


def main():
    polef, parf, widef, cert = sys.argv[1:5]
    kmd = int(sys.argv[5]) if len(sys.argv) > 5 else 7
    rad = sys.argv[6] if len(sys.argv) > 6 else 'wide'
    pole = {}
    for f in polef.split(','):
        for ln in opn(f):
            r = json.loads(ln)
            pole[r.get('census_id') or r['id']] = r
    par = None
    for ln in opn(parf):
        r = json.loads(ln)
        if r['id'] == cert + '#F':
            par = r
    wide = None
    for ln in opn(widef):
        r = json.loads(ln)
        if r['cert'] == cert:
            wide = r
    p = pole[cert]
    Ks = [T.mk_kit(g, 64, 192) for g in range(13)]
    KR, KC, KM = Ks[12], Ks[8], Ks[kmd]
    po = p['orders']
    pcP, hP = [int(v) for v in p['box']['pc']], [int(v) for v in p['box']['h']]
    x0P = [tuple(int(v) for v in w) for w in p['seed']['x0']]
    y0P = [[tuple(int(v) for v in w) for w in q] for q in p['seed']['Y0']]
    XP, _YP = C.newton(Ks, 5, 6, po['cdeg'], po['ydeg'], pcP, hP, x0P, y0P, PRP, OUP)
    rRP, rIP = [int(v) for v in p['radii']['rR']], [int(v) for v in p['radii']['rI']]
    fo = par['orders']
    pcF, hF = [int(v) for v in par['box']['pc']], [int(v) for v in par['box']['h']]
    x0F = [tuple(int(v) for v in w) for w in par['seed']['x0']]
    y0F = [[tuple(int(v) for v in w) for w in q] for q in par['seed']['Y0']]
    XF, _YF = C.newton(Ks, 3, 6, fo['cdeg'], fo['ydeg'], pcF, hF, x0F, y0F, PRF, OUF)
    if rad == 'wide':
        rRF, rIF = wide['wide_rR'], wide['wide_rI']
    else:
        rRF, rIF = [int(v) for v in par['radii']['rR']], [int(v) for v in par['radii']['rI']]
    re13 = x0F[3][0] * x0F[1][0] - x0F[3][1] * x0F[1][1]
    ng = re13 < 0
    envP = E.envMof(KR, KM, 6, pcP, hP, rRP, rIP, E.xR(KR, KC, XP))
    xF = E.xR(KR, KC, XF)
    env = list(envP) + [T.ccast(KR, KM, xF[j]) for j in range(6)]
    regs, flag = KI.kvalues(KM, env, PROG)
    print('cert', cert, 'KM deg', kmd, 'radii', rad, 'ng', ng, 'flag', flag, 'pole orders', po, 'pole pc len', len(pcP))
    ok = flag
    for j in range(6):
        k = out_idx(ng, j)
        ct = regs[k]
        mR, mI = T.mag1(KM, ct[0]), T.mag1(KM, ct[1])
        R, I = int(rRF[j]), int(rIF[j])
        ok = ok and mR <= R and mI <= I
        print('j %d out %d  magRe %.3e radRe %.3e (x%.2f)  magIm %.3e radIm %.3e (x%.2f)' % (
            j, k, mR / 2. ** 64, R / 2. ** 64, mR / max(R, 1), mI / 2. ** 64, I / 2. ** 64, mI / max(I, 1)))
    print('VERDICT', ok)


if __name__ == '__main__':
    main()
