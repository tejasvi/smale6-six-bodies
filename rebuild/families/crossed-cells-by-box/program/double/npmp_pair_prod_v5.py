import os as os_
ROOT_ = os_.path.abspath(__file__)
for _ in range(3):
    ROOT_ = os_.path.dirname(ROOT_)
import sys
import json
import math
import time
sys.dont_write_bytecode = True
sys.setrecursionlimit(1000000)
sys.path.insert(0, ROOT_ + '/program/double')
import npmp_pair_gen_v1 as G2
from fractions import Fraction as Fr
M, C4, SC = (G2.M, G2.C4, G2.SC)

def disc_d2(D4, sigL, cT):
    hh = list(D4['h'])
    Xt = M.csubst(sigL, M.dT(cT))
    re_, _ = G2.val4(D4, ('mul', Xt, ('conj', Xt)))
    Bm = re_[0] + G2.dev(re_, hh)
    d2 = max(int(Bm * 1.25) + 16, 1)
    for _ in range(8):
        ok, _ = G2.posT4(D4, M.csubst(sigL, M.eDB(cT, d2)))
        if ok:
            return d2
        d2 = d2 * 2
    return None

def members(D4, Q, cT, rhoS, kills):
    res = {}
    for sgn, cTs in (('P', cT), ('M', ('neg', cT))):
        Dm = G2.member_tube(D4, rhoS)
        Qm = Q + [cTs]
        sig = G2.sh4(13, Qm)
        kc, kmg = (None, None)
        for kid in G2.KORDER:
            ci = G2.MENU8.index(kid)
            ok, mg = G2.posT4(Dm, M.csubst(sig, M.csubst(M.sigM, kills[ci])))
            if ok:
                kc, kmg = (ci, mg)
                break
        if kc is None:
            res[sgn] = {'kc': None}
            return (res, False)
        nzx = G2.nzT4(Dm, M.csubst(sig, M.csubst(M.sigM, ('var', 5))))
        nzy = G2.nzT4(Dm, M.csubst(sig, M.csubst(M.sigM, ('var', 6))))
        rr, rok = G2.rect_member(Dm, Qm)
        res[sgn] = {'kc': kc, 'kill_margin': kmg, 'nzx': nzx, 'nzy': nzy, 'rect': rr, 'rect_ok': rok}
    good = all((res[s]['kc'] is not None and res[s]['nzx'] and res[s]['nzy'] and res[s]['rect_ok'] for s in 'PM'))
    good = bool(good and G2.self_sep(res['P']['rect'], res['M']['rect']))
    return (res, good)

def eta_taylor_k(rows13, v_c, sgn, pcF, order):
    import cmath
    Kd = G2.G.Kind({'rows': [G2.to_list(r) for r in rows13], 'kills': {}, 'ex': ['var', 3], 'ey': ['var', 4]}, 3, 13, {})
    pc = G2.np_array(pcF)
    Dc = v_c[11] ** 2 / 4 - v_c[6]
    z_init = list(v_c) + [sgn * cmath.sqrt(Dc)]
    z0, conv = Kd.newton(pc, G2.np_carray(z_init), 40)
    _, Jz0, _ = Kd.jac(pc, z0)
    zt, monos, tres = G2.TT.taylor([G2.to_tuple(r) for r in rows13], 3, 13, pc, z0, order, Jz0)
    pcI3 = [int(round(float(x) * SC)) for x in pcF]
    terms = []
    for ix, mono in enumerate(monos):
        w = complex(zt[12][ix])
        wr, wi = (int(round(w.real * SC)), int(round(w.imag * SC)))
        if wr == 0 and wi == 0:
            continue
        t = ('cst', wr, wi)
        for s, e in enumerate(mono):
            for _ in range(e):
                t = ('mul', t, ('sub', ('var', s), ('cst', pcI3[s], 0)))
        terms.append(t)
    cT = M.Z0
    if terms:
        cT = terms[0]
        for x in terms[1:]:
            cT = ('add', cT, x)
    return (cT, {'eta0': [complex(z0[12]).real, complex(z0[12]).imag], 'newton13': bool(conv), 'order': order, 'tres': tres})

def root4(d):
    X, r = (d * SC ** 3, int(round((d * float(SC) ** 3) ** 0.25)) + 2)
    if X <= r ** 4:
        return r
    r = math.isqrt(math.isqrt(X))
    while r ** 4 < X:
        r += 1
    return r
