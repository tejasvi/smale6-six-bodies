"""Exact twin of HE1H1.ModKillV3 with the search of its certificates."""
import math
import os
import sys
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'he1'))
import modkill2_v1 as K2   # noqa: E402
import capm_mirror_v1 as CM  # noqa: E402
import leafkit_mirror_v1 as M  # noqa: E402
import leafkit_float_v1 as FL  # noqa: E402
import leafkit_mirror_v2 as M2  # noqa: E402
import leafkit_mirror_v3 as M3  # noqa: E402

CMX = CM.make_capm(M, F(0), F(1))
CMF = CM.make_capm(FL, 0.0, 1.0)
MAXD = int(os.environ.get('MK3_MAXD', '12'))


def capCell(CMK, B, E, m, yq):
    X2 = (B['x2l'], B['x2h']); X3 = (B['x3l'], B['x3h']); T = (B['tl'], B['th'])
    return bool(CMK['near'](yq, m, X2, X3, T, E['u2'], E['v2'], E['u3'], E['v3'], K2.subI(E['u3'], E['u2']),
                            K2.subI(E['v3'], E['v2']))[0])


def killTag4(exact, B, E, m, tag):
    NS3 = M3.EX3 if exact else M3.FLT3
    if tag == 14:
        yb = NS3['ybest'](B, m)
        return capCell(CMX if exact else CMF, B, E, m, (yb[0], yb[1]))
    return bool(NS3['killTag3'](B, m, tag))


def cellKill3(exact, B, E, m, k, kind, y0, u1, u2, rho):
    if kind == 3:
        return K2.yF(B, E, m, k, y0, u1, u2) and capCell(CMX if exact else CMF, B, E, m, (True, y0 * y0))
    return K2.cellKill(M3.EX3 if exact else M3.FLT3, B, E, m, k, kind, y0, u1, u2, rho)


def mchk3(fuel, B, E, m, s):
    if fuel == 0:
        return False, s
    if s & 1:
        if not (s >> 1) & 1:
            return killTag4(True, B, E, m, (s >> 2) & 31), s >> 7
        kind = (s >> 2) & 3; form = (s >> 4) & 15
        y0 = K2.dyq((s >> 8) & 2147483647); u1 = K2.sdyq((s >> 39) & 4294967295); u2 = K2.sdyq((s >> 71) & 4294967295)
        rho = K2.dyq((s >> 103) & 2147483647)
        return cellKill3(True, B, E, m, form, kind, y0, u1, u2, rho), s >> 134
    d = (s >> 1) & 1
    q = F(((s >> 2) & 16777215) * 2 ** ((s >> 26) & 127), 2 ** 64)
    ok1, r1 = mchk3(fuel - 1, B, E, K2.mL(m, d, q), s >> 33)
    ok2, r2 = mchk3(fuel - 1, B, E, K2.mR(m, d, q), r1)
    return ok1 and ok2, r2


def leafMT3_exact(bx, s):
    B = M2.EX.b3_of(bx, 'S')
    E = K2.mkExt(M, F(1), bx[2], bx[3], bx[4], bx[5])
    return mchk3(48, B, E, M2.EX.mbox(B), s)[0]


TAGS4 = (14,) + tuple(M3.TAG_ORDER3)


def _try_cell(Bf, Ef, mf, Be, Ee, me):
    for tg in TAGS4:
        if killTag4(False, Bf, Ef, mf, tg) and killTag4(True, Be, Ee, me, tg):
            return ('T', tg)
    cands = []
    for k in K2.FORMS:
        r = K2._best_y0_form(Bf, Ef, mf, k)
        if r is not None:
            cands.append((r[0], k, r[1], r[2]))
    cands.sort()
    for y0f, k, u1f, u2f in cands[:4]:
        y0c = K2.enc_dy(y0f * (1 + 1e-7) + 1e-30, True)
        u1c = K2.enc_sdy(u1f); u2c = K2.enc_sdy(u2f)
        y0 = K2.dyq(y0c); u1 = K2.sdyq(u1c); u2 = K2.sdyq(u2c)
        if not K2.yF(Be, Ee, me, k, y0, u1, u2):
            continue
        if capCell(CMX, Be, Ee, me, (True, y0 * y0)):
            return ('C', 3, k, y0c, u1c, u2c, 0)
        rhof = (64.0 / max(float(y0) ** 2, 1e-300)) ** (1.0 / 3.0) * (1 - 1e-9)
        rhoc = K2.enc_dy(rhof, False)
        if K2.sandC(Be, me, y0, K2.dyq(rhoc)):
            return ('C', 0, k, y0c, u1c, u2c, rhoc)
        if M3.EX3['kPoleY'](Be, y0):
            return ('C', 1, k, y0c, u1c, u2c, 0)
        if M3.EX3['kCollY'](Be, y0):
            return ('C', 2, k, y0c, u1c, u2c, 0)
    return None


def _search(Bf, Ef, Be, Ee, me, depth, st):
    st['cells'] = st.get('cells', 0) + 1
    if st['cells'] > st.get('cap', 4000):
        return None
    r = _try_cell(Bf, Ef, K2._fl(me), Be, Ee, me)
    if r is not None:
        return r
    if depth >= MAXD:
        return None
    d, mant, ex = K2._choose(me)
    q = F(mant * 2 ** ex, 2 ** 64)
    l = _search(Bf, Ef, Be, Ee, K2.mL(me, d, q), depth + 1, st)
    if l is None:
        return None
    rr = _search(Bf, Ef, Be, Ee, K2.mR(me, d, q), depth + 1, st)
    if rr is None:
        return None
    return ('N', d, mant, ex, l, rr)


def cert_mod3(bx, cap=4000):
    fb = tuple((float(lo), float(hi)) for lo, hi in bx)
    Bf = M2.FLT.b3_of(fb, 'S')
    Ef = K2.mkExt(FL, 1.0, fb[2], fb[3], fb[4], fb[5])
    Be = M2.EX.b3_of(bx, 'S')
    Ee = K2.mkExt(M, F(1), bx[2], bx[3], bx[4], bx[5])
    me = M2.EX.mbox(Be)
    st = {'cap': cap}
    t = _search(Bf, Ef, Be, Ee, me, 0, st)
    if t is None:
        return None
    v, n = K2.encode(t)
    return v, K2.ncells(t), n
