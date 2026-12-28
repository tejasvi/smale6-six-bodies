"""The same certificates, searched in float arithmetic first; every one is replayed exactly."""
import os
import sys
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import mode4_v1 as MD          # noqa: E402
import modkill3_v1 as K3       # noqa: E402
import modkill2_v1 as K2       # noqa: E402
import leafkit_float_v1 as FL  # noqa: E402
import leafkit_mirror_v2 as M2  # noqa: E402
import leafkit_mirror_v3 as M3  # noqa: E402

U32 = 2 ** 32


def bounds_float(box_int, tc):
    iv = [((C - H) / U32, (C + H) / U32) for (C, H) in box_int]
    X2 = iv[0]
    U2, V2, U3, V3 = iv[2], iv[3], iv[4], iv[5]
    if tc:
        T = iv[1]
        Bf, mf = M3.b3_of_T(X2, T, U2, V2, U3, V3, exact=False)
    else:
        X3 = iv[1]
        Bf = M2.FLT.b3_of((X2, X3, U2, V2, U3, V3), 'S')
        mf = M2.FLT.mbox(Bf)
    Ef = K2.mkExt(FL, 1.0, U2, V2, U3, V3)
    return Bf, Ef, mf


def try_cell_f(Bf, Ef, mf):
    for tg in K3.TAGS4:
        if K3.killTag4(False, Bf, Ef, mf, tg):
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
        y0 = float(K2.dyq(y0c)); u1 = float(K2.sdyq(u1c)); u2 = float(K2.sdyq(u2c))
        if not K2.yF(Bf, Ef, mf, k, y0, u1, u2):
            continue
        if K3.capCell(K3.CMF, Bf, Ef, mf, (True, y0 * y0)):
            return ('C', 3, k, y0c, u1c, u2c, 0)
        rhof = (64.0 / max(y0 ** 2, 1e-300)) ** (1.0 / 3.0) * (1 - 1e-9)
        rhoc = K2.enc_dy(rhof, False)
        if K2.sandC(Bf, mf, y0, float(K2.dyq(rhoc))):
            return ('C', 0, k, y0c, u1c, u2c, rhoc)
        if M3.FLT3['kPoleY'](Bf, y0):
            return ('C', 1, k, y0c, u1c, u2c, 0)
        if M3.FLT3['kCollY'](Bf, y0):
            return ('C', 2, k, y0c, u1c, u2c, 0)
    return None


def search_f(Bf, Ef, mf, depth, st):
    st['cells'] += 1
    if st['cells'] > st['cap']:
        return None
    r = try_cell_f(Bf, Ef, mf)
    if r is not None:
        return r
    if depth >= K3.MAXD:
        return None
    d, mant, ex = K2._choose(mf)
    q = mant * 2.0 ** ex / 2.0 ** 64
    l = search_f(Bf, Ef, K2.mL(mf, d, q), depth + 1, st)
    if l is None:
        return None
    rr = search_f(Bf, Ef, K2.mR(mf, d, q), depth + 1, st)
    if rr is None:
        return None
    return ('N', d, mant, ex, l, rr)


STATS = {'calls': 0, 'float_none': 0, 'replay_ok': 0, 'fallback': 0, 'fallback_ok': 0}


def payload_mod_fast(box_int, tc, cap=4000):
    STATS['calls'] += 1
    Bf, Ef, mf = bounds_float(box_int, tc)
    st = {'cells': 0, 'cap': cap}
    t = search_f(Bf, Ef, mf, 0, st)
    if t is None:
        STATS['float_none'] += 1
        return None
    v, n = K2.encode(t)
    ok, _ = MD.modS_exact(box_int, tc, v)
    if ok:
        STATS['replay_ok'] += 1
        return v, n
    STATS['fallback'] += 1
    r = MD.payload_mod(box_int, tc, cap)
    if r is not None:
        STATS['fallback_ok'] += 1
    return r
