""
import cmath
import json
import math
import os
import sys
from fractions import Fraction as Fr

sys.path.insert(0, '@KIT@/kb/src/s29/py')
import ea1_twin_v1 as E1  # noqa: E402
import ean_twin_v1 as EN  # noqa: E402

_LAW = '@KIT@/kb/src/s07/py'
if not os.path.exists(_LAW + '/law_twin_v1.py'):   # box: my copy
    _LAW = '@KIT@/kb/src/s29/ext/law_py'
sys.path.insert(0, _LAW)
import law_twin_v1 as LW  # noqa: E402

EA = E1.EA
_ST = {}


def eanm_steps(sgn):
    if sgn not in _ST:
        PH = E1.ph()
        G = PH.G
        _ST[sgn] = EN.ean_steps(sgn) + [G.ce(476, ['mul', G.V(0), G.V(3)])]
    return _ST[sgn]


def sqrt_lo(x, bits=30):
    """largest dyadic d = n / 2^bits with d >= 0 and d^2 <= x (0 if x <= 0)"""
    if x <= 0:
        return Fr(0)
    n = math.isqrt(int(x * 4 ** bits))
    d = Fr(n, 2 ** bits)
    while d * d > x:
        d -= Fr(1, 2 ** bits)
    return max(d, Fr(0))


def sqrt_hi(x, bits=30):
    """smallest dyadic d = n / 2^bits with d >= 0 and d^2 >= x"""
    if x <= 0:
        return Fr(0)
    n = math.isqrt(int(x * 4 ** bits)) + 1
    d = Fr(n, 2 ** bits)
    while (d - Fr(1, 2 ** bits)) >= 0 and (d - Fr(1, 2 ** bits)) ** 2 >= x:
        d -= Fr(1, 2 ** bits)
    return d


def s_ok(b, sl, sh):
    """= P2HB.EAMN.sOK"""
    return 0 <= sl and sl * sl + 1 <= b[0] and b[1] <= sh * sh + 1 and 0 <= sh


def ryof(rX, sl, sh):
    """= P2HB.EAMN.rYOf"""
    u = LW.uMix1(sl, sh)
    return (u[0] - 1 - rX[1], u[1] - 1 - rX[0], u[2] - rX[3], u[3] - rX[2])


def mask_n(rX, sl, sh):
    """= P2HB.EAMN.maskN (all classes < 48; the loop skips c < 16)"""
    return LW.classMask(LW.lawLbl(rX, ryof(rX, sl, sh), LW.uMix1(sl, sh), sl, sh), 48)


def try_eanM(KM, O, env, path, sgn, info, want_text=True):
    PH = E1.ph()
    G = PH.G
    KW, OW = PH.wide_kit()
    envw = PH.env_wide(KM, KW, env)
    R = G.run9(KW, OW, envw, eanm_steps(sgn))
    if R is None:
        info['why'] = 'flag'
        return None
    gr, regof, regs = R
    S = KW.S
    exl = gr['exlist']
    base = [25, 91, 142, 250, 251, 476]
    hds = {k: G.hd_of(KW, OW, regs, regof, k) for k in base}
    cb = {k: E1.row_cb(S, exl[k] if k < len(exl) else 0, hds[k]) for k in base}
    if not (EA.lB(cb[25]) > 0 and EA.lB(cb[91]) > 0):
        info['why'] = 'n5 or mDB rows hold 0'
        return None
    sl, sh = sqrt_lo(cb[142][0] - 1), sqrt_hi(cb[142][1] - 1)
    if not s_ok(cb[142], sl, sh):
        info['why'] = 's bounds'
        return None
    m = mask_n(tuple(Fr(x) for x in cb[476]), sl, sh)
    cls_ = [c for c in m if c >= 16]
    info['mask'] = cls_
    zc = []
    for t in (1, -1):
        X = EN.cb_add(cb[250], EN.cb_t(16 if t == 1 else 32, EA.cmul(EN.HCB, cb[251])))
        xc = complex(float((X[0] + X[1]) / 2), float((X[2] + X[3]) / 2))
        r = cmath.sqrt(xc)
        if r.real < 0:
            r = -r
        zc.append((EN.dyad(r.real), EN.dyad(r.imag)))
    wsl = sorted({304 + 24 * (c % 8) + i for c in cls_ for i in range(4)})
    for k in wsl:
        hds[k] = G.hd_of(KW, OW, regs, regof, k)
        cb[k] = E1.row_cb(S, exl[k] if k < len(exl) else 0, hds[k])
    eas, bad = {}, []
    for c in cls_:
        j = c % 8
        cr, ci = zc[0 if c // 16 == 1 else 1]
        X = EN.cb_add(cb[250], EN.cb_t(c, EA.cmul(EN.HCB, cb[251])))
        if not cr > 0:
            bad.append((c, 'centre'))
            continue
        Z = EN.z_cb(cr, ci, X)
        Pp = EN.cb_add(cb[304 + 24 * j], EN.cb_t(c, EA.cmul(EN.HCB, cb[305 + 24 * j])))
        Qq = EN.cb_add(cb[306 + 24 * j], EN.cb_t(c, EA.cmul(EN.HCB, cb[307 + 24 * j])))
        W = EN.cb_add(EN.cb_s(c, EA.cmul(Z, Pp)), E1.cb_neg(Qq))
        A3 = EN.cb_s(c, EA.cmul(Z, X))
        if not EA.lB(W) > 0:
            bad.append((c, 'W holds 0'))
            continue
        bs = [W, EA.CB0, EA.CB0, A3, cb[142]]
        res = EA.search_ea(bs)
        if res is None:
            bad.append((c, 'no cover'))
            continue
        eas[c] = res
    info['pass'] = len(cls_) - len(bad)
    info['bad'] = bad
    if bad:
        info['why'] = 'classes open %d' % len(bad)
        return None
    if not want_text:
        return 'ok'
    slots = base + wsl
    rows = ', '.join(G.hull([regof[k]] + list(hds[k])) for k in slots)
    zctxt = ', '.join('(%s, %s)' % (E1.q(a), E1.q(b)) for a, b in zc)
    top = max(cls_) if cls_ else 15
    eatxt = ', '.join(('(%s, [%s])' % (E1.q(eas[c][0]), ', '.join(E1.q(w) for w in eas[c][1]))) if c in eas else '(0, [])'
                      for c in range(16, top + 1))
    return '.eanm { base := { path := %s, exL := %s, shs := %s, rows := [%s], zc := [%s], ea := [%s] }, sl := %s, sh := %s }' % (
        G.lpath(path), G.ilist(gr['exlist']), json.dumps(gr['shs']), rows, zctxt, eatxt, E1.q(sl), E1.q(sh))
