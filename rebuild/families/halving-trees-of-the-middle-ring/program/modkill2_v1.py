"""Exact twin of HE1H1.ModKillV2 with the search of its certificates."""
import math
import os
import sys
from fractions import Fraction as F

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'he1'))
import leafkit_mirror_v1 as M  # noqa: E402
import leafkit_float_v1 as FL  # noqa: E402
import leafkit_mirror_v2 as M2  # noqa: E402
import leafkit_mirror_v3 as M3  # noqa: E402

MAXD = int(os.environ.get('MK2_MAXD', '12'))
FORMS = (3, 1, 5, 7, 8, 11, 12)
TAGS = M3.TAG_ORDER3


# ---------------- exact / float primitives (generic over the number type) ----------------
def mkExt(K, one, U2, V2, U3, V3):
    c1 = (one, one)
    return dict(u2=U2, v2=V2, u3=U3, v3=V3,
                p2h=K.modI(K.addI(K.sqI(U2), K.sqI(K.subI(V2, c1))))[1],
                q2h=K.modI(K.addI(K.sqI(U2), K.sqI(K.addI(V2, c1))))[1],
                p3h=K.modI(K.addI(K.sqI(U3), K.sqI(K.subI(V3, c1))))[1],
                q3h=K.modI(K.addI(K.sqI(U3), K.sqI(K.addI(V3, c1))))[1],
                gh=K.modI(K.addI(K.sqI(K.subI(U3, U2)), K.sqI(K.subI(V3, V2))))[1])


def dlo(u1, u2, X, Y):
    return (u1 * X[0] if 0 <= u1 else u1 * X[1]) + (u2 * Y[0] if 0 <= u2 else u2 * Y[1])


def mlo(c, X):
    return c * X[0] if 0 <= c else c * X[1]


def aff1(p, q, lo, hi):
    if not (0 <= p + q * lo):
        return False
    return (0 <= p + q * hi[1]) if hi[0] else (0 <= q)


def bil(A, B, C, D, m):
    if not m['m3hi'][0]:
        return False
    return (aff1(A + C * m['m3lo'], B + D * m['m3lo'], m['m2lo'], m['m2hi'])
            and aff1(A + C * m['m3hi'][1], B + D * m['m3hi'][1], m['m2lo'], m['m2hi']))


def subI(I, J):
    return (I[0] - J[1], I[1] - J[0])


def yF(B, E, m, k, y0, u1, u2):
    if not (0 <= y0):
        return False
    a, b, c, d, e = B['a'][1], B['b'][1], B['c'][1], B['d'][1], B['e'][1]
    if k == 1:
        return bool(B['cf'] and B['df'] and B['ef'] and 0 < B['x3l'] and 0 <= B['tl'] and
                    aff1(2 * y0 * B['x3l'] - B['k3h'] * (c + d), y0 * B['tl'] - B['th'] * e, m['m2lo'], m['m2hi']))
    if k == 3:
        N0 = E['p3h'] * c + E['q3h'] * d
        return bool(B['cf'] and B['df'] and B['ef'] and u1 * u1 + u2 * u2 <= 1 and 0 < N0 and
                    aff1(2 * y0 * dlo(u1, u2, E['u3'], E['v3']) - N0,
                         y0 * dlo(u1, u2, subI(E['u3'], E['u2']), subI(E['v3'], E['v2'])) - E['gh'] * e, m['m2lo'], m['m2hi']))
    if k == 5:
        if not (B['af'] and B['bf'] and B['ef'] and m['m3hi'][0]):
            return False
        h3 = m['m3hi'][1]; l3 = m['m3lo']
        if not (0 < 2 * B['x2l'] - h3 * B['th']):
            return False
        P = B['k2h'] * (a + b)
        return bool(P + l3 * (B['th'] * e) <= y0 * (2 * B['x2l'] - l3 * B['th']) and
                    P + h3 * (B['th'] * e) <= y0 * (2 * B['x2l'] - h3 * B['th']))
    X2 = (B['x2l'], B['x2h']); X3 = (B['x3l'], B['x3h'])
    if k == 7:
        return bool(B['af'] and B['cf'] and u1 * u1 + u2 * u2 <= 1 and
                    bil(2 * y0 * u2 - 2, y0 * (u2 + mlo(-u1, X2)) - B['k2h'] * a, y0 * (u2 + mlo(-u1, X3)) - B['k3h'] * c, 0 * y0, m))
    if k == 8:
        return bool(B['bf'] and B['df'] and u1 * u1 + u2 * u2 <= 1 and
                    bil(-(2 * y0 * u2) - 2, y0 * (-u2 + mlo(-u1, X2)) - B['k2h'] * b, y0 * (-u2 + mlo(-u1, X3)) - B['k3h'] * d, 0 * y0, m))
    if k == 11:
        return bool(B['af'] and B['bf'] and 0 < B['BS'][0] and b * B['d0S'][1] + a * B['d1S'][1] <= y0 * B['BS'][0])
    if k == 12:
        return bool(B['cf'] and B['df'] and 0 < B['BS'][0] and d * B['d0S'][1] + c * B['d1S'][1] <= y0 * B['BS'][0])
    return False


def sandC(B, m, y0, rho):
    if not (0 <= rho and y0 * y0 * (rho * rho * rho) <= 64):
        return False
    return bil(rho - 4, 2 * rho - 2 - 2 * B['x2h'] * B['r2h'], 2 * rho - 2 - 2 * B['x3h'] * B['r3h'],
               rho + B['tl'] * B['r2h'] - B['th'] * B['r3h'], m)


def cellKill(NS3, B, E, m, k, kind, y0, u1, u2, rho):
    if not yF(B, E, m, k, y0, u1, u2):
        return False
    if kind == 0:
        return sandC(B, m, y0, rho)
    if kind == 1:
        return bool(NS3['kPoleY'](B, y0))
    if kind == 2:
        return bool(NS3['kCollY'](B, y0))
    return False


# ---------------- dyadics ----------------
def dyq(x):
    return F((x & 16777215) * 2 ** ((x >> 24) & 127), 2 ** 64)


def sdyq(x):
    return -dyq(x >> 1) if x & 1 else dyq(x >> 1)


def enc_dy(q, up):
    """31-bit dyadic code with value >= q (up) or <= q (down), q >= 0 (float or Fraction)."""
    qf = float(q)
    if qf <= 0:
        return 0
    e = math.floor(math.log2(qf)) + 64 - 23
    e = min(max(e, 0), 127)
    t = qf * 2.0 ** (64 - e)
    mant = math.ceil(t * (1 + 1e-12)) if up else math.floor(t * (1 - 1e-12))
    while mant >= (1 << 24):
        mant = (mant + 1) // 2 if up else mant // 2
        e += 1
    mant = max(mant, 0)
    if e > 127:
        return (16777215) | (127 << 24) if up else 0
    return mant | (e << 24)


def enc_sdy(q):
    """32-bit signed dyadic code of q rounded toward zero (magnitude down)."""
    qf = float(q)
    if qf < 0:
        return 1 | (enc_dy(-qf, False) << 1)
    return enc_dy(qf, False) << 1


# ---------------- stream checker (mirror of mchk2) ----------------
def mL(m, d, q):
    r = dict(m)
    if d == 0:
        r['m2hi'] = (True, q)
    else:
        r['m3hi'] = (True, q)
    return r


def mR(m, d, q):
    r = dict(m)
    if d == 0:
        r['m2lo'] = q
    else:
        r['m3lo'] = q
    return r


def mchk2(fuel, B, E, m, s):
    if fuel == 0:
        return False, s
    if s & 1:
        if not (s >> 1) & 1:
            return bool(M3.EX3['killTag3'](B, m, (s >> 2) & 31)), s >> 7
        kind = (s >> 2) & 3; form = (s >> 4) & 15
        y0 = dyq((s >> 8) & 2147483647); u1 = sdyq((s >> 39) & 4294967295); u2 = sdyq((s >> 71) & 4294967295)
        rho = dyq((s >> 103) & 2147483647)
        return cellKill(M3.EX3, B, E, m, form, kind, y0, u1, u2, rho), s >> 134
    d = (s >> 1) & 1
    q = F(((s >> 2) & 16777215) * 2 ** ((s >> 26) & 127), 2 ** 64)
    ok1, r1 = mchk2(fuel - 1, B, E, mL(m, d, q), s >> 33)
    ok2, r2 = mchk2(fuel - 1, B, E, mR(m, d, q), r1)
    return ok1 and ok2, r2


def leafMT2_exact(bx, s):
    """the Lean decision leafMT2 bx s (bx = six (lo, hi) Fraction pairs, standard chart)."""
    B = M2.EX.b3_of(bx, 'S')
    E = mkExt(M, F(1), bx[2], bx[3], bx[4], bx[5])
    return mchk2(48, B, E, M2.EX.mbox(B), s)[0]


# ---------------- certificate search (float), exact replay ----------------
def _best_y0_form(B, E, m, k):
    """float: minimal y0 (and direction) for which form k passes on the cell; None if impossible."""
    a, b, c, d, e = B['a'][1], B['b'][1], B['c'][1], B['d'][1], B['e'][1]
    lo2, (f2, h2), lo3, (f3, h3) = m['m2lo'], m['m2hi'], m['m3lo'], m['m3hi']
    INF = float('inf')

    def aff_y0(n0, n1, l0, l1):
        """min y0 with n0 + n1 M <= y0 (l0 + l1 M) on the M2 cell (needs lb > 0)."""
        pts = [lo2] + ([h2] if f2 else [])
        best = 0.0
        for M_ in pts:
            lb = l0 + l1 * M_
            if lb <= 0:
                return None
            best = max(best, (n0 + n1 * M_) / lb)
        if not f2:
            if l1 < 0 or (l1 == 0 and n1 > 0):
                return None
            if l1 > 0:
                best = max(best, n1 / l1)
        return best

    if k == 1:
        if not (B['cf'] and B['df'] and B['ef'] and B['x3l'] > 0 and B['tl'] >= 0):
            return None
        y = aff_y0(B['k3h'] * (c + d), B['th'] * e, 2 * B['x3l'], B['tl'])
        return None if y is None else (y, 0.0, 0.0)
    if k == 3:
        if not (B['cf'] and B['df'] and B['ef']):
            return None
        # direction: unit vector of 2 W3 + M2 (W3 - W2) at the cell's representative M2
        w2 = complex((E['u2'][0] + E['u2'][1]) / 2, (E['v2'][0] + E['v2'][1]) / 2)
        w3 = complex((E['u3'][0] + E['u3'][1]) / 2, (E['v3'][0] + E['v3'][1]) / 2)
        Mr = math.sqrt(max(lo2, 1e-9) * (h2 if f2 else max(8 * lo2, 1.0)))
        z = 2 * w3 + Mr * (w3 - w2)
        if abs(z) == 0:
            return None
        u1, u2 = z.real / abs(z) * (1 - 1e-9), z.imag / abs(z) * (1 - 1e-9)
        N0 = E['p3h'] * c + E['q3h'] * d
        y = aff_y0(N0, E['gh'] * e, 2 * dlo(u1, u2, E['u3'], E['v3']), dlo(u1, u2, subI(E['u3'], E['u2']), subI(E['v3'], E['v2'])))
        return None if y is None else (y, u1, u2)
    if k == 5:
        if not (B['af'] and B['bf'] and B['ef'] and f3):
            return None
        best = 0.0
        for M_ in (lo3, h3):
            den = 2 * B['x2l'] - M_ * B['th']
            if den <= 0:
                return None
            best = max(best, (B['k2h'] * (a + b) + M_ * B['th'] * e) / den)
        return (best, 0.0, 0.0)
    if k in (7, 8):
        if k == 7 and not (B['af'] and B['cf']):
            return None
        if k == 8 and not (B['bf'] and B['df']):
            return None
        if not f3:
            return None
        sg = 1.0 if k == 7 else -1.0
        aa = a if k == 7 else b; cc = c if k == 7 else d
        best = None
        for th_ in (0.0, 0.3, 0.6, 0.9, 1.2, 1.5):  # direction (u1, u2) = (-sin, sg cos)
            u1, u2 = -math.sin(th_) * (1 - 1e-9), sg * math.cos(th_) * (1 - 1e-9)
            X2 = (B['x2l'], B['x2h']); X3 = (B['x3l'], B['x3h'])
            l0 = 2 * u2 * sg; l2 = sg * u2 + mlo(-u1, X2); l3 = sg * u2 + mlo(-u1, X3)
            # need 2 + M2 k2h aa + M3 k3h cc <= y0 (l0 + l2 M2 + l3 M3) at the corners (and slopes if M2 unbounded)
            pts2 = [lo2] + ([h2] if f2 else [])
            yy = 0.0; ok = True
            for M2_ in pts2:
                for M3_ in (lo3, h3):
                    lb = l0 + l2 * M2_ + l3 * M3_
                    if lb <= 0:
                        ok = False; break
                    yy = max(yy, (2 + M2_ * B['k2h'] * aa + M3_ * B['k3h'] * cc) / lb)
                if not ok:
                    break
            if ok and not f2:
                if l2 <= 0:
                    ok = False
                else:
                    yy = max(yy, B['k2h'] * aa / l2)
            if ok and (best is None or yy < best[0]):
                best = (yy, u1, u2)
        return best
    if k in (11, 12):
        if k == 11 and not (B['af'] and B['bf'] and B['BS'][0] > 0):
            return None
        if k == 12 and not (B['cf'] and B['df'] and B['BS'][0] > 0):
            return None
        num = (b * B['d0S'][1] + a * B['d1S'][1]) if k == 11 else (d * B['d0S'][1] + c * B['d1S'][1])
        return (num / B['BS'][0], 0.0, 0.0)
    return None


def _try_cell(Bf, Ef, mf, Be, Ee, me):
    """returns a leaf tuple ('C', kind, form, y0c, u1c, u2c, rhoc) passing EXACTLY, or ('T', tag), or None."""
    for tg in TAGS:
        if M3.FLT3['killTag3'](Bf, mf, tg) and M3.EX3['killTag3'](Be, me, tg):
            return ('T', tg)
    cands = []
    for k in FORMS:
        r = _best_y0_form(Bf, Ef, mf, k)
        if r is not None:
            cands.append((r[0], k, r[1], r[2]))
    cands.sort()
    for y0f, k, u1f, u2f in cands[:4]:
        y0c = enc_dy(y0f * (1 + 1e-7) + 1e-30, True)
        u1c = enc_sdy(u1f); u2c = enc_sdy(u2f)
        y0 = dyq(y0c); u1 = sdyq(u1c); u2 = sdyq(u2c)
        if not yF(Be, Ee, me, k, y0, u1, u2):
            continue
        rhof = (64.0 / max(float(y0) ** 2, 1e-300)) ** (1.0 / 3.0) * (1 - 1e-9)
        rhoc = enc_dy(rhof, False)
        if sandC(Be, me, y0, dyq(rhoc)):
            return ('C', 0, k, y0c, u1c, u2c, rhoc)
        if M3.EX3['kPoleY'](Be, y0):
            return ('C', 1, k, y0c, u1c, u2c, 0)
        if M3.EX3['kCollY'](Be, y0):
            return ('C', 2, k, y0c, u1c, u2c, 0)
    return None


def _choose(m):
    lo2, (f2, h2), lo3, (f3, h3) = float(m['m2lo']), m['m2hi'], float(m['m3lo']), m['m3hi']
    h2 = float(h2); h3 = float(h3)
    w2 = 1e9 if not f2 else (math.log(max(h2, 1e-300) / lo2) if lo2 > 0 else 8.0)
    w3 = 1e9 if not f3 else (math.log(max(h3, 1e-300) / lo3) if lo3 > 0 else 8.0)
    if w2 >= w3:
        d, lo, f, h = 0, lo2, f2, h2
    else:
        d, lo, f, h = 1, lo3, f3, h3
    if not f:
        qt = max(8 * lo, 1.0)
    elif lo <= 0:
        qt = h / 64
    else:
        qt = math.sqrt(lo * h)
    e = math.floor(math.log2(qt)) + 64 - 23 if qt > 0 else 0
    e = min(max(e, 0), 127)
    mant = min(max(int(round(qt * 2.0 ** (64 - e))), 0), (1 << 24) - 1)
    return d, mant, e


def _fl(m):
    return dict(m2lo=float(m['m2lo']), m3lo=float(m['m3lo']), m2hi=(m['m2hi'][0], float(m['m2hi'][1])),
                m3hi=(m['m3hi'][0], float(m['m3hi'][1])))


def _search(Bf, Ef, Be, Ee, me, depth, st):
    st['cells'] = st.get('cells', 0) + 1
    if st['cells'] > st.get('cap', 4000):
        return None
    r = _try_cell(Bf, Ef, _fl(me), Be, Ee, me)
    if r is not None:
        return r
    if depth >= MAXD:
        return None
    d, mant, ex = _choose(me)
    q = F(mant * 2 ** ex, 2 ** 64)
    l = _search(Bf, Ef, Be, Ee, mL(me, d, q), depth + 1, st)
    if l is None:
        return None
    rr = _search(Bf, Ef, Be, Ee, mR(me, d, q), depth + 1, st)
    if rr is None:
        return None
    return ('N', d, mant, ex, l, rr)


def encode(t):
    if t[0] == 'T':
        return 1 | (0 << 1) | (t[1] << 2), 7
    if t[0] == 'C':
        _, kind, form, y0c, u1c, u2c, rhoc = t
        v = 1 | (1 << 1) | (kind << 2) | (form << 4) | (y0c << 8) | (u1c << 39) | (u2c << 71) | (rhoc << 103)
        return v, 134
    _, d, mant, ex, l, r = t
    v = (d << 1) | (mant << 2) | (ex << 26)
    lv, ln = encode(l)
    rv, rn = encode(r)
    return v | (lv << 33) | (rv << (33 + ln)), 33 + ln + rn


def ncells(t):
    return 1 if t[0] in ('T', 'C') else ncells(t[4]) + ncells(t[5])


def cert_mod2(bx, cap=4000):
    """bx: six (lo, hi) Fraction pairs (standard chart).  Returns (stream, ncells, nbits) or None."""
    fb = tuple((float(lo), float(hi)) for lo, hi in bx)
    Bf = M2.FLT.b3_of(fb, 'S')
    Ef = mkExt(FL, 1.0, fb[2], fb[3], fb[4], fb[5])
    Be = M2.EX.b3_of(bx, 'S')
    Ee = mkExt(M, F(1), bx[2], bx[3], bx[4], bx[5])
    me = M2.EX.mbox(Be)
    st = {'cap': cap}
    t = _search(Bf, Ef, Be, Ee, me, 0, st)
    if t is None:
        return None
    v, n = encode(t)
    return v, ncells(t), n
