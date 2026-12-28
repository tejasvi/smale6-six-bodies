#!/usr/bin/env python3
"""ln_ptm_v2.py:

Library + CLI.  usage: ln_ptm_v1.py DATA.json [CLASS,..|all] [D]
  Reads one data file and, per listed class, builds
    U tube  kind U  (m = 2: U2, V3): rows  Q' = Fn U2^2 + 2 m2^2 Tm Tp U2 + m2 G Tp^2 + e^3 U2^2 (m2 Tm U2 + G Tp)^2
                                          B' = m3 Tp V3 + Tp + U2 (tau3 (m2 + i m3) - (1 - i) Pv)
            (B' = 0 gives eqA: A' = G Tp + m2 Tm U2 + m3 Tp U3 = G B' with U3 = i U2 + G V3, checked in check_identities);
    F tube  kind F_<chart> (m = 6 for O / S / Oa, 5 for HR / OaNp / OaNm): the emitted rows of fam_ln_v1 / fam_oan_v1
            (copied below as data-free ring programs: run on a tracer), pins e, s = q^4, v (box) ++ the U tube zero (U2, V3),
            U3 = i U2 + G V3; unknowns UNSCALED (the record's zscale / rscale are moved into centres, radii and Y exactly).
  Base map (verifier base_models): e, s, v affine pins; S(v), C(v), Pv = -(4/3) S, Qv = (4/3) C (1/3 = rcp(3) with seed 0),
    G = e^3 s^3, m1 = e G, m2, m3 = (1 - m1)/2 +- (m2 - m3)/2, m2 - m3 = -G Pv, t - 1 = -G Qv, tau3, T = 1 + G tau3,
    Fn = Fn_re + i Fn_im, Tp = T + i, Tm = T - i.
  Layout PTM.Lay(3, D, 60, 184) (default D = 10; the models have total degree 9).  Data at 2^128 -> 2^60 (exact for
  centres and hints, radii rounded up); terms above degree D dropped with their l1 mass added to the radius.
Mirror: ptmc1_base_v1 e916a4838f844fc1, ptmc1_rb_v1 ef1db9d7fe6e12fa,
ptmc1_rb_v2 73ed2b9323e014cc, ptmc1_emit_v3 81ae8d6d259487ae)."""
import json
import os
import sys
import time

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'ptmlib'))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ptmc1_base_v1 as B  # noqa: E402
import ptmc1_rb_v1 as RB  # noqa: E402
import ptmc1_rb_v2 as RB2  # noqa: E402
import ln_rows_v1 as LR  # noqa: E402

SC = 60
ONE = 1 << SC
PDATA = 128
SEED3 = (ONE // 3 + 1, 0)


def set_sc(sc):
    """fixed-point scale of the layout (2^SC); every program constant and record conversion follows it"""
    global SC, ONE, SEED3
    SC = sc
    ONE = 1 << sc
    SEED3 = (ONE // 3 + 1, 0)


# ============================================================================================ tracer programs
class Prog:
    """node list with absolute indices; arguments stored as back-offsets (getB(x) = res[len - x])"""

    def __init__(self):
        self.nodes = []
        self.cache = {}

    def nd(self, node):
        key = node
        if key in self.cache:
            return self.cache[key]
        self.nodes.append(node)
        i = len(self.nodes) - 1
        self.cache[key] = i
        return i

    def node2(self, op, x, y):
        # cache on absolute indices, store back-offsets
        key = ('abs', op, x, y)
        if key in self.cache:
            return self.cache[key]
        L = len(self.nodes)
        self.nodes.append((op, L - x, L - y))
        self.cache[key] = L
        return L

    def node1(self, op, x, extra=None):
        key = ('abs', op, x, extra)
        if key in self.cache:
            return self.cache[key]
        L = len(self.nodes)
        if op == 'neg':
            self.nodes.append(('neg', L - x))
        elif op == 'smul':
            self.nodes.append(('smul', extra, L - x))
        elif op == 'rcp':
            self.nodes.append(('rcp', L - x, extra))
        else:
            raise ValueError(op)
        self.cache[key] = L
        return L


class T:
    """tracer value: a node of a Prog"""

    def __init__(self, P, i):
        self.P, self.i = P, i

    def _c(self, k):
        if isinstance(k, T):
            return k
        if isinstance(k, int):
            return T(self.P, self.P.nd(('cst', k * ONE, 0)))
        raise TypeError(k)

    def __add__(self, o):
        o = self._c(o)
        return T(self.P, self.P.node2('add', self.i, o.i))

    __radd__ = __add__

    def __sub__(self, o):
        o = self._c(o)
        return T(self.P, self.P.node2('sub', self.i, o.i))

    def __rsub__(self, o):
        o = self._c(o)
        return T(self.P, self.P.node2('sub', o.i, self.i))

    def __mul__(self, o):
        if isinstance(o, int):
            if o == 1:
                return self
            return T(self.P, self.P.node1('smul', self.i, o))
        return T(self.P, self.P.node2('mul', self.i, o.i))

    __rmul__ = __mul__

    def __neg__(self):
        return T(self.P, self.P.node1('neg', self.i))

    def shr(self, k):
        assert 0 < k <= SC
        c = T(self.P, self.P.nd(('cst', 1 << (SC - k), 0)))
        return self * c

    def mulI(self):
        c = T(self.P, self.P.nd(('cst', 0, ONE)))
        return self * c


def fv(P, j):
    return T(P, P.nd(('fv', j)))


def pv(P, k):
    return T(P, P.nd(('pv', k)))


def cstT(P, a, b=0):
    return T(P, P.nd(('cst', a, b)))


def base_trace(P):
    """the verifier's base_models / angle_polys / base_formulas on pins pv0 = e, pv1 = s = q^4, pv2 = v"""
    e, s, v = pv(P, 0), pv(P, 1), pv(P, 2)
    three = cstT(P, 3 * ONE)
    inv3 = T(P, P.node1('rcp', three.i, 0))            # 1/3 = rcp(3) with seed index 0

    def div3(x):
        return x * inv3
    v2 = v * v
    v4 = v2 * v2
    S = (v * (402 - 165 * v2 + 19 * v4)).shr(8)
    C = ((1 - v2) * (256 - 55 * v2)).shr(8)
    Pv = -div3(4 * S)
    Qv = div3(4 * C)
    e2 = e * e
    e3 = e2 * e
    s2 = s * s
    G = e3 * (s2 * s)
    m1 = e * G
    dl = -(G * Pv)
    sh = (1 - m1).shr(1)
    hdl = dl.shr(1)
    m2 = sh + hdl
    m3 = sh - hdl
    tau = -(G * Qv)
    t = tau + 1
    G2 = G * G
    tau3 = 3 * (G * (Qv * Qv)) - 3 * Qv - G2 * (Qv * Qv * Qv)
    Tt = 1 + G * tau3
    sh2 = sh * sh
    dl2 = dl * dl
    Fn_re = (2 * (sh2 * sh) + (3 * (sh * dl2)).shr(1)) * (tau3 * (Tt + 1))
    Fn_im = 2 * (Tt * (Pv * (3 * sh2 + dl2.shr(2))))
    t2 = t * t
    kTn = Tt + (t2 + 1) * (t2 + 1) * (t2 + 1)
    iu = cstT(P, 0, ONE)
    Tp = Tt + iu
    Tm = Tt - iu
    Fn = Fn_re + Fn_im.mulI()
    return dict(e=e, s=s, v=v, S=S, C=C, Pv=Pv, Qv=Qv, e2=e2, e3=e3, s2=s2, G=G, m1=m1, m2=m2, m3=m3, t=t, T=Tt,
                tau3=tau3, Fn=Fn, kTn=kTn, Tp=Tp, Tm=Tm, iu=iu, dl=dl)


def u_parts(Bq, U2):
    """Q' and the B' coefficient w = tau3 (m2 + i m3) - (1 - i) Pv"""
    Tp, Tm, m2, G, e3 = Bq['Tp'], Bq['Tm'], Bq['m2'], Bq['G'], Bq['e3']
    k0 = (m2 * G) * (Tp * Tp)
    k1 = 2 * ((m2 * m2) * (Tm * Tp))
    k3 = m2 * Tm
    k4 = G * Tp
    U2s = U2 * U2
    inner = U2 * k3 + k4
    Q = U2s * Bq['Fn'] + U2 * k1 + k0 + (U2s * (inner * inner)) * e3
    iu = Bq['iu']
    w = Bq['tau3'] * (m2 + iu * Bq['m3']) - (1 - iu) * Bq['Pv']
    return Q, w


def prog_U():
    """kind U: unknowns fv0 = U2, fv1 = V3; rows Q', B'"""
    P = Prog()
    Bq = base_trace(P)
    U2, V3 = fv(P, 0), fv(P, 1)
    Q, w = u_parts(Bq, U2)
    Brow = Bq['m3'] * Bq['Tp'] * V3 + Bq['Tp'] + U2 * w
    return P.nodes, [Q.i, Brow.i]


NF = {'O': 6, 'S': 6, 'Oa': 6, 'HR': 5, 'OaNp': 5, 'OaNm': 5}


def prog_F(ch):
    """kind F_<ch>: pins pv0..2 = e, s, v, pv3 = U2, pv4 = V3 (U tube zero); unknowns unscaled; rows of the chart"""
    P = Prog()
    Bq = base_trace(P)
    U2, V3 = pv(P, 3), pv(P, 4)
    n = NF[ch]
    Z = [fv(P, j) for j in range(n)]
    if ch in ('O', 'Oa', 'S'):
        U3 = Bq['iu'] * U2 + Bq['G'] * V3
        V = dict(e=Bq['e'], G=Bq['G'], s=Bq['s'], m2=Bq['m2'], m3=Bq['m3'], U2=U2, U3=U3, X=Z[0], Y=Z[1], C12=Z[2],
                 C13=Z[3], C23=Z[4], Wi=Z[5])
        rows = {'O': LR.rows_O, 'Oa': LR.rows_Oa, 'S': LR.rows_S}[ch](V)
    elif ch == 'HR':
        V = dict(e=Bq['e'], G=Bq['G'], m3=Bq['m3'], P=Bq['Pv'], U2=U2, V3=V3, X=Z[0], Yp=Z[1], C12=Z[2], C13=Z[3],
                 C23=Z[4], iu=Bq['iu'])
        rows = LR.rows_HR(V)
    else:
        x0 = 1 if ch == 'OaNp' else -1
        V = dict(e=Bq['e'], G=Bq['G'], m3=Bq['m3'], P=Bq['Pv'], U2=U2, V3=V3, Xp=Z[0], Yp=Z[1], C12=Z[2], C13=Z[3],
                 C23=Z[4], iu=Bq['iu'], X0=x0)
        rows = LR.rows_OaN(V)
    assert len(rows) == n
    return P.nodes, [r.i for r in rows]


def prog_base_outs(names):
    """program whose outputs are the listed base quantities (for the U centre computations in the mirror)"""
    P = Prog()
    Bq = base_trace(P)
    return P.nodes, [Bq[k].i for k in names], P


# ============================================================================================ data conversion
def box_pins(box):
    (ea, eb, ek), (qa, qb, qk), (vc, vh, vk) = [tuple(int(x) for x in p) for p in box[:3]]
    assert ek + 1 <= SC and 4 * qk + 1 <= SC and vk <= SC
    cs = [(ea + eb) << (SC - ek - 1), (qa ** 4 + qb ** 4) << (SC - 4 * qk - 1), vc << (SC - vk)]
    hs = [(eb - ea) << (SC - ek - 1), (qb ** 4 - qa ** 4) << (SC - 4 * qk - 1), vh << (SC - vk)]
    return cs, hs


def pack(ly, coefs, scale_log2=0):
    """[i, j, k, re, im] at 2^128 times 2^scale_log2 -> packed (re, im) at 2^60, kept total degree <= ly.d;
    returns (packed pair, dropped l1 mass at 2^60 rounded up, exact flag)"""
    D = 2 * ly.d + 1
    sh = PDATA - SC - scale_log2
    re = im = 0
    drop = 0
    exact = True
    for i, j, k, a, b in coefs:
        a, b = int(a), int(b)
        if sh >= 0:
            if (a % (1 << sh)) or (b % (1 << sh)):
                exact = False
            a2, b2 = a >> sh, b >> sh        # floor; exact flag reports any loss
        else:
            a2, b2 = a << (-sh), b << (-sh)
        if i + j + k > ly.d:
            drop += abs(a2) + abs(b2) + 2
            continue
        idx = i + j * D + k * D * D
        re += a2 << (ly.s * idx)
        im += b2 << (ly.s * idx)
    return (re, im), drop, exact


def rad60(r, scale_log2=0):
    """radius at 2^128 times 2^scale_log2 -> 2^60, rounded up"""
    sh = PDATA - SC - scale_log2
    r = int(r)
    return -((-r) >> sh) if sh >= 0 else r << (-sh)


def model_poly(m):
    """mirror model -> packed (re, im) without remainder"""
    return (m[0], m[1])


def trunc_deg(ly, pair, dmax):
    """keep the monomials of total degree <= dmax of a packed pair (exact integer slots)"""
    D = 2 * ly.d + 1
    out = []
    for comp in pair:
        cd = coeffs(ly, comp)
        out.append(from_coeffs(ly, {idx: c for idx, c in cd.items()
                                    if (idx % D) + ((idx // D) % D) + (idx // (D * D)) <= dmax}))
    return tuple(out)


def coeffs(ly, x):
    """dict idx -> signed integer coefficient of a packed component (exact for |c| < 2^(s-1))"""
    D = 2 * ly.d + 1
    out = {}
    carry = x
    for idx in range(D ** 3):
        c = carry & ((1 << ly.s) - 1)
        if c >> (ly.s - 1):
            c -= 1 << ly.s
        carry = (carry - c) >> ly.s
        if c:
            out[idx] = c
    assert carry == 0, 'coefficient overflow'
    return out


def from_coeffs(ly, cd):
    return sum(c << (ly.s * idx) for idx, c in cd.items())


def round_pair(ly, pair, q):
    """round every coefficient to the 2^-q grid (q <= 60)"""
    out = []
    for comp in pair:
        cd = coeffs(ly, comp)
        step = 1 << (SC - q)
        out.append(from_coeffs(ly, {k: ((v + step // 2) // step) * step for k, v in cd.items()}))
    return tuple(out)


def l1(ly, pair, dmax=None):
    D = 2 * ly.d + 1
    tot = 0
    for comp in pair:
        for idx, c in coeffs(ly, comp).items():
            i, j, k = idx % D, (idx // D) % D, idx // (D * D)
            if dmax is None or i + j + k <= dmax:
                tot += abs(c)
    return tot


def mul_trunc(ly, a, b, dmax):
    """product of two packed pairs (no remainder), truncated to total degree dmax"""
    m, _ = B.mul(ly, (a[0], a[1], 0, 0), (b[0], b[1], 0, 0))
    return trunc_deg(ly, (m[0], m[1]), dmax)


def inv_newton(ly, a, dmax, iters=6):
    """polynomial approximation of 1/a (a packed pair, no remainder) of total degree dmax by Newton steps"""
    ca = coeffs(ly, a[0]).get(0, 0), coeffs(ly, a[1]).get(0, 0)
    z = complex(ca[0], ca[1]) / ONE
    r0 = 1 / z
    r = (int(round(r0.real * ONE)), int(round(r0.imag * ONE)))
    two = (2 * ONE, 0)
    for _ in range(iters):
        ar = mul_trunc(ly, a, r, dmax)
        t = (two[0] - ar[0], two[1] - ar[1])
        r = mul_trunc(ly, r, t, dmax)
    return r


def eval_outs(ly, prog, outs, pins, seeds, fins=()):
    res, ok = B.evalP(ly, prog, list(fins), pins, seeds)
    assert ok
    return [B.nodeAt(res, k) for k in outs]


YDEG = None          # when set: every preconditioner entry (U and F) truncated to total degree YDEG (size test)


def class_records(ly, dat, name, KU, KF, dY=None):
    """U and F compact-record dicts (plain, before enc_tube) for one class; returns (rU, rF, info)"""
    cd = dat['classes'][name]
    ch = cd['chart']
    n = NF[ch]
    cs, hs = box_pins(dat['box'])
    ps = RB.pins(ly, cs, hs)
    seeds = [SEED3]
    info = {'name': name, 'chart': ch, 'kind': cd['kind']}
    # ---- U tube: U2 centre / radius / yU2 from the record; V3 centre from the mirror
    U2c, dropU2, exU2 = pack(ly, cd['U2'])
    ru = rad60(cd['rU2']) + dropU2
    yU2, _, exY = pack(ly, cd['yU2'])
    if YDEG is not None:
        yU2 = trunc_deg(ly, yU2, YDEG)
    info['exact'] = exU2 and exY
    bprog, bouts, _ = prog_base_outs(['m2', 'm3', 'Tp', 'tau3', 'Pv', 'iu'])
    m2, m3, Tp, tau3, Pv, iu = eval_outs(ly, bprog, bouts, ps, [B.mk(ly, *SEED3)[0]])
    dmax = ly.d
    Tpp, m3p, m2p, t3p, Pvp = (model_poly(x) for x in (Tp, m3, m2, tau3, Pv))
    a = mul_trunc(ly, m3p, Tpp, dmax)                                   # m3 Tp
    ia = inv_newton(ly, a, dmax)
    # w = tau3 (m2 + i m3) - (1 - i) Pv
    m2im3 = (m2p[0] - m3p[1], m2p[1] + m3p[0])
    w1 = mul_trunc(ly, t3p, m2im3, dmax)
    omi_Pv = (Pvp[0] + Pvp[1], Pvp[1] - Pvp[0])                          # (1 - i) Pv
    w = (w1[0] - omi_Pv[0], w1[1] - omi_Pv[1])
    num = mul_trunc(ly, U2c, w, dmax)
    num = (num[0] + Tpp[0], num[1] + Tpp[1])
    V3c = mul_trunc(ly, num, ia, dmax)
    V3c = round_pair(ly, (-V3c[0], -V3c[1]), 64)
    dyU = dY if dY is not None else (6 if YDEG is None else YDEG)
    y22 = round_pair(ly, trunc_deg(ly, ia, dyU), 30)
    t21 = mul_trunc(ly, y22, w, dyU)
    y21 = mul_trunc(ly, t21, yU2, dyU)
    y21 = round_pair(ly, (-y21[0], -y21[1]), 30)
    info['l1_ia'] = l1(ly, ia) / ONE
    info['l1_w'] = l1(ly, w) / ONE
    # v2: TIGHT V3 radius: the smallest rV3 = ru * 2^k (k = -6, -4, ..., 30) for which the U tube passes in the mirror
    # (V3 enters the HR / OaN rows directly; v1's generous radius broke HR tubes)
    rU = {'kind': 0, 'cen': [U2c, V3c], 'rad': [ru, ru], 'Y': [[yU2, (0, 0)], [y21, y22]], 'seed': [SEED3],
          'atoms': [], 'keys': []}
    cs_, hs_ = box_pins(dat['box'])
    ps_ = RB.pins(ly, cs_, hs_)
    rV3 = None
    for k in range(-6, 32, 2):
        cand = (ru << k) if k >= 0 else max(ru >> (-k), 1)
        rU['rad'] = [ru, cand]
        if RB.tubeCheckF(ly, KU['FP'], KU['FO'], KU['JP'], KU['JO'], rU['cen'], rU['rad'], rU['Y'], ps_, rU['seed']):
            rV3 = cand
            break
    if rV3 is None:
        rV3 = 4 * ((l1(ly, ia) * l1(ly, w)) // ONE) * ru // ONE + ru + (1 << (SC - 40))
    rU['rad'] = [ru, rV3]
    info['rV3_over_ru'] = rV3 / ru
    # ---- F tube: unscaled centres / radii / Y
    zs = [int(v) for v in cd.get('zscale', [0] * n)]
    rs = [int(v) for v in cd.get('rscale', [0] * n)]
    cz, rz, dz = [], [], []
    ex = True
    for j in range(n):
        c, dd, e1 = pack(ly, cd['Zc'][j], zs[j])
        cz.append(c)
        rz.append(rad60(cd['r'][j], zs[j]) + dd)
        dz.append(dd)
        ex = ex and e1
    Yz = []
    for i in range(n):
        row = []
        for k in range(n):
            y, _, e1 = pack(ly, cd['Y'][i][k], zs[i] - rs[k])
            if YDEG is not None:
                y = trunc_deg(ly, y, YDEG)
            row.append(y)
            ex = ex and e1
        Yz.append(row)
    info['exactF'] = ex
    info['dropF'] = dz
    rF = {'kind': 1, 'cen': cz, 'rad': rz, 'Y': Yz, 'seed': [SEED3], 'atoms': [], 'keys': []}
    return rU, rF, info


def worst(diag):
    w = 0.0
    for e in diag:
        if e[0] == 'rowF':
            _, i, rh, bs, R, g0, gb = e
            w = max(w, (rh * ONE + bs) / R if R else float('inf'))
            if not (g0 and gb):
                w = float('inf')
        elif e[0] == 'tube_guards':
            w = float('inf')
    return w


def check_class(ly, dat, name, kinds_cache):
    cd = dat['classes'][name]
    ch = cd['chart']
    if 'U' not in kinds_cache:
        FU, OU = prog_U()
        kinds_cache['U'] = RB.make_kind(ly, 2, FU, OU)
    if ch not in kinds_cache:
        FF, OF = prog_F(ch)
        kinds_cache[ch] = RB.make_kind(ly, NF[ch], FF, OF, nzI=[5] if NF[ch] == 6 else [])
    KU, KF = kinds_cache['U'], kinds_cache[ch]
    cs, hs = box_pins(dat['box'])
    ps = RB.pins(ly, cs, hs)
    rU, rF, info = class_records(ly, dat, name, KU, KF)
    t0 = time.time()
    diag = []
    okU = RB.tubeCheckF(ly, KU['FP'], KU['FO'], KU['JP'], KU['JO'], rU['cen'], rU['rad'], rU['Y'], ps, rU['seed'], diag)
    wU = worst(diag)
    cenM, _ = B.mkAll(ly, rU['cen'])
    zp = [B.adde(cenM[j], rU['rad'][j]) for j in range(2)]
    diag = []
    okF = RB.tubeCheckF(ly, KF['FP'], KF['FO'], KF['JP'], KF['JO'], rF['cen'], rF['rad'], rF['Y'], ps + zp, rF['seed'],
                        diag)
    wF = worst(diag)
    info.update(okU=okU, wU=wU, okF=okF, wF=wF, sec=time.time() - t0, nodesU=len(KU['FP']), nodesF=len(KF['FP']),
                jU=len(KU['JP']), jF=len(KF['JP']))
    for key, rec in (('bytesU', rU), ('bytesF', rF)):
        try:
            info[key] = len(RB2.tubec_lean(RB2.enc_tube(ly, rec)))
        except AssertionError:
            info[key] = -1          # compact TubeC digit width (7 bits) exceeded
    return rU, rF, info


def main():
    path = sys.argv[1]
    sel = sys.argv[2] if len(sys.argv) > 2 else 'all'
    d = int(sys.argv[3]) if len(sys.argv) > 3 else 10
    sc = int(sys.argv[4]) if len(sys.argv) > 4 else 60
    s = int(sys.argv[5]) if len(sys.argv) > 5 else 184
    global YDEG
    if len(sys.argv) > 6 and sys.argv[6] != '-':
        YDEG = int(sys.argv[6])
    set_sc(sc)
    ly = B.Lay(3, d, SC, s)
    dat = json.load(open(path))
    assert dat['format'] == 'lowneck_v1' and dat['basis'] == 'mono' and int(dat['P']) == PDATA
    if sel == 'all':
        names = sorted(dat['classes'])
    elif sel.startswith('first:'):
        names = sorted(dat['classes'])[:int(sel[6:])]
    else:
        names = sel.split(',')
    kc = {}
    print('FILE %s box %s layout n3 d%d sc%d s%d classes %d' % (os.path.basename(path), dat['box'], d, sc, s, len(names)),
          flush=True)
    npass = [0, 0]
    for name in names:
        rU, rF, info = check_class(ly, dat, name, kc)
        npass[0] += info['okU']
        npass[1] += info['okF']
        print('%s chart %s kind %s U %s %.3f F %s %.3f dropF %s exact %s/%s nodes U %d/%d F %d/%d bytes U %d F %d %.1f s'
              % (name, info['chart'], info['kind'], 'PASS' if info['okU'] else 'FAIL', info['wU'],
                 'PASS' if info['okF'] else 'FAIL', info['wF'], info['dropF'], info['exact'], info['exactF'],
                 info['nodesU'], info['jU'], info['nodesF'], info['jF'], info['bytesU'], info['bytesF'], info['sec'])
              + ' rV3/ru %.3g' % info.get('rV3_over_ru', -1),
              flush=True)
    print('SUMMARY classes %d U pass %d F pass %d' % (len(names), npass[0], npass[1]), flush=True)


