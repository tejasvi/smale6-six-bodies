"""Search of one tree of the kind ZB2: one of 742 single boxes that the other kinds leave open."""
import sys, os, time, pickle
import numpy as np
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
np.seterr(all='ignore')
os.environ.setdefault('YF', '0'); os.environ.setdefault('ZR', '0'); os.environ.setdefault('ZG', '0')
ZO = float(os.environ.get('ZO', '0.25')); ZS = float(os.environ.get('ZS', '0.5'))
os.environ['ZO'] = str(ZO); os.environ['ZS'] = str(ZS)
import e4est_v4 as E4
import tk2f_v3 as TF
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import tk2mirror_v1 as K
import leaf6mirror_v1 as L5
import tree6_v1 as T6
BATCH = int(os.environ.get('BATCH', '4096'))
U = 1 << 32
NOMOD = os.environ.get('NOMOD', '0') == '1'      # 1: no MOD prefilter (YF / OUT / zones only; for pilots of emittable chunks)
KILLS = os.environ.get('KILLS', 'real')
NOSV3 = os.environ.get('NOSV3', '0') == '1'
CORNERISO = os.environ.get('CORNERISO', '0') == '1'
CORNALL = os.environ.get('CORNALL', '0') == '1'
CORNERZ = 0.0 if CORNERISO else float(os.environ.get('CORNERZ', '0'))
CSQ = ((-0.5, 0.5), (0.5, 1.5), (-0.5, 0.5), (0.5, 1.5))   # corner square: Re W2, Im W2, Re W3, Im W3
if KILLS == 'real':
    sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
    sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
    import mf6mirror_v1 as MF6
    sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
    import mode4_v1 as M4
    import corner1mirror_v1 as CM


def out_codes(C, tc):
    """first passing OUT code 0..10 of tree5_v1.out_check on the whole box (-1: none). Float, exact for dyadic boxes."""
    x2lo, x2hi = C[:, 0], C[:, 1]
    if tc:
        tlo, thi = C[:, 2], C[:, 3]; x3lo = x2lo + tlo; x3hi = x2hi + thi
    else:
        x3lo, x3hi = C[:, 2], C[:, 3]; tlo = x3lo - x2hi; thi = x3hi - x2lo
    conds = [(4 * x2hi <= tlo) if tc else (5 * x2hi <= x3lo), x3hi <= 10, 15 < x2lo, x2hi * U <= 226492416, thi * U <= 51380224,
             (10 <= x2lo) & (36 * thi <= x2lo), (9 <= x2lo) & (40 * thi <= x2lo), (x2hi <= 1 / 8) & (x3hi * U <= 62277025792),
             x2hi <= 2, 75 <= x3lo, 60 <= tlo]
    oc = np.full(C.shape[0], -1, dtype=np.int8)
    for i in range(10, -1, -1):
        oc = np.where(conds[i], i, oc)
    return oc


CAPS = os.environ.get('CAPS', '1') == '1'
for _k, _v in (('YFFIRST', '1'), ('MODMAXBITS', '2000'), ('CORNALL', '1'), ('ZONE7', '1')):
    os.environ.setdefault(_k, _v)
CORNALL = os.environ.get('CORNALL', '1') == '1'
NOSV3 = NOSV3 or not CAPS


ZKTN = int(os.environ.get('ZKTN', '1')); ZKTD = int(os.environ.get('ZKTD', '10'))
ZRN = int(os.environ.get('ZRN', '198')); ZRD = int(os.environ.get('ZRD', '1'))
ZCN = int(os.environ.get('ZCN', '15')); ZCD = int(os.environ.get('ZCD', '1'))
ZHN = int(os.environ.get('ZHN', '33')); ZHD = int(os.environ.get('ZHD', '1'))


def ann_codes(Cb, tc):
    """first Z-O4 HOLE-BOX OUT code 0..6 on the whole box (-1 none): float pre-filter with a margin, every hit confirmed by annout_exact."""
    x2l, x2h = Cb[:, 0], Cb[:, 1]
    R = ZRN / ZRD; Rc = ZCN / ZCD; Rh = ZHN / ZHD; kt = ZKTN / ZKTD

    def lo(l, h):
        return np.maximum(0.0, np.maximum(l, -h))

    def hi(l, h):
        return np.maximum(np.abs(l), np.abs(h))
    if tc:
        tl, th = Cb[:, 2], Cb[:, 3]
        c0 = tl >= 4 * x2h - 1e-9
        c1 = 36 * th < x2l + 1e-9
        d3hi = np.maximum(np.abs(Cb[:, 9] - x2l - tl), np.abs(Cb[:, 8] - x2h - th))
        tlo = tl
    else:
        x3l, x3h = Cb[:, 2], Cb[:, 3]
        c0 = x3l >= 5 * x2h - 1e-9
        c1 = 36 * x3h < 37 * x2l + 1e-9
        d3hi = np.maximum(np.abs(Cb[:, 9] - x3l), np.abs(Cb[:, 8] - x3h))
        tlo = x3l - x2h
    Alo = np.maximum(0.0, np.maximum(Cb[:, 4] - x2h, x2l - Cb[:, 5]))
    c2 = 4 * (Alo ** 2 + lo(Cb[:, 6], Cb[:, 7]) ** 2) > x2h ** 2 * (1 - 1e-9)
    dRehi = np.maximum(np.abs(Cb[:, 5] - x2l), np.abs(Cb[:, 4] - x2h))
    S = dRehi + hi(Cb[:, 6], Cb[:, 7]) + d3hi + hi(Cb[:, 10], Cb[:, 11])
    c3 = S <= kt * tlo * (1 + 1e-9) + 1e-9
    w3hi = hi(Cb[:, 8], Cb[:, 9]) ** 2 + hi(Cb[:, 10], Cb[:, 11]) ** 2
    c4 = w3hi < Rc * Rc * (1 + 1e-9)
    c5 = lo(Cb[:, 8], Cb[:, 9]) ** 2 + lo(Cb[:, 10], Cb[:, 11]) ** 2 >= R * R * (1 - 1e-9)
    c6 = (Cb[:, 9] <= 1e-9) & (w3hi < Rh * Rh * (1 + 1e-9))
    conds = [c0, c1, c2, c3, c4, c5, c6]
    oc = np.full(Cb.shape[0], -1, dtype=np.int8)
    cand = np.nonzero(np.any(np.stack(conds, axis=1), axis=1))[0]
    for i in cand:
        box = ibox(Cb[i])
        for code in range(7):
            if conds[code][i] and annout_exact(box, tc, code):
                oc[i] = code
                break
    return oc


def annout_exact(box, tc, code):
    """exact integer twin of the planned Lean H4BH1.ZBOutV1.zbOut ZKTN ZKTD ZRN ZRD ZCN ZCD ZHN ZHD tc b code."""
    (C0, H0), (C1, H1), (C2, H2), (C3, H3), (C4, H4), (C5, H5) = box
    x2hi = max(0, C0 + H0)

    def loA(c, h):
        return max(0, abs(c) - h)
    if code == 0:
        return (C1 - H1 >= 4 * (C0 + H0)) if tc else (C1 - H1 >= 5 * (C0 + H0))
    if code == 1:
        return (36 * (C1 + H1) < C0 - H0) if tc else (36 * (C1 + H1) < 37 * (C0 - H0))
    if code == 2:
        A = max(0, abs(C2 - C0) - H2 - H0); B = loA(C3, H3)
        return x2hi * x2hi < 4 * (A * A + B * B)
    if code == 3:
        if tc:
            d3c = C4 - C0 - C1; d3h = H4 + H0 + H1; tlo = max(0, C1 - H1)
        else:
            d3c = C4 - C1; d3h = H4 + H1; tlo = max(0, (C1 - C0) - H1 - H0)
        S = (abs(C2 - C0) + H2 + H0) + (abs(C3) + H3) + (abs(d3c) + d3h) + (abs(C5) + H5)
        return ZKTD * S <= ZKTN * tlo
    if code == 4:
        return ZCD * ZCD * ((abs(C4) + H4) ** 2 + (abs(C5) + H5) ** 2) < ZCN * ZCN * U * U
    if code == 5:
        return ZRN * ZRN * U * U <= ZRD * ZRD * (loA(C4, H4) ** 2 + loA(C5, H5) ** 2)
    if code == 6:
        return C4 + H4 <= 0 and ZHD * ZHD * ((abs(C4) + H4) ** 2 + (abs(C5) + H5) ** 2) < ZHN * ZHN * U * U
    return False


def zone_code(C):
    def dmax(rl, rh, il, ih, p):
        return np.hypot(np.maximum(np.abs(rl - p.real), np.abs(rh - p.real)), np.maximum(np.abs(il - p.imag), np.abs(ih - p.imag)))
    p2p = dmax(C[:, 4], C[:, 5], C[:, 6], C[:, 7], 1j); p2m = dmax(C[:, 4], C[:, 5], C[:, 6], C[:, 7], -1j)
    p3p = dmax(C[:, 8], C[:, 9], C[:, 10], C[:, 11], 1j); p3m = dmax(C[:, 8], C[:, 9], C[:, 10], C[:, 11], -1j)
    return ((p2p <= ZO) & (p3m <= ZO)) | ((p2m <= ZO) & (p3p <= ZO)) | ((p2p <= ZS) & (p3p <= ZS)) | ((p2m <= ZS) & (p3m <= ZS))


def yf_block(Cb, kb, sl, codes, SM):
    """YF (tk2f_v3 twin) for the boxes with kb < 0; sets kb = 0, codes and the smear SM in place."""
    need = kb < 0
    if need.any():
        idx = np.nonzero(need)[0]
        SMi = np.zeros((len(idx), 4))
        ok, pb = TF.status(Cb[idx], want_all=False, smear=SMi)
        allk = ok & (pb != 0).all(axis=1)
        low = np.full((len(idx), 32), -1, dtype=np.int8)
        for c in range(8, -1, -1):
            low = np.where(((pb >> c) & 1) == 1, c, low)
        ii = idx[allk]
        kb[ii] = 0
        cb = codes[sl]; cb[ii] = low[allk]; codes[sl] = cb
        sm = SM[sl]; sm[idx] = np.where(ok[:, None], SMi, 0.0); SM[sl] = sm


Z4M = os.environ.get('Z4M', '0') == '1'
if Z4M and 'CORNALL' not in os.environ:
    CORNALL = True


def outz_exact(box, tc):
    """exact replica of HE2B.Z4M.outZC tc b = outZ (bxC tc b) (OutDefsV1), box = ibox list of (signed centre, half-width) at 2^32."""
    b = [list(p) for p in box]
    if tc:   # toX: x3 centre = c0 + c1, h1' = h0 + h1
        b[1] = [b[0][0] + b[1][0], b[0][1] + b[1][1]]
    (C0, H0), (C1, H1), (C2, H2), (C3, H3), (C4, H4), (C5, H5) = b
    F = 4 * 4294967296
    outA = (abs(C2) + H2 <= F) and (abs(C3) + H3 <= F) and (abs(C4) + H4 <= F) and (abs(C5) + H5 <= F)
    def lo(c, h):
        return max(0, abs(c) - h)
    R16 = 16 * 4294967296
    outB = (R16 * R16 <= lo(C2, H2) ** 2 + lo(C3, H3) ** 2) or (R16 * R16 <= lo(C4, H4) ** 2 + lo(C5, H5) ** 2)
    lhs = 40 * (abs(C2 - C0) + H2 + H0 + abs(C3) + H3 + (abs(C4 - C1) + H4 + H1 + abs(C5) + H5))
    rhs = max(0, (C1 - C0) - (H0 + H1))
    outC = lhs <= rhs
    return outA or outB or outC


def outz_codes(Cb, tc):
    """float pre-filter of outZC (no margin), each candidate confirmed by outz_exact; returns a bool mask."""
    x2l, x2h = Cb[:, 0], Cb[:, 1]
    if tc:
        x3l, x3h = Cb[:, 0] + Cb[:, 2], Cb[:, 1] + Cb[:, 3]
    else:
        x3l, x3h = Cb[:, 2], Cb[:, 3]
    W = Cb[:, 4:12]
    inA = np.all(np.abs(W) <= 4.0 + 1e-12, axis=1)
    def lo(l, h):
        return np.maximum(0.0, np.maximum(l, -h))
    r2 = lo(Cb[:, 4], Cb[:, 5]) ** 2 + lo(Cb[:, 6], Cb[:, 7]) ** 2
    r3 = lo(Cb[:, 8], Cb[:, 9]) ** 2 + lo(Cb[:, 10], Cb[:, 11]) ** 2
    inB = (r2 >= 256.0 - 1e-9) | (r3 >= 256.0 - 1e-9)
    l1 = np.maximum(np.abs(Cb[:, 4] - x2l), np.abs(Cb[:, 5] - x2h)) + np.maximum(np.abs(Cb[:, 4] - x2h), np.abs(Cb[:, 5] - x2l))
    tub = (np.maximum(np.abs(Cb[:, 4] - x2l), np.abs(Cb[:, 5] - x2l)) + np.maximum(np.abs(Cb[:, 6]), np.abs(Cb[:, 7]))
           + np.maximum(np.abs(Cb[:, 8] - x3l), np.abs(Cb[:, 9] - x3l)) + np.maximum(np.abs(Cb[:, 10]), np.abs(Cb[:, 11])))
    inC = 40.0 * (tub + (x2h - x2l) + (x3h - x3l)) <= (x3l - x2h) + 1e-9
    cand = np.nonzero(inA | inB | inC)[0]
    mask = np.zeros(Cb.shape[0], dtype=bool)
    for i in cand:
        if outz_exact(ibox(Cb[i]), tc):
            mask[i] = True
    return mask


def evaluate(C, tc):
    """kind (-1 none, 0 YF, 2 reserved (MOD / ZONE), 3 OUT), sub (OUT code / MOD-ZONE tag), codes (n, 32), smear (n, 4)."""
    TF.CHART = 't' if tc else 'x3'
    n = C.shape[0]
    kind = np.full(n, -1, dtype=np.int8); sub = np.zeros(n, dtype=np.int8)
    codes = np.full((n, 32), -1, dtype=np.int8); SM = np.zeros((n, 4))
    PAYS = {}
    for b0 in range(0, n, BATCH):
        sl = slice(b0, min(n, b0 + BATCH)); Cb = C[sl]; nb = Cb.shape[0]
        kb = np.full(nb, -1, dtype=np.int8); sb = np.zeros(nb, dtype=np.int8)
        oc = ann_codes(Cb, tc)
        kb = np.where(oc >= 0, 3, kb); sb = np.where(oc >= 0, oc, sb)
        if KILLS == 'real':
            if CORNERZ > 0:
                def dmx(rl, rh, il, ih, pt):
                    return np.hypot(np.maximum(np.abs(rl - pt.real), np.abs(rh - pt.real)), np.maximum(np.abs(il - pt.imag), np.abs(ih - pt.imag)))
                incz = (dmx(Cb[:, 4], Cb[:, 5], Cb[:, 6], Cb[:, 7], 1j) <= CORNERZ) & (dmx(Cb[:, 8], Cb[:, 9], Cb[:, 10], Cb[:, 11], 1j) <= CORNERZ)
                kb = np.where(incz & (kb < 0), 5, kb)
            for i in np.nonzero(kb < 0)[0]:
                r = Cb[i]; box = ibox(r)
                bx = tuple(((v[0], 0) if v[0] >= 0 else (0, -v[0])) for v in box) + tuple(v[1] for v in box)
                code = MF6.first_kill6(tc, bx)
                if code == 0 and ZONE7:
                    code = MF7.first_kill7(tc, bx)
                    assert 0 <= code < 64
                if code > 0:
                    kb[i] = 2; sb[i] = code
            if YFFIRST and CAPS:
                yf_block(Cb, kb, sl, codes, SM)
            if not NOSV3:
                for i in np.nonzero(kb < 0)[0]:
                    box = ibox(Cb[i])
                    try:
                        pm = MODF.payload_mod_fast(box, tc, cap=MODCAP) if MODFAST else M4.payload_mod(box, tc)
                    except (ZeroDivisionError, ValueError, AssertionError):
                        pm = None
                    if pm is not None and int(pm[1]) <= MODMAXBITS:
                        kb[i] = 4; PAYS[b0 + i] = ('mod', pm[0], pm[1])
        elif not NOMOD:
            if tc:
                Cx = Cb.copy(); Cx[:, 2] = Cb[:, 0] + Cb[:, 2]; Cx[:, 3] = Cb[:, 1] + Cb[:, 3]
                km, _, _, _, kt = E4.evaluate(Cx, Cb[:, 2:4])
            else:
                km, _, _, _, kt = E4.evaluate(Cb)
            km = np.asarray(km, dtype=bool) & (kb < 0)
            kb = np.where(km, 2, kb); sb = np.where(km, np.clip(kt, 0, 7), sb)
        else:
            kz = zone_code(Cb) & (kb < 0)
            kb = np.where(kz, 2, kb); sb = np.where(kz, 5, sb)
        if CAPS and not (KILLS == 'real' and YFFIRST):
            yf_block(Cb, kb, sl, codes, SM)
        if KILLS == 'real':
            for i in np.nonzero(kb < 0)[0]:
                r = Cb[i]
                if not CORNALL:
                    meet = all(r[4 + 2 * q] < hi and r[5 + 2 * q] > lo for q, (lo, hi) in enumerate(CSQ))
                    if not meet:
                        continue
                try:
                    pay, st_ = CM.corn_find(ibox(r), tc)
                except (ZeroDivisionError, ValueError, AssertionError):
                    pay = None
                if pay is not None:
                    kb[i] = 7; PAYS[b0 + i] = ('corn', pay, 64)
        kind[sl] = kb; sub[sl] = sb
    return kind, sub, codes, SM, PAYS


def split_dims(Cs, SMs):
    wx = np.stack([(Cs[:, 1] - Cs[:, 0]) / Cs[:, 0], (Cs[:, 3] - Cs[:, 2]) / np.maximum(Cs[:, 2], 1e-9)], axis=1)
    wW = Cs[:, [5, 7, 9, 11]] - Cs[:, [4, 6, 8, 10]]
    W2c = (Cs[:, 4] + Cs[:, 5]) / 2 + 1j * (Cs[:, 6] + Cs[:, 7]) / 2; W3c = (Cs[:, 8] + Cs[:, 9]) / 2 + 1j * (Cs[:, 10] + Cs[:, 11]) / 2
    s2 = np.minimum(np.minimum(np.abs(W2c - 1j), np.abs(W2c + 1j)), np.abs(W2c - W3c)) + 0.05 * (1 + np.abs(W2c))
    s3 = np.minimum(np.minimum(np.abs(W3c - 1j), np.abs(W3c + 1j)), np.abs(W2c - W3c)) + 0.05 * (1 + np.abs(W3c))
    sc = np.concatenate([wx * 4.0, wW / np.stack([s2, s2, s3, s3], axis=1)], axis=1)
    j = np.argmax(sc, axis=1)
    ok_ = SMs.max(axis=1) > 0
    jv = np.argmax(SMs, axis=1)
    jW2 = np.where(wW[:, 0] >= wW[:, 1], 2, 3); jW3 = np.where(wW[:, 2] >= wW[:, 3], 4, 5)
    js = np.select([jv == 0, jv == 1, jv == 2, jv == 3], [jW2, jW3, np.zeros_like(jv), np.ones_like(jv)])
    return np.where(ok_, js, j)


class Tree:
    """flat node store: kind (-2 chart switch, -1 split, 0 YF, 2 reserved, 3 OUT), dim, left, right (right unused for switches),
    tc, box (float), sub, codes."""
    def __init__(s):
        s.kind = []; s.dim = []; s.left = []; s.right = []; s.tc = []; s.box = []; s.sub = []; s.codes = []; s.pay = []

    def new(s, box, tc):
        s.kind.append(-1); s.dim.append(-1); s.left.append(-1); s.right.append(-1); s.tc.append(tc)
        s.box.append(np.array(box, dtype=float)); s.sub.append(0); s.codes.append(None); s.pay.append(None)
        return len(s.kind) - 1


NPROC = int(os.environ.get('NPROC', '1'))
ZONE7 = os.environ.get('ZONE7', '1') == '1'
if ZONE7:
    sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
    import mf7mirror_v1 as MF7
YFFIRST = os.environ.get('YFFIRST', '0') == '1'
MODMAXBITS = int(os.environ.get('MODMAXBITS', '100000000'))
MODFAST = os.environ.get('MODFAST', '1') == '1'
MODCAP = int(os.environ.get('MODCAP', '4000'))
if MODFAST:
    sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
    import modfast_v1 as MODF
_POOL = [None]


def _ev(args):
    return evaluate(args[0], args[1])


def pevaluate(C, tc):
    n = C.shape[0]
    if NPROC <= 1 or n < 256:
        return evaluate(C, tc)
    if _POOL[0] is None:
        import multiprocessing as mp, atexit
        _POOL[0] = mp.get_context('fork').Pool(NPROC)
        atexit.register(_POOL[0].terminate)
    nparts = int(min(NPROC * 4, max(2, n // int(os.environ.get('PSLICE', '64')))))   # v12: slices >= PSLICE boxes (v8-v11: 512)
    bd = np.linspace(0, n, nparts + 1).astype(np.int64)
    res = _POOL[0].map(_ev, [(C[bd[i]:bd[i + 1]], tc) for i in range(nparts)], chunksize=1)
    kind = np.concatenate([r[0] for r in res]); sub = np.concatenate([r[1] for r in res])
    codes = np.concatenate([r[2] for r in res]); SM = np.concatenate([r[3] for r in res])
    PAYS = {}
    for i, r in enumerate(res):
        off = int(bd[i])
        for key, val in r[4].items():
            PAYS[off + int(key)] = val
    return kind, sub, codes, SM, PAYS


NODEBUDGET = int(os.environ.get('NODEBUDGET', '1000000000'))
TIMEBUDGET = float(os.environ.get('TIMEBUDGET', '1e12'))
T0 = [time.time()]
VOL0 = [1.0]
VOLK = [0.0] * 8
OPENBOXES = []


def bfs(T, ids, tc, maxdepth):
    """grow from node ids (all in chart tc) until resolved; returns number unresolved."""
    ids = np.array(ids, dtype=np.int64)
    C = np.vstack([T.box[i] for i in ids]) if len(ids) else np.zeros((0, 12))
    unres = 0
    for depth in range(maxdepth + 1):
        if C.shape[0] == 0:
            break
        t_d = time.time()
        kind, sub, codes, SM, PAYS = pevaluate(C, tc)
        _kc = np.bincount(kind[kind >= 0].astype(np.int64), minlength=8)
        vol = np.prod(C[:, 1::2] - C[:, 0::2], axis=1) / VOL0[0]
        for kk in range(8):
            VOLK[kk] += float(vol[kind == kk].sum())
        sys.stderr.write('depth %d tc %s frontier %d killed YF %d ZONE %d OUT %d MOD %d CORN %d survivors %d nodes %d eval %.1fs vol out %.4f kill %.4f open %.4f\n' % (
            depth, tc, C.shape[0], _kc[0], _kc[2], _kc[3], _kc[4], _kc[7], int((kind < 0).sum()), len(T.kind), time.time() - t_d,
            VOLK[3], sum(VOLK) - VOLK[3], float(vol[kind < 0].sum())))
        sys.stderr.flush()
        for i in np.nonzero(kind >= 0)[0]:
            v = int(ids[i]); T.kind[v] = int(kind[i]); T.sub[v] = int(sub[i])
            if kind[i] == 0:
                T.codes[v] = codes[i].copy()
            elif kind[i] in (4, 7):
                T.pay[v] = PAYS[int(i)]
        surv = kind < 0
        over = (len(T.kind) > NODEBUDGET) or (time.time() - T0[0] > TIMEBUDGET)
        if depth == maxdepth or over:
            unres += int(surv.sum())
            if over:
                OPENBOXES.extend([C[i].copy() for i in np.nonzero(surv)[0]])
            break
        Cs = C[surv]; sid = ids[surv]
        if Cs.shape[0] == 0:
            break
        j = split_dims(Cs, SM[surv])
        lo = 2 * j; ar = np.arange(Cs.shape[0])
        mid = (Cs[ar, lo] + Cs[ar, lo + 1]) / 2
        A = Cs.copy(); B = Cs.copy(); A[ar, lo + 1] = mid; B[ar, lo] = mid
        la = []; ra = []
        for i in range(Cs.shape[0]):
            v = int(sid[i])
            a = T.new(A[i], tc); b = T.new(B[i], tc)
            T.kind[v] = -1; T.dim[v] = int(j[i]); T.left[v] = a; T.right[v] = b
            la.append(a); ra.append(b)
        ids = np.array(la + ra, dtype=np.int64); C = np.vstack([A, B])
    return unres


def to_t_float(r):
    x2c = (r[0] + r[1]) / 2; h0 = (r[1] - r[0]) / 2; x3c = (r[2] + r[3]) / 2; h1 = (r[3] - r[2]) / 2
    q = r.copy(); q[2] = (x3c - x2c) - (h1 + h0); q[3] = (x3c - x2c) + (h1 + h0)
    return q


def ibox(r):
    f = lambda v: int(round(v * U))
    return [(f((r[0] + r[1]) / 2), f((r[1] - r[0]) / 2)), (f((r[2] + r[3]) / 2), f((r[3] - r[2]) / 2)),
            (f((r[4] + r[5]) / 2), f((r[5] - r[4]) / 2)), (f((r[6] + r[7]) / 2), f((r[7] - r[6]) / 2)),
            (f((r[8] + r[9]) / 2), f((r[9] - r[8]) / 2)), (f((r[10] + r[11]) / 2), f((r[11] - r[10]) / 2))]


def out_check(box, tc, code):
    (C0, H0), (C1, H1) = box[0], box[1]
    x2lo = C0 - H0; x2hi = C0 + H0; lo1 = C1 - H1; hi1 = C1 + H1
    if tc:
        x3lo = x2lo + lo1; x3hi = x2hi + hi1; tlo = lo1; thi = hi1
    else:
        x3lo = lo1; x3hi = hi1; tlo = lo1 - x2hi; thi = hi1 - x2lo
    if code == 0:
        return 4 * x2hi <= tlo if tc else 5 * x2hi <= x3lo
    if code == 1:
        return x3hi <= 10 * U
    if code == 2:
        return 15 * U < x2lo
    if code == 3:
        return x2hi <= 226492416
    if code == 4:
        return thi <= 51380224
    if code == 5:
        return 10 * U <= x2lo and 36 * thi <= x2lo
    if code == 6:
        return 9 * U <= x2lo and 40 * thi <= x2lo
    if code == 7:
        return x2hi <= U // 8 and x3hi <= 62277025792
    if code == 8:
        return x2hi <= 2 * U
    if code == 9:
        return 75 * U <= x3lo
    if code == 10:
        return 60 * U <= tlo
    return False


def exact_codes(r, tc, pred):
    box = ibox(r)
    if not L5.box_q(box, tc)[4]:
        return None
    F, ok = L5.leaf_setup6(box, tc)
    if not ok:
        return None
    P = K.leaf_shared(F)
    cap = L5.Cap(F, P, box, tc)
    out = []
    for m in range(32):
        c0 = int(pred[m])
        if c0 >= 0 and L5.leaf_test6(P, cap, box, tc, m, c0):
            out.append(c0); continue
        got = -1
        for c in range(9):
            if c != c0 and L5.leaf_test6(P, cap, box, tc, m, c):
                got = c; break
        if got < 0:
            return None
        out.append(got)
    return out


def corner_isolate(T, roots):
    """split the given root nodes along W coordinates until every piece is inside the corner square (-> kind 6 leaf) or misses it
    (-> returned for the BFS). Returns (normal roots list, corner leaf ids)."""
    normal = []; corner = []
    st = list(roots)
    while st:
        v = st.pop()
        r = T.box[v]
        inside = True; miss = False; jsplit = -1
        for q, (lo, hi) in enumerate(CSQ):
            a, b = r[4 + 2 * q], r[5 + 2 * q]
            if b <= lo or a >= hi:
                miss = True; break
            if not (a >= lo and b <= hi):
                inside = False
                if jsplit < 0:
                    jsplit = 2 + q
        if miss:
            normal.append(v); continue
        if inside:
            T.kind[v] = 6; corner.append(v); continue
        lo_i = 2 * jsplit; mid = (r[lo_i] + r[lo_i + 1]) / 2
        A = r.copy(); B = r.copy(); A[lo_i + 1] = mid; B[lo_i] = mid
        a = T.new(A, T.tc[v]); b = T.new(B, T.tc[v])
        T.kind[v] = -1; T.dim[v] = jsplit; T.left[v] = a; T.right[v] = b
        st.append(b); st.append(a)
    return normal, corner


def annroot(k, j, m=0):
    return [float(v) for v in os.environ['ROOTBOX'].split(',')]


def main():
    k, j = int(sys.argv[1]), int(sys.argv[2]); outp = sys.argv[3]
    maxdepth = int(sys.argv[4]) if len(sys.argv) > 4 else 60
    L = int(sys.argv[5]) if len(sys.argv) > 5 else 150
    EXACT = (sys.argv[6] if len(sys.argv) > 6 else '1') == '1'
    t0 = time.time()
    T = Tree()
    m = 0
    root = annroot(k, j)
    rtc = False
    if os.environ.get('ROOTBOX'):   # test mode: an explicit dyadic box (12 floats) in chart ROOTTC instead of the cell
        root = [float(v) for v in os.environ['ROOTBOX'].split(',')]
        rtc = os.environ.get('ROOTTC', '0') == '1'
    r0 = T.new(root, rtc)
    VOL0[0] = float(np.prod(np.array(root)[1::2] - np.array(root)[0::2]))
    T0[0] = time.time()
    diag = rtc
    unres = bfs(T, [r0], rtc, maxdepth)
    tg = time.time() - t0
    nrej = 0; nver = 0; tex = 0.0; rounds = 0; oute = 0
    if EXACT:
        todo = [v for v in range(len(T.kind)) if T.kind[v] == 0]
        frac = float(os.environ.get('EXACTFRAC', '1'))   # < 1: verify a random sample of YF leaves (Lean is the final check)
        if frac < 1 and todo:
            rs = np.random.default_rng(int(os.environ.get('EXACTSEED', '1')))
            todo = [v for v in todo if rs.random() < frac]
        while todo and rounds < 6:
            rounds += 1
            rej = []
            t1 = time.time()
            for v in todo:
                cs = exact_codes(T.box[v], T.tc[v], T.codes[v]); nver += 1
                if cs is None:
                    rej.append(v)
                else:
                    T.codes[v] = np.array(cs, dtype=np.int8)
            tex += time.time() - t1
            nrej += len(rej)
            if not rej:
                break
            newroots = {False: [], True: []}
            for v in rej:
                r = T.box[v]
                jj = int(split_dims(r[None, :], np.zeros((1, 4)))[0])
                lo = 2 * jj; mid = (r[lo] + r[lo + 1]) / 2
                A = r.copy(); B = r.copy(); A[lo + 1] = mid; B[lo] = mid
                a = T.new(A, T.tc[v]); b = T.new(B, T.tc[v])
                T.kind[v] = -1; T.dim[v] = jj; T.left[v] = a; T.right[v] = b; T.codes[v] = None
                newroots[T.tc[v]] += [a, b]
            n0 = len(T.kind)
            for tcv in (False, True):
                if newroots[tcv]:
                    unres += bfs(T, newroots[tcv], tcv, maxdepth)
            todo = [v for v in newroots[False] + newroots[True] + list(range(n0, len(T.kind))) if T.kind[v] == 0]
        for v in range(len(T.kind)):
            if T.kind[v] == 3 and not annout_exact(ibox(T.box[v]), T.tc[v], T.sub[v]):
                oute += 1
    if unres > 0 and os.environ.get('PILOT', '0') == '1':
        kinds = np.array(T.kind)
        cnt = {nm: int((kinds == c).sum()) for nm, c in (('YF', 0), ('ZONE', 2), ('OUT', 3), ('MOD', 4), ('CORNS', 7))}
        nleaf = int(sum(cnt.values()))
        res = dict(k=k, j=j, m=m, leaves=nleaf, counts=cnt, unresolved=unres, nodes=len(T.kind), gen_s=tg, exact_s=tex, verified=nver,
                   rejected=nrej, volk=list(VOLK), open_boxes=[list(map(float, r)) for r in OPENBOXES[:20000]], n_open=len(OPENBOXES),
                   root=root, rtc=rtc)
        with open(outp, 'wb') as fh:
            pickle.dump(res, fh)
        print('e4zb_v1 PILOT cell (%d,%d): leaves %d %s unres %d nodes %d | vol out %.4f killed %.4f | gen %.1fs exact %.1fs (%d verified, %d rejected)' % (
            k, j, nleaf, cnt, unres, len(T.kind), VOLK[3], sum(VOLK) - VOLK[3], tg, tex, nver, nrej), flush=True)
        return
    # leaf counts, chunking
    n = len(T.kind)
    lc = np.zeros(n, dtype=np.int64); res_ = np.zeros(n, dtype=bool); nn = np.zeros(n, dtype=np.int64); c6 = np.zeros(n, dtype=bool)
    order = []; st = [r0]
    while st:
        v = st.pop(); order.append(v)
        if T.kind[v] == -1:
            st.append(T.left[v]); st.append(T.right[v])
        elif T.kind[v] == -2:
            st.append(T.left[v])
    for v in reversed(order):
        kd = T.kind[v]
        if kd == -1:
            lc[v] = lc[T.left[v]] + lc[T.right[v]]; res_[v] = res_[T.left[v]] or res_[T.right[v]]; nn[v] = 1 + nn[T.left[v]] + nn[T.right[v]]
            c6[v] = c6[T.left[v]] or c6[T.right[v]]
        elif kd == -2:
            lc[v] = lc[T.left[v]]; res_[v] = res_[T.left[v]]; nn[v] = 1 + nn[T.left[v]]; c6[v] = c6[T.left[v]]
        else:
            lc[v] = 1; res_[v] = (kd in (5, 6)) or (kd < 0); nn[v] = 1; c6[v] = (kd == 6)
    chunks = []
    skel_nodes = []

    def ibox_path(v):
        return ibox(T.box[v])
    PURESPLIT = os.environ.get('PURESPLIT', '0') == '1'   # 1: a chunk may not contain reserved (MOD / ZONE) leaves unless it is one leaf
    st = [r0]
    while st:
        v = st.pop()
        if T.kind[v] >= 0 or (lc[v] <= L and not (PURESPLIT and res_[v]) and not c6[v]):
            chunks.append(v)
        else:
            skel_nodes.append(v)
            if T.kind[v] == -1:
                st.append(T.right[v]); st.append(T.left[v])
            else:
                st.append(T.left[v])
    chunkset = set(chunks)

    def encode(root, ext_mode):
        val = 0; pos = 0
        stk = [root]
        while stk:
            v = stk.pop()
            if ext_mode and v in chunkset:
                val |= (1 | (1 << 1)) << pos; pos += 3      # leaf, kind 1 = EXT
                continue
            kd = T.kind[v]
            if kd == -1:
                val |= (int(T.dim[v]) << 1) << pos; pos += 4
                stk.append(T.right[v]); stk.append(T.left[v])
            elif kd == -2:
                val |= (6 << 1) << pos; pos += 4
                stk.append(T.left[v])
            elif kd == 0:
                val |= 1 << pos; pos += 3                   # leaf, kind 0
                pay = 0
                for m in range(32):
                    pay |= int(T.codes[v][m]) << (4 * m)
                val |= pay << pos; pos += 128
            elif kd == 3:
                val |= (1 | (3 << 1)) << pos; pos += 3
                val |= (int(T.sub[v]) & 15) << pos; pos += 4
            elif kd == 2:
                val |= (1 | (2 << 1)) << pos; pos += 3      # leaf kind 2
                val |= 0 << pos; pos += 1                  # sub-kind 0 = ZONE
                val |= (int(T.sub[v]) & 63) << pos; pos += 6
            elif kd in (4, 7):
                tagp, pst, pnb = T.pay[v]
                val |= (1 | (2 << 1)) << pos; pos += 3      # leaf kind 2
                val |= 1 << pos; pos += 1                  # sub-kind 1 = MOD slot (H4BH1.ModDispV1.modD)
                val |= (1 if kd == 4 else 0) << pos; pos += 1   # dispatch: 1 moduli (HE1H1.ModE4V1.modS), 0 corner (HE4B.cornS)
                if kd == 4:
                    assert 0 < int(pnb) < (1 << 20)
                    val |= int(pnb) << pos; pos += 20                 # modD2: 20-bit payload length
                val |= int(pst) << pos; pos += int(pnb)
            else:
                val |= (1 | (2 << 1)) << pos; pos += 3      # kind 5 / 6: PENDING (not emittable)
                val |= 1 << pos; pos += 1
        return val, pos
    recs = []; tbits = 0
    for v in chunks:
        val, nb = encode(v, False)
        recs.append(dict(tc=bool(T.tc[v]), box=ibox(T.box[v]), stream=val, nbits=nb, nodes=int(nn[v]), leaves=int(lc[v]),
                         reserved=bool(res_[v]), corner=bool(T.kind[v] == 6)))
        tbits += nb
    skel_val, skel_bits = encode(r0, True)
    ext = [(bool(T.tc[v]), ibox(T.box[v])) for v in chunks]   # chunk roots in preorder = the skeleton's EXT order
    kinds = np.array(T.kind)
    cnt = {nm: int((kinds == c).sum()) for nm, c in (('YF', 0), ('ZONE', 2), ('OUT', 3), ('MOD', 4), ('CORNS', 7), ('CORNERPH', 5), ('CORNEREXT', 6))}
    nleaf = int((kinds >= 0).sum())
    res = dict(k=k, j=j, m=m, L=L, diag=diag, leaves=nleaf, counts=cnt, unresolved=unres, nodes=n, chunks=recs,
               skel=dict(stream=skel_val, nbits=skel_bits, nodes=len(skel_nodes) + len(chunks), ext=ext, root=ibox(root)),
               gen_s=tg, exact_s=tex, verified=nver, rejected=nrej, rounds=rounds, out_errors=oute, bits=tbits,
               volk=list(VOLK), open_boxes=[list(map(float, r)) for r in OPENBOXES[:20000]], n_open=len(OPENBOXES))
    with open(outp, 'wb') as fh:
        pickle.dump(res, fh)
    nres = sum(1 for r in recs if r['reserved'])
    print('e4zb_v1 cell (%d,%d)%s: leaves %d %s unres %d nodes %d | chunks %d (with reserved %d) skel nodes %d | %.1f B/leaf | gen %.1fs exact %.1fs (%d verified, %d rejected, %d rounds) out-errors %d' % (
        k, j, ' diag(t)' if diag else '', nleaf, cnt, unres, n, len(recs), nres, len(skel_nodes), tbits / 8 / max(nleaf, 1), tg, tex, nver, nrej, rounds, oute), flush=True)


if __name__ == '__main__':
    main()
