"""Float twin of the main test (tk2mirror_v1.py, leaf6mirror_v1.py) over many boxes at once."""
import numpy as np

S2M1 = 0.41421356237309515
EPS = 3e-8          # absolute slack (about 40 units of 2^-32) added to every remainder / majorant comparison
SAFE = 1e-6         # relative slack on kill margins
MON = [(0, 0, 0, 0)]
for _i in range(4):
    _e = [0, 0, 0, 0]; _e[_i] = 1; MON.append(tuple(_e))
for _i in range(4):
    for _j in range(_i, 4):
        _e = [0, 0, 0, 0]; _e[_i] += 1; _e[_j] += 1; MON.append(tuple(_e))
IDX = {m: k for k, m in enumerate(MON)}
NM = 15
PAIRS = []
for _i, _a in enumerate(MON):
    for _j, _b in enumerate(MON):
        _s = tuple(x + y for x, y in zip(_a, _b))
        if sum(_s) <= 2:
            PAIRS.append((_i, _j, IDX[_s]))
LIN = [1, 2, 3, 4]; QUAD = list(range(5, 15))


def oct_abs(z):
    x = np.abs(z.real); y = np.abs(z.imag)
    return np.maximum(x, y) + S2M1 * np.minimum(x, y)


class T:
    __slots__ = ('C', 'a0', 'al', 'aq', 'e', 'ok')

    def __init__(s, C, a0, al, aq, e, ok):
        s.C = C; s.a0 = a0; s.al = al; s.aq = aq; s.e = e; s.ok = ok

    def maj(s):
        return s.a0 + s.al + s.aq


def mk(C, e, ok):
    """groups recomputed from the coefficients (products)."""
    o = oct_abs(C)
    return T(C, o[0], o[1:5].sum(axis=0), o[5:].sum(axis=0), e, ok)


def mk3(C, al, aq, e, ok):
    return T(C, oct_abs(C[0]), al, aq, e, ok)


def t_const(n, z):
    C = np.zeros((NM, n), dtype=complex); C[0] = z
    return mk3(C, np.zeros(n), np.zeros(n), np.zeros(n), np.ones(n, dtype=bool))


def t_var(c, h, j):
    n = c.shape[0]
    C = np.zeros((NM, n), dtype=complex); C[0] = c; C[j] = h
    return mk3(C, np.abs(h) + EPS, np.zeros(n), np.zeros(n), np.ones(n, dtype=bool))


def t_add(a, b):
    return mk3(a.C + b.C, a.al + b.al, a.aq + b.aq, a.e + b.e, a.ok & b.ok)


def t_sub(a, b):
    return mk3(a.C - b.C, a.al + b.al, a.aq + b.aq, a.e + b.e, a.ok & b.ok)


def t_neg(a):
    return T(-a.C, a.a0, a.al, a.aq, a.e, a.ok)


def t_mulI(a):
    return T(1j * a.C, a.a0, a.al, a.aq, a.e, a.ok)


def t_addc(a, z):
    C = a.C.copy(); C[0] = C[0] + z
    return mk3(C, a.al, a.aq, a.e, a.ok)


def t_mulr(a, k):
    ak = np.abs(k)
    return mk3(a.C * k, a.al * ak + EPS, a.aq * ak + EPS, a.e * ak + EPS, a.ok)


def t_mulc(a, z):
    az = oct_abs(z)
    return mk3(a.C * z, a.al * az + EPS, a.aq * az + EPS, a.e * az + EPS, a.ok)


def t_mul(a, b):
    n = a.C.shape[1]
    C = np.zeros((NM, n), dtype=complex)
    for (i, j, k) in PAIRS:
        C[k] += a.C[i] * b.C[j]
    ma = a.maj(); mb = b.maj()
    over = a.al * b.aq + a.aq * b.al + a.aq * b.aq
    prop = a.e * (mb + b.e) + ma * b.e
    return mk(C, over + prop + EPS, a.ok & b.ok)


def t_recip(u):
    u0 = u.C[0]
    good = u0 != 0
    inv0 = np.where(good, 1.0 / np.where(good, u0, 1.0), 0.0)
    d = t_addc(t_mulc(u, inv0), -1.0)
    dm = d.maj() + d.e
    d2 = t_mul(d, d)
    n = u0.shape[0]
    P = t_mulc(t_add(t_sub(t_const(n, 1.0), d), d2), inv0)
    ok = P.ok & d.ok & (dm < 1) & good
    rem = np.where(ok, np.abs(inv0) * dm ** 3 / np.maximum(1 - dm, 1e-300), 0.0)
    return T(P.C, P.a0, P.al, P.aq, P.e + rem + EPS, ok)


def t_pow32(z):
    z0 = z.C[0]
    s0 = np.sqrt(z0)          # numpy principal branch (cut on the negative axis, Im >= 0 side = +0j)
    good = z0 != 0
    iv = np.where(good, 1.0 / np.where(good, z0, 1.0), 0.0)
    d = t_addc(t_mulc(z, iv), -1.0)
    dm = d.maj() + d.e
    d2 = t_mul(d, d)
    inner = t_add(t_addc(t_mulr(d, 1.5), 1.0), t_mulr(d2, 0.375))
    s3 = s0 * s0 * s0
    V = t_mulc(inner, s3)
    ok = V.ok & d.ok & (2 * dm <= 1) & good
    rem = np.where(ok, 0.31 * dm ** 3 * np.abs(s3), 0.0)
    return T(V.C, V.a0, V.al, V.aq, V.e + rem + EPS, ok), s0


CHART = 'x3'   # 't': B[:, 2:4] is the t = x3 - x2 interval (not in leaf v4; for the strip study only)


def setup(B):
    """B (n, 12) boxes [x2l x2h x3l x3h ReW2l ReW2h ImW2l ImW2h ReW3l ReW3h ImW3l ImW3h] (x3 chart, as leaf v4)."""
    n = B.shape[0]
    h2 = (B[:, 1] - B[:, 0]) / 2; h3 = (B[:, 3] - B[:, 2]) / 2
    H2 = (B[:, 5] - B[:, 4]) / 2; H3 = (B[:, 7] - B[:, 6]) / 2; H4 = (B[:, 9] - B[:, 8]) / 2; H5 = (B[:, 11] - B[:, 10]) / 2
    rho2 = np.sqrt(H2 * H2 + H3 * H3); rho3 = np.sqrt(H4 * H4 + H5 * H5)
    x2 = t_var((B[:, 0] + B[:, 1]) / 2 + 0j, h2 + 0j, 3)
    if CHART == 't':
        t = t_var((B[:, 2] + B[:, 3]) / 2 + 0j, h3 + 0j, 4)
        x3 = t_add(x2, t)
        x23 = t_neg(t)
    else:
        x3 = t_var((B[:, 2] + B[:, 3]) / 2 + 0j, h3 + 0j, 4)
        t = None
    W2 = t_var((B[:, 4] + B[:, 5]) / 2 + 1j * (B[:, 6] + B[:, 7]) / 2, rho2 + 0j, 1)
    W3 = t_var((B[:, 8] + B[:, 9]) / 2 + 1j * (B[:, 10] + B[:, 11]) / 2, rho3 + 0j, 2)
    if t is None:
        t = t_sub(x3, x2)
        x23 = t_sub(x2, x3)
    mx2 = t_neg(x2); mx3 = t_neg(x3); mW2 = t_neg(W2); mW3 = t_neg(W3)
    L = [t_mul(t_addc(mx2, 1j), t_addc(mW2, 1j)),
         t_mul(t_addc(mx2, -1j), t_addc(mW2, -1j)),
         t_mul(t_addc(mx3, 1j), t_addc(mW3, 1j)),
         t_mul(t_addc(mx3, -1j), t_addc(mW3, -1j)),
         t_mul(x23, t_sub(W2, W3))]
    ok = np.ones(n, dtype=bool); roots = []
    for Lk in L:
        iL = t_recip(Lk)
        z = t_mulr(iL, -4.0)
        a, s0 = t_pow32(z)
        ok &= iL.ok & z.ok & a.ok
        roots.append(a)
    one = t_const(n, 1.0)
    ix3 = t_mulI(x3); ix2 = t_mulI(x2)
    p3 = t_add(one, ix3); p2 = t_add(one, ix2); m3 = t_sub(one, ix3); m2 = t_sub(one, ix2)
    d1 = t_mulr(t_add(t_sub(t_mul(p3, W2), t_mul(p2, W3)), t), 0.5)
    d0 = t_mulr(t_add(t_sub(t_mul(m3, W2), t_mul(m2, W3)), t), 0.5)
    d2 = t_sub(W3, x3); d3 = t_sub(x2, W2)
    ok &= d0.ok & d1.ok
    x2hi, x3hi, tlo, thi = box_q(B)
    ok &= (x2hi >= 0) & (x3hi >= 0) & (tlo >= 0) & (thi >= 0)
    return dict(roots=roots, d0=d0, d1=d1, d2=d2, d3=d3, one=one), ok


def box_q(B):
    """(x2hi, x3hi, tlo, thi) as leaf v5 box_q."""
    if CHART == 't':
        return B[:, 1], B[:, 1] + B[:, 3], B[:, 2], B[:, 3]
    return B[:, 1], B[:, 3], B[:, 2] - B[:, 1], B[:, 3] - B[:, 0]


def t_lo(T):
    return np.maximum(np.abs(T.C[0]) - (T.al + T.aq + T.e), 0.0)


def t_hi(T):
    return np.abs(T.C[0]) + (T.al + T.aq + T.e)


def cap_tables(F, P, B):
    """masses keyed (nb, nc, ne) and |y| keyed (na, nd, ne) as v5 Cap (float); returns test(mask) -> bool array."""
    A0, B0, C0, D0, E0 = F['roots']
    AD = t_mul(A0, D0)
    x2hi, x3hi, tlo, thi = box_q(B)
    w2hi = np.hypot(np.maximum(np.abs(B[:, 4]), np.abs(B[:, 5])), np.maximum(np.abs(B[:, 6]), np.abs(B[:, 7])))
    w3hi = np.hypot(np.maximum(np.abs(B[:, 8]), np.abs(B[:, 9])), np.maximum(np.abs(B[:, 10]), np.abs(B[:, 11])))
    ms = {}; ys = {}
    def mass(N, D):
        nl = t_lo(N); nh = t_hi(N); dl = t_lo(D); dh = t_hi(D)
        ok = N.ok & D.ok & (dl > 0)
        return nl / np.maximum(dh, 1e-300), nh / np.maximum(dl, 1e-300), ok
    def test(mask):
        na, nb, nc, nd, ne = [(mask >> i) & 1 == 1 for i in range(5)]
        k = (nb, nc, ne)
        if k not in ms:
            NA = comb2(P['C0d2'], nc, P['d2'], True); DA = comb2(P['E0d0'], ne, P['B0d0'], not nb)
            NC = comb2(P['B0d3'], nb, P['d3'], True); DC = comb2(P['E0d1'], ne, P['C0d1'], not nc)
            ms[k] = (mass(NA, DA), mass(NC, DC))
        ky = (na, nd, ne)
        if ky not in ys:
            YN = comb2(E0, ne, AD, not (na ^ nd))
            YD = combn([(F['one'], False), (E0, ne), (A0, not na), (D0, not nd)])
            dl = t_lo(YD)
            ys[ky] = (t_hi(YN) / np.maximum(dl, 1e-300), YN.ok & YD.ok & (dl > 0))
        (m2l, m2h, ok2), (m3l, m3h, ok3) = ms[k]
        yh, oky = ys[ky]
        G = 2 * (2 + m2h + m3h) + m2h * np.maximum(0.0, 2 * x2hi - m3l * tlo) * w2hi + m3h * (2 * x3hi + m2h * thi) * w3hi
        Nn = 1 + 2 * m2l + 2 * m3l + m2l * m3l
        return ok2 & ok3 & oky & (yh * yh * G ** 3 * (1 + 1e-5) <= 64 * Nn ** 3)
    return test


def shared(F):
    A0, B0, C0, D0, E0 = F['roots']; d0 = F['d0']; d1 = F['d1']; d2 = F['d2']; d3 = F['d3']
    P = {}
    P['C0d2'] = t_mul(C0, d2); P['E0d0'] = t_mul(E0, d0); P['B0d0'] = t_mul(B0, d0); P['D0d2'] = t_mul(D0, d2)
    P['E0d1'] = t_mul(E0, d1); P['A0d1'] = t_mul(A0, d1); P['B0d3'] = t_mul(B0, d3); P['C0d1'] = t_mul(C0, d1)
    P['A0d3'] = t_mul(A0, d3); P['D0d0'] = t_mul(D0, d0)
    AE = t_mul(A0, E0); AC = t_mul(A0, C0); BE = t_mul(B0, E0); BD = t_mul(B0, D0); CE = t_mul(C0, E0); DE = t_mul(D0, E0)
    P['AEd1'] = t_mul(AE, d1); P['ACd1'] = t_mul(AC, d1); P['BEd0'] = t_mul(BE, d0)
    P['BDd0'] = t_mul(BD, d0); P['CEd1'] = t_mul(CE, d1); P['DEd0'] = t_mul(DE, d0)
    P['d2'] = d2; P['d3'] = d3
    return P


def comb2(P, nP, Q, nQ):
    a = t_neg(P) if nP else P
    return t_sub(a, Q) if nQ else t_add(a, Q)


def combn(terms):
    acc = t_neg(terms[0][0]) if terms[0][1] else terms[0][0]
    for P, nn in terms[1:]:
        acc = t_sub(acc, P) if nn else t_add(acc, P)
    return acc


def test_identity(F):
    c0 = np.abs(F.C[0])
    return F.ok & (c0 * (1 - SAFE) > F.al + F.aq + F.e + EPS)


def test_phase(N, D):
    n0 = N.C[0]; d0 = D.C[0]
    P0 = n0 * np.conj(d0)
    reR = np.zeros(P0.shape); imR = np.zeros(P0.shape)
    for j in range(4):
        a = N.C[1 + j] * np.conj(d0)
        b = n0 * np.conj(D.C[1 + j])
        if j < 2:
            reR += np.abs(a + np.conj(b)); imR += np.abs(a - np.conj(b))
        else:
            reR += np.abs((a + b).real); imR += np.abs((a + b).imag)
    an0 = np.abs(n0); ad0 = np.abs(d0)
    R = an0 * (D.aq + D.e) + (N.aq + N.e) * ad0 + (N.al + N.aq + N.e) * (D.al + D.aq + D.e)
    sl = SAFE * (np.abs(P0) + reR + imR + R) + EPS
    return N.ok & D.ok & ((P0.real + reR + R + sl < 0) | (P0.imag - imR - R - sl > 0) | (P0.imag + imR + R + sl < 0))


def test_scope(N, D, tlo, x2hi):
    nlo = np.abs(N.C[0]) * (1 - SAFE) - N.al - N.aq - N.e - EPS
    dhi = np.abs(D.C[0]) * (1 + SAFE) + D.al + D.aq + D.e + EPS
    return N.ok & D.ok & (nlo > 0) & (nlo * tlo >= 2 * x2hi * dhi * (1 + SAFE))


def forms(P, mask, code):
    na, nb, nc, nd, ne = [(mask >> i) & 1 == 1 for i in range(5)]
    if code == 0:
        return comb2(P['C0d2'], nc, P['d2'], True), comb2(P['E0d0'], ne, P['B0d0'], not nb)
    if code == 1:
        return comb2(P['D0d2'], nd, P['d2'], True), comb2(P['E0d1'], ne, P['A0d1'], not na)
    if code in (2, 4):
        return comb2(P['B0d3'], nb, P['d3'], True), comb2(P['E0d1'], ne, P['C0d1'], not nc)
    if code in (3, 5):
        return comb2(P['A0d3'], na, P['d3'], True), comb2(P['E0d0'], ne, P['D0d0'], not nd)
    if code == 6:
        return combn([(P['E0d1'], ne), (P['C0d1'], not nc), (P['AEd1'], not (na ^ ne)), (P['ACd1'], na ^ nc),
                      (P['E0d0'], not ne), (P['D0d0'], nd), (P['BEd0'], nb ^ ne), (P['BDd0'], not (nb ^ nd))]), None
    return combn([(P['E0d1'], ne), (P['A0d1'], not na), (P['CEd1'], not (nc ^ ne)), (P['ACd1'], nc ^ na),
                  (P['E0d0'], not ne), (P['B0d0'], nb), (P['DEd0'], nd ^ ne), (P['BDd0'], not (nd ^ nb))]), None


# masks sharing a form: A depends on (nb, nc, ne), B on (na, nd, ne), C on (nb, nc, ne), D on (na, nd, ne)
REPS = {0: (1, 2, 4), 1: (0, 3, 4), 2: (1, 2, 4), 3: (0, 3, 4)}


def _smear(Fq, SM, sel):
    sc_ = np.maximum(np.abs(Fq.C[0]), 1e-300)
    for j in range(4):
        contrib = np.abs(Fq.C[1 + j]).copy()
        for q, m in enumerate(MON):
            if sum(m) == 2 and m[j] > 0:
                contrib = contrib + np.abs(Fq.C[q])
        SM[:, j] = np.where(sel, np.maximum(SM[:, j], contrib / sc_), SM[:, j])


def status(B, want_all=False, smear=None):
    n = B.shape[0]
    F, ok = setup(B)
    P = shared(F)
    x2hi, _x3hi, tlo, _thi = box_q(B)
    pb = np.zeros((n, 32), dtype=np.uint16)
    for code in (0, 1, 2, 3):
        bits = REPS[code]
        done = {}
        for m in range(32):
            key = tuple((m >> b) & 1 for b in bits)
            if key not in done:
                N, D = forms(P, m, code)
                r = test_phase(N, D)
                if code in (2, 3):
                    rs = test_scope(N, D, tlo, x2hi)
                else:
                    rs = None
                done[key] = (r, rs)
            r, rs = done[key]
            pb[:, m] |= (r.astype(np.uint16) << code)
            if rs is not None:
                pb[:, m] |= (rs.astype(np.uint16) << (code + 2))
    for m in range(32):
        need = ok & ((pb[:, m] == 0) | want_all)
        if not need.any():
            continue
        F1, _ = forms(P, m, 6)
        r1 = test_identity(F1)
        pb[:, m] |= (r1.astype(np.uint16) << 6)
        if smear is not None:
            _smear(F1, smear, ok & (pb[:, m] == 0))
        need2 = ok & ((pb[:, m] == 0) | want_all)
        if need2.any():
            F2, _ = forms(P, m, 7)
            r2 = test_identity(F2)
            pb[:, m] |= (r2.astype(np.uint16) << 7)
            if smear is not None:
                _smear(F2, smear, ok & (pb[:, m] == 0))
    capt = None
    for m in range(32):
        need = ok & ((pb[:, m] == 0) | want_all)
        if not need.any():
            continue
        if capt is None:
            capt = cap_tables(F, P, B)
        rc = capt(m)
        pb[:, m] |= (rc.astype(np.uint16) << 8)
    pb[~ok] = 0
    return ok, pb
