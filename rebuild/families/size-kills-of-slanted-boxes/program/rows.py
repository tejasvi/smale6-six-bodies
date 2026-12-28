import gch_rows_v2 as GR
_prog = {}
def rows_tn(kind, sg, a_, b_, CR, CI):
    k = (kind, sg, a_, b_, CR, CI)
    if k in _prog: return _prog[k]
    G = GR.PG(); X_, Y_, q_ = [G.var(i) for i in range(3)]; s = q_ * 64; U_ = X_ * a_ - Y_ * b_ + q_ * CR; V_ = X_ * b_ + Y_ * a_ + q_ * CI; a, r2, r3 = [G.var(3 + i) for i in range(3)]; u = [G.var(6 + i) for i in range(5)]; p, pb = U_ + V_.I(), U_ - V_.I(); it = (s ** 3).I(); cp, cm = 1 + it, 1 - it
    p2, pb2 = p ** 2, pb ** 2; L, M, Lb, Mb = 1 + p2, 1 - p2, 1 + pb2, 1 - pb2; L2, M2, a2 = L ** 2, M ** 2, a ** 2; Lb2, Mb2 = Lb ** 2, Mb ** 2; L4, M4, a4 = L2 ** 2, M2 ** 2, a2 ** 2; La = L * a; La2 = La ** 2; p3 = p2 * p; p6 = p3 ** 2
    R = [a * (cp * M - cm * (r2 * L)) + M * (cm * r3), L2 + r2 * M2 + r3 * La2, (Lb2 + r2 * Mb2) * (cm * Mb - cp * (r2 * Lb)) ** 2 + r3 ** 3 * (cp * (Mb * Lb)) ** 2]
    r3_ = lambda d12, e2: d12 ** 2 * ((a2 - 1) * (e2 - a2)) - a2 * e2
    r4_ = lambda d13, Mf2: d13 ** 2 * ((La2 - M2) * (Mf2 - La2)) - La2 * Mf2
    if kind == 'A':
        E, f, D12, d13, D23 = u; E2, f2 = E ** 2, f ** 2; Mf2 = M2 * f2; e2 = p6 * E2
        R += [L2 * (r3 * a2 + (p6 * p3) * (E2 * E)) + r2 * (Mf2 * f), D12 ** 2 * ((a2 - 1) * (e2 - a2)) - a2 * E2, r4_(d13, Mf2), 4 * (D23 ** 2 * (Mf2 - L2 * e2)) - L2 * (E2 * Mf2),
              d13 ** 3 * (E2 * (L4 * a4 - M2 * Mf2)) - D23 ** 3 * (a4 * (L4 * e2 - M2 * Mf2)) + p3 * (D12 ** 3 * (M2 * Mf2 * (e2 - a4)))]
    elif kind == 'B':
        e, F, d12, D13, D23 = u; e2, F2 = e ** 2, F ** 2; MF2 = M2 * F2; Mf2 = p6 * MF2
        R += [L2 * (r3 * a2 + e2 * e) + r2 * ((p6 * p3) * (MF2 * F)), r3_(d12, e2), D13 ** 2 * ((La2 - M2) * (Mf2 - La2)) - La2 * MF2, 4 * (D23 ** 2 * (Mf2 - L2 * e2)) - L2 * (e2 * MF2),
              d12 ** 3 * (M2 * MF2 * (e2 - a4)) - D23 ** 3 * (a4 * (L4 * e2 - M2 * Mf2)) + p3 * (D13 ** 3 * (e2 * (L4 * a4 - M2 * Mf2)))]
    elif kind == 'C':
        h, f, D12, d13, D23 = u; ph = p2 * h; e = a * sg + ph; m = h * (a * (2 * sg) + ph); e2, f2 = e ** 2, f ** 2; Mf2 = M2 * f2
        R += [L2 * (r3 * a2 + e2 * e) + r2 * (Mf2 * f), D12 ** 2 * ((a2 - 1) * m) - a2 * e2, r4_(d13, Mf2), 4 * (D23 ** 2 * (Mf2 - L2 * e2)) - L2 * (e2 * Mf2),
              D12 ** 3 * (M2 * Mf2 * (e2 - a4)) - D23 ** 3 * (a4 * (L4 * e2 - M2 * Mf2)) + p3 * (d13 ** 3 * (e2 * (L4 * a4 - M2 * Mf2)))]
    elif kind == 'D2':
        e, h, d12, D13, D23 = u; ph = p2 * h; F = La * sg + ph; m = h * (La * (2 * sg) + ph); e2, F2 = e ** 2, F ** 2
        R += [M * (L2 * (r3 * a2 + e2 * e)) + r2 * (F2 * F), r3_(d12, e2), D13 ** 2 * ((La2 - M2) * m) - La2 * F2, 4 * (D23 ** 2 * (F2 - L2 * e2)) - L2 * (e2 * F2),
              D13 ** 3 * (e2 * (L4 * a4 - M2 * F2)) - D23 ** 3 * (a4 * (L4 * e2 - M2 * F2)) + p3 * (d12 ** 3 * (M2 * F2 * (e2 - a4)))]
    else:
        e, h, d12, d13, D23 = u; ph = p2 * h; Le = L * e; F = Le * sg + ph; m = h * (Le * (2 * sg) + ph); e2, F2 = e ** 2, F ** 2
        R += [M * (L2 * (r3 * a2 + e2 * e)) + r2 * (F2 * F), r3_(d12, e2), r4_(d13, F2), 4 * (D23 ** 2 * m) - L2 * (e2 * F2),
              p2 ** 2 * (d13 ** 3 * (e2 * (L4 * a4 - M2 * F2)) + d12 ** 3 * (M2 * F2 * (e2 - a4))) - D23 ** 3 * (a4 * (4 * (L2 * e2) - M2 * m))]
    _prog[k] = ([tuple(t) for t in G.pr], [r.i for r in R]); return _prog[k]
def rows_bn(kind, sg, u1, u2, v1, v2, w1, w2, A_, B_, C_):
    k = (kind, sg, u1, u2, v1, v2, w1, w2, A_, B_, C_)
    if k in _prog: return _prog[k]
    G = GR.PG(); X_, Y_, q_ = [G.var(i) for i in range(3)]; s = q_ * 64; X_ = X_ + (Y_ * Y_) * A_ + (Y_ * q_) * B_ + (q_ * q_) * C_; U_ = X_ * u1 + Y_ * v1 + q_ * w1; V_ = X_ * u2 + Y_ * v2 + q_ * w2; a, r2, r3 = [G.var(3 + i) for i in range(3)]; u = [G.var(6 + i) for i in range(5)]; p, pb = U_ + V_.I(), U_ - V_.I(); it = (s ** 3).I(); cp, cm = 1 + it, 1 - it
    p2, pb2 = p ** 2, pb ** 2; L, M, Lb, Mb = 1 + p2, 1 - p2, 1 + pb2, 1 - pb2; L2, M2, a2 = L ** 2, M ** 2, a ** 2; Lb2, Mb2 = Lb ** 2, Mb ** 2; L4, M4, a4 = L2 ** 2, M2 ** 2, a2 ** 2; La = L * a; La2 = La ** 2; p3 = p2 * p; p6 = p3 ** 2
    R = [a * (cp * M - cm * (r2 * L)) + M * (cm * r3), L2 + r2 * M2 + r3 * La2, (Lb2 + r2 * Mb2) * (cm * Mb - cp * (r2 * Lb)) ** 2 + r3 ** 3 * (cp * (Mb * Lb)) ** 2]
    r3_ = lambda d12, e2: d12 ** 2 * ((a2 - 1) * (e2 - a2)) - a2 * e2
    r4_ = lambda d13, Mf2: d13 ** 2 * ((La2 - M2) * (Mf2 - La2)) - La2 * Mf2
    if kind == 'A':
        E, f, D12, d13, D23 = u; E2, f2 = E ** 2, f ** 2; Mf2 = M2 * f2; e2 = p6 * E2
        R += [L2 * (r3 * a2 + (p6 * p3) * (E2 * E)) + r2 * (Mf2 * f), D12 ** 2 * ((a2 - 1) * (e2 - a2)) - a2 * E2, r4_(d13, Mf2), 4 * (D23 ** 2 * (Mf2 - L2 * e2)) - L2 * (E2 * Mf2),
              d13 ** 3 * (E2 * (L4 * a4 - M2 * Mf2)) - D23 ** 3 * (a4 * (L4 * e2 - M2 * Mf2)) + p3 * (D12 ** 3 * (M2 * Mf2 * (e2 - a4)))]
    elif kind == 'B':
        e, F, d12, D13, D23 = u; e2, F2 = e ** 2, F ** 2; MF2 = M2 * F2; Mf2 = p6 * MF2
        R += [L2 * (r3 * a2 + e2 * e) + r2 * ((p6 * p3) * (MF2 * F)), r3_(d12, e2), D13 ** 2 * ((La2 - M2) * (Mf2 - La2)) - La2 * MF2, 4 * (D23 ** 2 * (Mf2 - L2 * e2)) - L2 * (e2 * MF2),
              d12 ** 3 * (M2 * MF2 * (e2 - a4)) - D23 ** 3 * (a4 * (L4 * e2 - M2 * Mf2)) + p3 * (D13 ** 3 * (e2 * (L4 * a4 - M2 * Mf2)))]
    elif kind == 'C':
        h, f, D12, d13, D23 = u; ph = p2 * h; e = a * sg + ph; m = h * (a * (2 * sg) + ph); e2, f2 = e ** 2, f ** 2; Mf2 = M2 * f2
        R += [L2 * (r3 * a2 + e2 * e) + r2 * (Mf2 * f), D12 ** 2 * ((a2 - 1) * m) - a2 * e2, r4_(d13, Mf2), 4 * (D23 ** 2 * (Mf2 - L2 * e2)) - L2 * (e2 * Mf2),
              D12 ** 3 * (M2 * Mf2 * (e2 - a4)) - D23 ** 3 * (a4 * (L4 * e2 - M2 * Mf2)) + p3 * (d13 ** 3 * (e2 * (L4 * a4 - M2 * Mf2)))]
    elif kind == 'D2':
        e, h, d12, D13, D23 = u; ph = p2 * h; F = La * sg + ph; m = h * (La * (2 * sg) + ph); e2, F2 = e ** 2, F ** 2
        R += [M * (L2 * (r3 * a2 + e2 * e)) + r2 * (F2 * F), r3_(d12, e2), D13 ** 2 * ((La2 - M2) * m) - La2 * F2, 4 * (D23 ** 2 * (F2 - L2 * e2)) - L2 * (e2 * F2),
              D13 ** 3 * (e2 * (L4 * a4 - M2 * F2)) - D23 ** 3 * (a4 * (L4 * e2 - M2 * F2)) + p3 * (d12 ** 3 * (M2 * F2 * (e2 - a4)))]
    else:
        e, h, d12, d13, D23 = u; ph = p2 * h; Le = L * e; F = Le * sg + ph; m = h * (Le * (2 * sg) + ph); e2, F2 = e ** 2, F ** 2
        R += [M * (L2 * (r3 * a2 + e2 * e)) + r2 * (F2 * F), r3_(d12, e2), r4_(d13, F2), 4 * (D23 ** 2 * m) - L2 * (e2 * F2),
              p2 ** 2 * (d13 ** 3 * (e2 * (L4 * a4 - M2 * F2)) + d12 ** 3 * (M2 * F2 * (e2 - a4))) - D23 ** 3 * (a4 * (4 * (L2 * e2) - M2 * m))]
    _prog[k] = ([tuple(t) for t in G.pr], [r.i for r in R]); return _prog[k]
