#!/usr/bin/env python3
"""emit_lb_v11.py (= v10, an error in one certificate leaves that one open) (= v9 with at most TCAP seconds a certificate) (v9 = v8, SUF may be <round>x) (v8 = v7 with room for the rounding in tq) (v7 = v6 with maker11's leaves 13 and 14 at label 1, tree ZLK.treeD where one is used) (v6 = v5; writes the modules at once in the form with the cheap head, conv3_v1.py, names _s<n>) (v5 = v4 with maker11's generous bounds in the mass-ratio leaf) (v4 = v3; the data are refreshed (tq, nw) also where only their radii spoil a test that holds without them; the full test of both lifts is tried on every box; deep boxes take the axis with the best children) (v3 = v2; the approximate root of the data is fitted at the points of the box inside the range of s of the cell, and the twin of the full test uses exactly this polynomial on every sub-box, as Lean does; one module a text) (v2 = v1 with tq: the polynomials of the certificate, degree 5, written anew on a sub-box in its own coordinates, degree 3; Lean ZLK.LeafB2) OUTDIR PKG CELLFILE PER CERT.lean.. (maker03, 2026-12-24; input 3, light cells): KILLS OF CERTIFICATES OF THE LIGHT CHART BY ONE TREE FOR BOTH LIFTS (Lean ZLK.LeafB1: ZLK.treeJ; small kit K3, TMDEG = 3)
Certificates, cell line and float models as in emit_lc_v7.py (maker11; taken over by exec).  Leaves: em (outside the cell by rho2, rho3, a2), es (the same or s), ra (the mass ratio is not real: both lifts), rp / rm (not positive / not negative: one lift, the other by
maker11's full test), fu (both by the full test); nodes: th (degree 5 -> 3), nw (one Newton step on the sub-box, its result as polynomials in the coordinates of this sub-box, read by everything below), nd (halves).
Env: WANT (file with lines "text prefix ..": only these certificates), LKR (folder with lc, fc), TMDEG=3, RAT (1.06; RATF 1.15 and radii times INFR 1.3 for the full test), DMX (18), MAXL (240), MAXP (900), PC (cost of a piece, 15 s), SUF, NWM (margin on the errors of a Newton step, 1.5)."""
import sys, os
ARGV0 = sys.argv[:]; assert os.environ.get('TMDEG') == '3'; os.environ.setdefault('DMX', '18'); os.environ.setdefault('MAXL', '240'); os.environ.setdefault('MAXP', '900'); os.environ.setdefault('PC', '15')
src7 = open(os.environ['LKR'] + '/lc/emit_lc_v7.py').read(); exec(src7[:src7.index("if __name__ == '__main__':")])
assert N == 20
# maker11's leaves 13 and 14 (emit_lc_v20.py: int3, rule3, fullm word for word; Lean E1FLC.LeafT5, LeafT6, here in the joint tree ZLK.LeafD1)
MUY = [13]; RATM = float(os.environ.get('RATM', '1.3'))
D20 = 1 << 20; LYI = [(i_, -k_) for i_, k_ in L3M]
def int3(lo, hi, k3, k5, rm, mp, m, tt, e):
    """the integer tests of Lean E1FLC.numY3 (numC, numA, numB)"""
    F_ = 10000 * ((m - D20) * (2 * m * m + 5 * m * D20 + 2 * D20 * D20)); Z_ = m * (D20 + m)
    if not (m > 0 and 2 * e * 25981 * Z_ <= F_ and 2 * e * 25980 * Z_ <= F_): return False
    G_ = D20 * D20 + m * D20 + m * m; P64 = 1 << 64
    if not m ** 6 * k3 ** 2 * k5 ** 6 * (D20 * P64 + hi * k5 + tt * P64) ** 2 * (P64 * mp * D20) ** 6 < ((P64 * mp + lo * D20) * tt + lo * D20 * D20) ** 6 * G_ ** 3 * D20 ** 8 * (D20 * P64) ** 2: return False
    return (tt ** 3 * (8 * D20 + tt) ** 2) ** 2 * G_ ** 3 * (rm * mp ** 3) ** 2 < (64 * D20 ** 5) ** 2 * D20 ** 14
def rule3(F, ql, y, m):
    """the rule with a threshold: (k3, k5, rm, mp, mm, mg, ep) or None, and the margin (logarithm)"""
    yi, mi = flatK(F, LYI, ql), flatK(F, [(i_, k_) for i_, k_ in Lmu], ql)
    if yi is None or mi is None or yi[3] > 30 or mi[3] > 30: return None, -9.
    a, b = math.cos(y[0]), abs(math.sin(y[0])); e = y[1] * 1.03 + .003; num = a + abs(a) * e * e / 2 + b * e; dl, dh = b * (1 - e * e / 2) - abs(a) * e, b + abs(a) * e
    if e >= .98 or (num >= 0 and dl <= 0): return None, -9.
    K = num / dl if num >= 0 else num / dh; K += abs(K) * .004 + .002; c = K * (2.5981 if K >= 0 else 2.598)
    if K > 3000: return None, -9.
    f = lambda x: x + .5 - 1 / x - 1 / (x + 1); lo, hi = 1e-7, 1e7
    for _ in range(120): x = math.sqrt(lo * hi); lo, hi = (x, hi) if f(x) < c else (lo, x)
    rho = hi * 1.002; G = 1 + rho + rho * rho; B = [x_ / S64 for x_ in CBX]; Mlo, Mhi = 1 + B[0] + B[2], 1 + B[1] + B[3]; best = (-9., None)
    for w in (.3, .1, .05, .03):
        ly, lm, lyi, lmi = y[3] + w, m[3] + w / 2, yi[3] + w, mi[3] + w / 2; mu, ml = math.exp(lm), math.exp(-lmi)
        la = lambda T: 6 * math.log((1 + Mlo * ml) * T + Mlo * ml) + 3 * math.log(G) - 6 * math.log(rho) - 2 * ly - 6 * lm - 2 * math.log(1 + Mhi * mu + T)
        lb = lambda T: -(6 * math.log(T) + 4 * math.log(1 + T / 8) + 3 * math.log(G) + 2 * lyi + 6 * lmi)
        lo, hi = 1e-5, 1e5
        for _ in range(80): x = math.sqrt(lo * hi); lo, hi = (x, hi) if la(x) < lb(x) else (lo, x)
        v = min(la(hi), lb(hi)); best = max(best, (v, None), key=lambda z: z[0])
        if v > .02:
            U = lambda z: int(math.exp(z) * D20) + 2; p = (U(ly), U(lm), U(lyi), U(lmi), int(rho * D20) + 1, int(hi * D20) + 1, math.ceil(K * D20))
            L_, H_ = 2 ** 64 + CBX[0] + CBX[2], 2 ** 64 + CBX[1] + CBX[3]
            if int3(L_, H_, *p): return p, v
    return None, best[0]
def fullm(lf, st, g, q1):
    """label 1 by the sharp size rule (E1FLC.killed1_of_massZ): y = E^3 / (m5^2 m1^3) not real and |y| (1 + M |m1/m5|) < M^3, or Re y <= 0, |Im y| <= sg |y|, 100 sg^3 |y| (1 + M |m1/m5|) < 519 M^3; the labels w by sizes or maker07's windows: (par, thr, ratio, axis, lists)"""
    QS, R, regs, F1 = st; n0, n1, O = lf.P['n0'], lf.P['n1'], lf.P['outs']; regs = list(regs); ksteps(R, lf.P['steps'][n0 + n1:], regs); F = FK([regs[j] for j in O], QS); no = (None, None, 0., None, None)
    if not F.ok: return no
    ql = klog(q1); y, m = flatK(F, L3M, ql), flatK(F, [(i, -k) for i, k in Lmu], ql)
    if y is None or m is None or y[3] > 30 or m[3] > 30: return no
    x = pnreal(y[0], y[1])
    if x < RATM: return None, None, x / RATM, y[2], None
    B = [x_ / S64 for x_ in CBX]; Mlo, Mhi = 1 + B[0] + B[2], 1 + B[1] + B[3]; U = lambda v, e: int(math.exp(v + e) * 2 ** 20) + 2; lhs = lambda yn, mn: yn / 2 ** 20 * (1 + Mhi * mn / 2 ** 20); rp = None; best = 0.
    for e in (.7, .3, .1, .05):
        yn, mn = U(y[3], e), U(m[3], e); best = Mlo ** 3 / lhs(yn, mn)
        if best > 1.0001: rp, sg = 0, 0; break
    if rp is None:
        a, b_ = math.cos(y[0]), abs(math.sin(y[0])); et = y[1] * 1.02 + .002
        if a < 0 and et < .98 and b_ * et * 1.02 <= -a * (1 - et * et / 2):
            for e in (.7, .3, .1, .05):
                yn, mn = U(y[3], e), U(m[3], e); s_ = (-a * et + b_) * (1 + e / 4) + 1e-4; best = 5.19 * Mlo ** 3 / (s_ ** 3 * lhs(yn, mn))
                if best > 1.0001: rp, sg = 1, int(s_ * 2 ** 20) + 2; break
    p3 = None
    if rp is None:
        p3, v3 = rule3(F, ql, y, m)
        if p3 is None: return None, None, min(.9, max(max(best, 0.) ** (1 / 3) * .9, .9 * math.exp(min(v3, 0.) / 6))), y[2], None
    S = {j: (F.size(Lw1(*WLAB[j])), F.size(Lw2(*WLAB[j]))) for j in range(2, 6)}; ok = [j for j in S if choose(lf.sl64, *S[j])]; ch = None; W = [[] for _ in range(6)]
    while ok:
        ch = choose(lf.sl64, max(S[j][0] for j in ok), max(S[j][1] for j in ok))
        if ch: break
        ok.remove(max(ok, key=lambda j: max(S[j])))
    for j in range(2, 6):
        if j in ok: continue
        w, o = winlab(F, lf, ql, j, RW) if ql else (None, None)
        if w is None or w[0] != 0 or getattr(o, 'gz', False): return None, None, .5, F.prod([(i, -k) for i, k in Lw2(*WLAB[j])])[1], None
        W[j] = [rnd(t) for t in w[1:]]
    b = dict(NOT); MUY[0] = 14 if p3 else 13
    if p3: b.update(k3=p3[0], k5=p3[1], rm=p3[2], mp=p3[3], mm=p3[4], mg=p3[5], ep=p3[6])
    else: b.update(k3=yn, k5=mn, rp=rp, rm=sg)
    return b, (ch[0] if ok else thr(lf.sl64, -20.)[0]), x, None, W
M3 = [(a, b, c) for a in range(4) for b in range(4 - a) for c in range(4 - a - b)]; L3 = [IX[m] for m in M3]; B71 = 1 << 71; NWM = float(os.environ.get('NWM', '1.5'))
def h3(ax, sg):
    A_ = np.zeros((N, N))
    for m, i in IX.items():
        n = m[ax]
        for j in range(n + 1): k = list(m); k[ax] = j; A_[IX[tuple(k)], i] += math.comb(n, j) * (sg * .5) ** (n - j) * .5 ** j
    return A_
LO3 = np.array([I6[m] for m in M3]); HI3 = np.array([i for m, i in I6.items() if sum(m) > 3])
HI6 = np.array([i for m, i in I6.items() if sum(m) > 5])
H3 = {(a, s): h3(a, s) for a in range(3) for s in (-1, 1)}
def packN(v):
    assert all(abs(x) < B71 for x in v), 'digit too large'; return sum((int(x) + B71) << (72 * j) for j, x in enumerate(v))
C_EM, C_ES, C_RA, C_FU, C_NW, C_TH, C_TQ = .1, .7, .2, 1.1, 2.3, .15, 2.5; TQ = os.environ.get('TQ', '1') == '1'; ONEQ = ('nw', 'th', 'tq'); C_1 = dict(nw=C_NW, th=C_TH, tq=C_TQ)
def cost_(t): k = t[0]; return {'em': C_EM, 'es': C_ES, 'ra': C_RA, 'rp': C_RA + C_FU, 'rm': C_RA + C_FU, 'fu': 2 * C_FU}.get(k) if k != 'nd' and k not in ONEQ else cost_(t[2]) + cost_(t[3]) if k == 'nd' else C_1[k] + cost_(t[2])
def leaves_(t): k = t[0]; return collections.Counter([k]) if k != 'nd' and k not in ONEQ else leaves_(t[2]) + leaves_(t[3]) if k == 'nd' else collections.Counter([k]) + leaves_(t[2])
def kZ(C, r): return [KM(C[i], r[i][0], r[i][1]) for i in range(7)]
def cu(x): return x * (x * x)
def massK(kd, a, p, z2, z3, z4, z5, z6):
    """twin of ZLK.massT, operation by operation"""
    o = kone(1.); P2 = p * p; K1 = o + P2; K2 = o - P2; A_ = a * a; KK = K2 * K2; KA = A_ * (K1 * K1); M1 = (A_ - o) * KK; M2 = KA - KK; T2 = P2 * A_; T4 = T2 + T2; T4 = T4 + T4; A4 = A_ + A_; A4 = A4 + A4; p3 = p * P2; a3 = a * A_; uc, vc, wc = cu(z4), cu(z5), cu(z6); k, sg = NMK[kd]
    if k == 'A': return ((cu(z2) * (p3 * p3)) * (T4 * wc + p3 * (M1 * uc)) - M2 * vc) * K2, a3 * (cu((p3 * z2) * K2) + cu(K1 * z3))
    if k == 'B': return (M1 * uc + (cu(z3) * (p3 * p3)) * (T4 * wc - p3 * (M2 * vc))) * K2, a3 * (cu(z2 * K2) + cu(K1 * (p3 * z3)))
    if k == 'C': return ((T4 * wc + M1 * uc) - p3 * (M2 * vc)) * K2, (p3 * a3) * (cu((kone(float(sg)) + P2 * z2) * K2) + cu(K1 * z3))
    if k == 'D2': return ((T4 * wc + p3 * (M1 * uc)) - M2 * vc) * K2, (p3 * a3) * (cu(z2 * K2) + cu(K1 * (kone(float(sg)) + P2 * z3)))
    if sg > 0: return (A4 * wc + (P2 * P2) * (M1 * uc - M2 * vc)) * K2, ((P2 * P2) * a3) * (cu(z2 * K2) + cu(K1 * (z2 + P2 * z3)))
    g = (z2 + z2) - K1 * z3; X = z2 * K2; h = P2 * g; Y = X * (X + h); return (A4 * wc + (P2 * P2) * (M1 * uc - M2 * vc)) * K2, -(((p3 * p3) * a3) * (g * ((Y + (Y + Y)) + h * h)))
def pmod(box): return klin(box[0][0], box[1][0], 0) + klin(box[0][1], box[1][1], 1).mI()
def Wk(kd, Z, box): n, d = massK(kd, Z[0], pmod(box), Z[2], Z[3], Z[4], Z[5], Z[6]); return n * KM(d.c.conj(), d.er, d.ei)
def sgn_(c0, rest, e): return abs(c0) / max(rest + e, 1e-300)      # > 1 : the sign is that of the constant term on the whole box
def wtest(W):
    """(ratio for Im, ratio for Re, sign of Re)"""
    re, im = W.c.real, W.c.imag; return sgn_(im[0], float(np.abs(im[1:]).sum()), W.ei), sgn_(re[0], float(np.abs(re[1:]).sum()), W.er), 1 if re[0] > 0 else -1
def outB(Z, box):
    B = CBX; r3 = reK(Z[1])
    if outr(r3.c.real, r3.er, B[2], B[3]) or outr(Z[0].c.real, Z[0].er, B[6], B[7]) or outr(Z[0].c.imag, Z[0].ei, B[8], B[9]): return True
    r2 = klin(box[0][2], box[1][2], 2) * r3; return outr(r2.c.real, r2.er, B[0], B[1])
def ten(kd, Z, box):
    """the ten models of lift p and the model of q from the seven (text of lmodels after its Newton steps)"""
    pc, h = box; p = klin(pc[0], h[0], 0) + klin(pc[1], h[1], 1).mI(); nu = klin(pc[2], h[2], 2); p2 = p * p; K1 = kone(1.) + p2; K2 = kone(1.) - p2; i2 = K2.inv(); W = kscale(Z[0] * K1, .5); I = W.inv(); B = -((Z[0] * K1) * i2)
    r3 = reK(Z[1]); Am = Z[0] * (r3 * (nu * K2 - K1)); t = reK(((Am + K2) * (K2 - Am).inv()).mI()); S = kone((S0_ + S1_) / 2); S.er = (S1_ - S0_) / 2
    for _ in range(3): S = reK(rcubK(S, t))
    q = p * I; k = NMK[kd][0]; w2 = W * W; w3 = w2 * W
    y2 = Z[0] * Z[2]; y2 = w3 * y2 if k == 'A' else w2 * y2 if k == 'C' else y2
    y3 = B * Z[3]; y3 = w3 * y3 if k == 'B' else w2 * y3 if k == 'D2' else w2 * (Z[0] * y3) if k == 'D1' else y3
    y4 = w3 * (Z[2] * Z[4]) if k == 'A' else Z[4] * I if k == 'C' else Z[4]; y5 = w3 * (Z[3] * Z[5]) if k == 'B' else Z[5] * I if k == 'D2' else Z[5]
    y6 = w2 * (Z[2] * Z[6]) if k == 'A' else w2 * (Z[3] * Z[6]) if k == 'B' else Z[6] * I * I if k == 'D1' else Z[6] * I
    return reK(nu * r3), r3, S, [Z[0], q * q, y2, y3, y4, y5, y6], q
RATF, INFR = float(os.environ.get('RATF', '1.3')), float(os.environ.get('INFR', '1.4')); AXD = int(os.environ.get('AXD', '4')); TCAP = float(os.environ.get('TCAP', '25'))      # seconds a certificate: tasks with many hard ones had run into the time limit of the queue and came back empty
LASTX = [0.]
def fullZ(kd, T10, lift, aw):
    global RAT
    old = RAT; RAT = RATF; LASTX[0] = 0.
    try: return fullZ_(kd, T10, lift, aw)
    finally: RAT = old
def fullZ_(kd, T10, lift, aw):
    """maker11's test of one lift (text of leafN after the models): (data, None) or (None, polynomial for the cut)"""
    r2, r3, sm, Y0, q = T10; k, sg = NMK[kd]; Y = list(Y0)
    if lift < 0: Y[4], Y[5], Y[6] = -Y[4], -Y[5], -Y[6]
    g = Y[1]; F = LeafM(k, sg, r2, r3, sm); s2_ = sm * sm; x_ = (kone(1.) + s2_) * (kone(1.) + kscale(s2_, W3)) * s2_.inv(); A_ = kroot(x_, aw); F.A2 = [A_, KM(A_.c.conj(), A_.er, A_.ei)]; st = F.first(Y, q); QS = int(st[0] * S64) + 1; mt = list(thr(F.sl64, -20.)[0])
    def dat(md, par, th, mu, x, w=None): return dict(QS=QS, md=md, par=par, thr=list(th), ops=(), mu=mu, ratio=min(x, 9.), w=w)
    m = F.mass(st, q * g, g); ax = m[2] if m else None; bx = m[1] if m else 0.
    LASTX[0] = max(LASTX[0], bx)
    if m and m[1] >= RAT: return dat(1, NOT, mt, 0, m[1]) if m[0] == 0 else dat(0, NOT, mt, m[0], m[1]), None
    try: b, th, x, c, W = fullw(F, st, g, q)
    except Bad: return None, ax
    LASTX[0] = max(LASTX[0], x)
    if x >= RAT: return dat(0, b, th, 0, x, W), None
    if c is not None and x == .01: return None, c
    if c is not None and x >= bx: ax, bx = c, x
    if USEM:
        try: b, th, x, c, W = fullm(F, st, g, q)
        except Bad: b, x, c = None, 0., None
        LASTX[0] = max(LASTX[0], x)
        if b is not None and x >= RAT: return dat(0, b, th, MUY[0], x, W), None
        if c is not None and x > bx: ax, bx = c, x
    b, th, x, c = full9(F, st, g)
    LASTX[0] = max(LASTX[0], x)
    if x >= RAT: return dat(0, b, th, 9, x), None
    if c is not None and x > bx: ax = c
    return None, ax
MSS = np.array([[m[a] / max(sum(m), 1) for m in MON] for a in range(3)]) if 'MON' in globals() else None
if MSS is None:
    from tm_v2 import MON
    MSS = np.array([[m[a] / max(sum(m), 1) for m in MON] for a in range(3)])
def axw(c): w = MSS @ np.abs(c); w = w - MSS[:, 0] * abs(c[0]); return w
VP = np.array([[1. * a ** m[0] * b ** m[1] * c ** m[2] for m in MON] for a in (-1, 0, 1) for b in (-1, 0, 1) for c in (-1, 0, 1)])
def half(C, box, ax, sg): c2, h2 = list(box[0]), list(box[1]); h2[ax] /= 2; c2[ax] += sg * h2[ax]; return C @ H3[ax, sg].T, (c2, h2)
_g9 = np.cos((np.arange(9) + .5) * math.pi / 9); _PG = np.array([(a, b, c) for a in _g9 for b in _g9 for c in _g9]); _VG = np.array([[a ** m[0] * b ** m[1] * c ** m[2] for m in MON] for a, b, c in _PG])
def rootc(kd, C, box):
    """coefficients (degree 3, coordinates of the box) of an approximate root of (1 + s^2)(1 + s^2 om) / s^2: least squares at 729 points, those with s near the range of the cell with full weight, the others with s cut to that range and weight 1/1000; it is checked at every leaf (rootA)"""
    z0, z1 = _VG @ C[0], (_VG @ C[1]).real; pc, h = box; U = _PG; p = pc[0] + h[0] * U[:, 0] + 1j * (pc[1] + h[1] * U[:, 1]); nu = pc[2] + h[2] * U[:, 2]; K1, K2 = 1 + p * p, 1 - p * p
    with np.errstate(all='ignore'): Ex = -z0 * z1 * (nu * K2 - K1) / K2; t = (-1j * (Ex - 1) / (Ex + 1)).real; sv = np.cbrt(t)
    sv = np.where(np.isfinite(sv), sv, S0_); w_ = .6 * (S1_ - S0_); ins = (sv > S0_ - w_) & (sv < S1_ + w_); w = np.where(ins, 1., 1e-3); s2 = np.clip(sv, S0_ - w_, S1_ + w_) ** 2; y = np.sqrt((1 + s2) * (1 + s2 * W3) / s2); q, *_ = np.linalg.lstsq(_VG * w[:, None], y * w, rcond=1e-10); return q.astype(complex)
def rootp3(kd, C, r, box, q=None):
    q = rootc(kd, C, box) if q is None else q; f = lambda im: [(m, int(round((q[i].imag if im else q[i].real) * S64))) for m, i in IX.items()]; return f(0), f(1)
class Search:
    def __init__(s, kd, r5): s.kd = kd; s.r5 = r5; s.tried = 0; s.leaves = 0; s.why = collections.Counter(); s.t0 = time.time()
    def wtree(s, C, r, box, kk, budget):
        """only by em and ra: tree or None"""
        Z = kZ(C, r)
        if outB(Z, box): return ('em',), C_EM
        W = Wk(s.kd, Z, box); a, _, _ = wtest(W)
        if a >= RAT: return ('ra',), C_RA
        if budget < 2.2 * C_RA: return None
        v = VP @ W.c
        if (v.imag > 0).any() and (v.imag < 0).any(): return None
        ax = pick(axw(W.c), kk); t = []; c = 0.
        for sg in (-1, 1):
            C2, b2 = half(C, box, ax, sg); q = s.wtree(C2, r, b2, up(kk, ax), budget - c - (C_RA if sg < 0 else 0.))
            if q is None: return None
            t.append(q[0]); c += q[1]
            if c > budget: return None
        return ('nd', ax, t[0], t[1]), c
    def score(s, C, r, box, aw):
        """best ratio of the leaf tests on a box; >= 1: closed"""
        try: Z = kZ(C, r)
        except Bad: return 0.
        if outB(Z, box): return 9.
        try: a, b, sg = wtest(Wk(s.kd, Z, box))
        except Bad: return 0.
        if a >= RAT: return 9.
        try: T10 = ten(s.kd, kZ(C, r * INFR), box)
        except Bad: return .9 * min(a, 1.)
        if empty(T10[0], T10[1], T10[2], T10[3][0]): return 9.
        x = min(a / RAT, .999)
        try:
            if b >= RAT: o, _ = fullZ(s.kd, T10, sg, aw); x = 9. if o else max(x, min(LASTX[0] / RATF, .999))
            else:
                o, _ = fullZ(s.kd, T10, 1, aw); x1 = 9. if o else min(LASTX[0] / RATF, .999); o, _ = fullZ(s.kd, T10, -1, aw); x2 = 9. if o else min(LASTX[0] / RATF, .999); x = max(x, min(x1, x2))
        except Bad: pass
        return x
    def go(s, C, r, box, kk, kr, dep, fresh, C5, aw, tqd=False):
        s.tried += 1
        if s.tried > MAXP or s.leaves > MAXL: s.why['limit'] += 1; return None
        if time.time() - s.t0 > TCAP: s.why['time'] += 1; return None
        Z = kZ(C, r); lf = lambda *t: (setattr(s, 'leaves', s.leaves + 1), t)[1]
        if outB(Z, box): return lf('em')
        W = Wk(s.kd, Z, box); a, b, sg = wtest(W)
        if a >= RAT: return lf('ra')
        v = VP @ W.c; cross = (v.imag > 0).any() and (v.imag < 0).any()
        if not cross:
            q = s.wtree(C, r, box, kk, 6 * C_RA)
            if q: s.leaves += sum(leaves_(q[0]).values()); return q[0]
        T10 = cp = None
        try: T10 = ten(s.kd, kZ(C, r * INFR), box)      # the full test with larger radii than the kernel's
        except Bad: s.why['ten'] += 1
        if T10 is not None:
            if empty(T10[0], T10[1], T10[2], T10[3][0]): return lf('es')
            try:
                if b >= RAT:
                    o, cp = fullZ(s.kd, T10, sg, aw)          # Re W > 0: lift m dead, lift p by the full test
                    if o: return lf('rm' if sg > 0 else 'rp', o)
                else:
                    o, cp = fullZ(s.kd, T10, 1, aw)
                    if o:
                        o2, cp = fullZ(s.kd, T10, -1, aw)
                        if o2: return lf('fu', o, o2)
            except Bad: s.why['full'] += 1
        e = W.er + W.ei; sp = float(np.abs(W.c[1:]).sum()); need = e > .25 * sp or T10 is None or e > .06 * abs(W.c[0])
        if not need and not fresh and s.score(C, r * 0, box, aw) >= 1: need = True      # only the radii of the data stand in the way
        if TQ and need and not tqd and dep:
            rn = [int((s.r5[i] + max(float(np.abs(C5[i, HI3].real).sum()), float(np.abs(C5[i, HI3].imag).sum()))) * S64 * 1.000001) + 60000 for i in range(7)]      # 60000: the digits come out of double arithmetic (up to 12,000 units off, measured then); 64 had been too little for small radii of kind D1
            if sum(rn) < .5 * sum(max(x) for x in r) * S64:
                D = [[int(round(x * S64)) for x in C5[i, LO3].real] + [int(round(x * S64)) for x in C5[i, LO3].imag] for i in range(7)]; C1 = np.zeros((7, N), complex)
                for i in range(7): C1[i, L3] = np.array(D[i][:20], float) / S64 + 1j * np.array(D[i][20:], float) / S64
                if all(abs(x) < B71 for d in D for x in d):
                    s.tried -= 1; t = s.go(C1, np.array([[x / S64, x / S64] for x in rn]), box, kk, (0, 0, 0), dep, False, C5, aw, True); return None if t is None else ('tq', [(packN(D[i][:20]), packN(D[i][20:]), rn[i]) for i in range(7)], t)
        # a Newton step where the radius counts
        if not fresh and need:
            try:
                N1 = newton1(s.kd, Z, box); D = [[int(round(x * S64)) for x in n.c.real[L3]] + [int(round(x * S64)) for x in n.c.imag[L3]] for n in N1]; R = [int(max(n.er, n.ei) * NWM * S64) + 64 for n in N1]
                if sum(R) < .6 * sum(max(x) for x in r) * S64 and all(abs(x) < B71 for d in D for x in d):
                    C1 = np.zeros((7, N), complex)
                    for i in range(7): C1[i, L3] = np.array(D[i][:20], float) / S64 + 1j * np.array(D[i][20:], float) / S64
                    r1 = np.array([[x / S64, x / S64] for x in R]); s.tried -= 1; t = s.go(C1, r1, box, kk, (0, 0, 0), dep, True, C5, aw, True)
                    return None if t is None else ('nw', [(packN(D[i][:20]), packN(D[i][20:]), R[i]) for i in range(7)], t)
                s.why['small'] += 1
            except Bad: s.why['newton'] += 1
        if dep >= DMX: s.why['depth'] += 1; return None
        w = axw(W.c) if (b < RAT or cp is None) else None; ax = pick(w, kk) if w is not None else axis3(cp, kk, C); t = []
        if dep >= AXD:
            v_ = []
            for a_ in range(3):
                if kk[a_] >= 12: continue
                z_ = []
                for sg_ in (-1, 1): C2, b2 = half(C, box, a_, sg_); z_.append(s.score(C2, r, b2, aw @ H3[a_, sg_].T))
                v_.append((sum(1 for z in z_ if z >= 1), min(z_) + .3 * max(z_), a_))
            if v_ and (max(v_)[0] > 0 or max(v_)[1] > 1.05 * min(v_)[1]): ax = max(v_)[2]
        for sg_ in (-1, 1):
            C2, b2 = half(C, box, ax, sg_); q = s.go(C2, r, b2, up(kk, ax), up(kr, ax), dep + 1, False, C5 @ HM[ax, sg_].T, aw @ H3[ax, sg_].T)
            if q is None: return None
            t.append(q)
        return ('nd', ax, t[0], t[1])
def up(k, a): k = list(k); k[a] += 1; return tuple(k)
def pick(w, kk): w = [w[a] if kk[a] < 12 else -1. for a in range(3)]; return int(np.argmax(w))
def axis3(c, kk, C):
    w = [0., 0., 0.]
    for m, i in IX.items():
        n = sum(m)
        for a in range(3):
            if n and m[a]: w[a] += abs(c[i].imag) * m[a] / n
    return pick(w, kk) if max(w) > 1e-6 else pick(axw(np.abs(C[1:]).sum(0)), kk)
def txY(Q): return '[%s]' % ', '.join('(0x%x, 0x%x, %d)' % q for q in Q)
def text(t, nm, qs):
    """Lean text of a tree; the polynomials of the steps as definitions qs"""
    k = t[0]
    if k in ('em', 'es', 'ra'): return '.' + k
    if k in ('rp', 'rm'): return '.%s %s' % (k, swt(t[1]))
    if k == 'fu': return '.fu %s %s' % (swt(t[1]), swt(t[2]))
    if k == 'nd': return '.nd %d (%s) (%s)' % (t[1], text(t[2], nm, qs), text(t[3], nm, qs))
    n = len(qs); qs.append(t[1]); return '.%s %s_q%d (%s)' % (k, nm, n, text(t[2], nm, qs))
def pieces(t, c, lk):
    """Lean lines of the tree of certificate c in pieces of at most PC seconds: definitions, kernel lines, the tree itself c_t and its proof term"""
    B, n = [], collections.Counter(); hd = '%s_d %s %s_pd cb' % (c, lk, c)
    def Q_(Q): i = n['q']; n['q'] += 1; B.append('def %s_q%d : YL := %s' % (c, i, txY(Q))); return '%s_q%d' % (c, i)
    def tx(t):
        k = t[0]
        if k in ('em', 'es', 'ra'): return '.' + k
        if k in ('rp', 'rm'): return '.%s %s' % (k, swt(t[1]))
        if k == 'fu': return '.fu %s %s' % (swt(t[1]), swt(t[2]))
        if k == 'nd': return '.nd %d (%s) (%s)' % (t[1], tx(t[2]), tx(t[3]))
        return '.%s %s (%s)' % (k, Q_(t[1]), tx(t[2]))
    def ck(st): i = n['g']; n['g'] += 1; B.append('fchk %s_g%d : %s' % (c, i, st)); return '%s_g%d' % (c, i)
    def go(t, s, r, o):
        if cost_(t) <= PC:
            i = n['t']; n['t'] += 1; x = tx(t); B.append('def %s_t%d : TC := %s' % (c, i, x)); return '%s_t%d' % (c, i), ck('goC %s %s_t%d %s %s %s' % (hd, c, i, s, r, o))
        k = t[0]
        if k == 'nd': a, p = go(t[2], '(S3.L %s %d)' % (s, t[1]), '(S3.L %s %d)' % (r, t[1]), o); b, q = go(t[3], '(S3.R %s %d)' % (s, t[1]), '(S3.R %s %d)' % (r, t[1]), o); return '(.nd %d %s %s)' % (t[1], a, b), '(goC_nd %s %s)' % (p, q)
        Q = Q_(t[1])
        if k == 'th': p = ck('thinB %s_pd %s' % (c, Q)); a, q = go(t[2], s, s, '(some %s)' % Q); return '(.th %s %s)' % (Q, a), '(goC_th %s %s)' % (p, q)
        if k == 'tq': p0 = ck('S3.ok %s' % s); p = ck('tqB %s_pd %s %s' % (c, s, Q)); a, q = go(t[2], s, 'S3.root', '(some %s)' % Q); return '(.tq %s %s)' % (Q, a), '(goC_tq %s %s %s)' % (p0, p, q)
        p = ck('stB %s %s_pd %s %s %s %s' % (lk, c, Q, s, r, o)); a, q = go(t[2], s, 'S3.root', '(some %s)' % Q); return '(.nw %s %s)' % (Q, a), '(goC_nw %s %s)' % (p, q)
    a, p = go(t, 'S3.root', 'S3.root', 'none'); return B + ['def %s_t : TC := %s' % (c, a), 'kjoin %s_j : treeC %s_d %s %s_pd cb %s_t := treeC_of %s_h (show goC %s %s_t S3.root S3.root none = true from %s)' % (c, c, lk, c, c, c, hd, c, p)]
def certL(q, E):
    """search for one certificate: (tree or None, Search)"""
    D = []
    for a, b, rr in E:
        da, db = dict(a), dict(b); f = lambda d: [int(d.get(m, 0)) for m in M3]; hi = lambda d: sum(abs(int(v)) for m, v in d.items() if tuple(m) not in IX); D.append((f(da), f(db), int(rr) + max(hi(da), hi(db)) + 1))
    C = np.zeros((7, N), complex)
    for i, (a, b, _) in enumerate(D): C[i, L3] = np.array(a, float) / S64 + 1j * np.array(b, float) / S64
    r = np.array([[x[2] / S64] * 2 for x in D]); box = ([int(x) / S64 for x in q['pc']], [int(x) / S64 for x in q['h']]); s = Search(q['kd'], [int(x[2]) / S64 for x in E]); C5 = np.zeros((7, len(M6)), complex)
    for i, (a, b, _) in enumerate(E):
        for m, v in dict(a).items(): C5[i, I6[tuple(m)]] += int(v) / S64
        for m, v in dict(b).items(): C5[i, I6[tuple(m)]] += 1j * int(v) / S64
    s.r5 = [s.r5[i] + max(float(np.abs(C5[i, HI6].real).sum()), float(np.abs(C5[i, HI6].imag).sum())) for i in range(7)]; C5[:, HI6] = 0.      # KGT.shP: the terms of degree 6 are bounded over the whole box, they do not shrink
    s.aw = rootc(q['kd'], C, box); t = s.go(C, r, box, (0, 0, 0), (0, 0, 0), 0, False, C5, s.aw); return (None if t is None else ('th', [(packN(a), packN(b), x) for a, b, x in D], t)), s, C, r, box
if __name__ == '__main__':
    t0 = time.time(); LEFT, keep, CNT, CO = [], [], collections.Counter(), 0.
    WANT = None
    if os.environ.get('WANT'): FN = {os.path.basename(f)[:-5] for f in FILES}; WANT = {(x[0], x[1]) for x in (l.split() for l in open(os.environ['WANT'])) if x and x[0] in FN}
    for f in FILES:
        for q in certs(f):
            if WANT is not None and (os.path.basename(f)[:-5], q['c']) not in WANT: continue
            P = polysL(q); E = [G1.entry(P[j], int(q['rR'][j]), int(q['rI'][j])) for j in range(7)]; t1 = time.time()
            try: t, s, C, r, box = certL(q, E)
            except Exception as ex: t, s = None, None          # v11: any error in one certificate leaves only that one open (a real compared with a complex number in the windows' code took whole tasks with it, 12-24)
            if t is None: LEFT.append((q['mod'], q['c'], q['root'], q['kd'], 'b', 'tried %d leaves %d' % (s.tried, s.leaves) if s else 'digits', ' '.join('%s:%d' % x for x in s.why.items()) if s else '', '%.1f' % (time.time() - t1))); continue
            keep.append((q, E, C, r, box, t, cost_(t), s.aw)); CO += cost_(t); CNT += leaves_(t)
    nm = os.path.basename(FILES[0])[:-5]; print(nm, 'certificates', len(keep), 'left', len(LEFT), 'cost %.1f' % CO, dict(CNT), 'secs %.0f' % (time.time() - t0), flush=True)
    os.makedirs(LOUT + '/' + LPK, exist_ok=True); open('%s/%s.left.tsv' % (LOUT, nm), 'w').write(''.join('\t'.join(map(str, x)) + '\n' for x in LEFT))
    G = []
    for x in keep:
        if G and G[-1][0][0]['mod'] == x[0]['mod'] and sum(y[6] for y in G[-1]) + x[6] <= LPER: G[-1].append(x)
        else: G.append([x])
    cn = collections.Counter()
    for x in LEFT: pass
    for n, grp in enumerate(G):
        tn_ = grp[0][0]['mod'].split('.')[-1]; NM_ = '%s_%s%d' % (tn_, os.environ.get('SUF', 'k'), cn[tn_]); cn[tn_] += 1; B, info = [], []; z = lambda v: str(v) if v >= 0 else '(%d)' % v; th = list(thr(SLO, -20.)[0])
        for q, E, C, r, box, t, co, aw in grp:
            c = q['c']; lk = LK[q['kd']]; wr, wi = rootp3(q['kd'], C, r, box, aw)
            B += ['/-- certificate %s.%s, solution %d, kind %s -/' % (q['mod'], c, q['root'], q['kd']), 'def %s_pd : PD := ⟨%s, unpY [%s]⟩' % (c, ', '.join(z(int(v)) for ab in zip(q['pc'], q['h']) for v in ab), ', '.join('(%s, %s, %d)' % (pack(e[0], 96), pack(e[1], 96), e[2]) for e in E)),
                  'def %s_d : QX := d%s (unp 160 mon6 %s) (unp 160 mon6 %s)' % (c, q['kd'], pack(wr, 160), pack(wi, 160)), 'fchk %s_h : Z3.E1FLC.headLC %s_d %s_pd' % (c, c, c)] + pieces(t, c, lk) + ['']
            info.append(dict(tree='C3', mod=q['mod'], c=c, root=q['root'], kind=q['kd'], p=True, m=True, leaves=dict(leaves_(t)), cost=round(co, 2), sz=th, Y=[[pack(e[0], 96), pack(e[1], 96), e[2]] for e in E]))
        X = ['import ZLK.FastB2', '', 'set_option autoImplicit false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', '', '/-! # %s.%s (maker03, emit_lb_v11.py, 2026-12-24): kills of certificates of the light chart gcp (%s ..), both lifts in one tree, ZLK.treeC -/' % (LPK, NM_, grp[0][0]['mod']), '', 'noncomputable section', '', 'namespace %s.%s' % (LPK, NM_), 'open ZLK E1FLC CSL1 ZQK R0SC.Box MixTM5 KGT KGS', '', '/-- the cell %s: ranges of rho2, rho3, s, re a2, im a2 -/' % CNM, 'def cb : CB := ⟨%s⟩' % ', '.join(str(x) if x >= 0 else '(%d)' % x for x in CBX), 'kchk cz : szB cb.sl %d %d %d %d %d' % tuple(th), '']
        import re; sys.path.insert(0, os.environ['LKR'] + '/lc'); from conv3_v1 import conv      # the form with the cheap head at once: names _s<n> (first pass, SUF=p), _sq<n>, _su<n> ..
        K_ = re.sub(r'_([a-z]|[a-z0-9]+x)(\d+)$', lambda m: '_s%s%s' % ('' if m.group(1) == 'p' else m.group(1), m.group(2)), NM_); T_ = '\n'.join(X + B + ['end %s.%s' % (LPK, NM_), '', 'end', '']); i_ = T_.index('/-- certificate GCPL.'); e_ = T_.rindex('\nend %s.' % LPK)
        P_ = ['/-- certificate GCPL.' + y for y in T_[i_:e_].split('/-- certificate GCPL.')[1:]]; assert len(P_) == len(info); o_ = [conv(b, x) for b, x in zip(P_, info)]; h_ = T_[:i_].replace('%s.%s' % (LPK, NM_), '%s.%s' % (LPK, K_)).replace('import ZLK.FastB2\n', 'import ZLK.FastB2\nimport ZLK.HeadB3\n')
        # a certificate whose tree holds a leaf 13 or 14 stands on ZLK.treeD (ZLK.LeafD1, killC_ofD) instead of ZLK.treeC
        def dform(u, x):
            if not re.search(r"\], 1[34]⟩", u): return u, x
            return u.replace('treeC_of ', 'treeD_of ').replace('treeC ', 'treeD ').replace('goC_', 'goD_').replace('goC ', 'goD '), dict(x, tree='D3')
        o_ = [dform(*y) for y in o_]
        if any(x['tree'] == 'D3' for _, x in o_): h_ = h_.replace('import ZLK.FastB2\n', 'import ZLK.FastD1\n').replace('ZLK.treeC -/', 'ZLK.treeC, ZLK.treeD -/')
        open('%s/%s/%s.lean' % (LOUT, LPK, K_), 'w').write(h_ + ''.join(u.rstrip('\n') + '\n\n' for u, _ in o_) + 'end %s.%s\n\nend\n' % (LPK, K_)); json.dump([x for _, x in o_], open('%s/%s/%s.json' % (LOUT, LPK, K_), 'w'))
