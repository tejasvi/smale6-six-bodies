#
#
# Every function mirrors the Lean definition operation by operation (Nat.sub truncates, >> floors, // floors, x // 0 = 0).
import sys
pass
from tra1_mirror import (nsub, ndiv, absN, modub, cb_up, cb_lo2, cb_nz, cb_notNonnegReal, distInf, isqrt_ceil,
                         E3Ops, e3_sc, e3_gen, e3_norm, DTOps, BOT, ev, npow, lean_ex)

# ---------- Pt ----------
PT0 = (0, 0, 0, 0)
def pt_add(a, b):
    rp = a[0] + b[0]; rq = a[1] + b[1]; ip = a[2] + b[2]; iq = a[3] + b[3]
    return (nsub(rp, rq), nsub(rq, rp), nsub(ip, iq), nsub(iq, ip))
def pt_neg(a): return (a[1], a[0], a[3], a[2])
def pt_sub(a, b): return pt_add(a, pt_neg(b))
def pt_conj(a): return (a[0], a[1], a[3], a[2])
def pt_mul(P, a, b):
    ap, aq, bp, bq = a; cp, cq, dp, dq = b
    rp = ap * cp + aq * cq + (bp * dq + bq * dp)
    rq = ap * cq + aq * cp + (bp * dp + bq * dq)
    ip = ap * dp + aq * dq + (bp * cp + bq * cq)
    iq = ap * dq + aq * dp + (bp * cq + bq * cp)
    rp_ = rp >> P; rq_ = rq >> P; ip_ = ip >> P; iq_ = iq >> P
    return (nsub(rp_, rq_), nsub(rq_, rp_), nsub(ip_, iq_), nsub(iq_, ip_))
def pt_mod(a): return modub(a[0], a[1], a[2], a[3])
def pt_inv(P, a):
    x = nsub(a[0], a[1]); x_ = nsub(a[1], a[0]); y = nsub(a[2], a[3]); y_ = nsub(a[3], a[2])
    ax = x + x_; ay = y + y_; X = ax * ax + ay * ay
    S = 1 << (P + P)
    return (ndiv(S * x, X), ndiv(S * x_, X), ndiv(S * y_, X), ndiv(S * y, X))
def pt_ofNat(P, n): return (n << P, 0, 0, 0)
def pt_smul(k, a): return (k * a[0], k * a[1], k * a[2], k * a[3])

def cdivP(P, a): return (a >> P) + 1

def lsAdd(a, b):
    out = []; i = 0
    while i < len(a) and i < len(b): out.append(pt_add(a[i], b[i])); i += 1
    return out + (b[i:] if i >= len(a) else a[i:])
def lsNeg(a): return [pt_neg(x) for x in a]
def lsMul(P, cf, cg, a, b):
    out = []; n = max(len(a), len(b))
    for i in range(n):
        x = a[i] if i < len(a) else PT0
        y = b[i] if i < len(b) else PT0
        out.append(pt_add(pt_mul(P, cf, y), pt_mul(P, cg, x)))
    return out
def lsScale(P, k, a): return [pt_mul(P, k, x) for x in a]
def lsBound(a, ds):
    s = 0
    for x, d in zip(a, ds): s += pt_mod(x) * d
    return s

# ---------- T2 = (c, lx, ly, ls, qxx, qxy, qyy, e); Dev = (dx, dy, ds) ----------
def supL(P, D, f): return cdivP(P, pt_mod(f[1]) * D[0] + pt_mod(f[2]) * D[1])
def supS(P, D, f): return cdivP(P, lsBound(f[3], D[2]))
def supQ(P, D, f):
    dx, dy = D[0], D[1]
    return cdivP(P, cdivP(P, pt_mod(f[4]) * dx) * dx + cdivP(P, pt_mod(f[5]) * dx) * dy + cdivP(P, pt_mod(f[6]) * dy) * dy)
def rnd(P, D):
    dx, dy, ds = D
    return 2 + (cdivP(P, 4 * (dx + dy + sum(ds))) + cdivP(P, cdivP(P, 6 * dx) * dx + cdivP(P, 8 * dx) * dy + cdivP(P, 6 * dy) * dy))

def t2_add(f, g):
    return (pt_add(f[0], g[0]), pt_add(f[1], g[1]), pt_add(f[2], g[2]), lsAdd(f[3], g[3]), pt_add(f[4], g[4]), pt_add(f[5], g[5]),
            pt_add(f[6], g[6]), f[7] + g[7])
def t2_neg(f): return (pt_neg(f[0]), pt_neg(f[1]), pt_neg(f[2]), lsNeg(f[3]), pt_neg(f[4]), pt_neg(f[5]), pt_neg(f[6]), f[7])
def t2_sub(f, g): return t2_add(f, t2_neg(g))
def t2_cst(P, b, n):
    v = n << P
    c = (0, v, 0, 0) if b else (v, 0, 0, 0)
    return (c, PT0, PT0, [], PT0, PT0, PT0, 0)
def t2_mul(P, D, f, g):
    m = lambda u, v: pt_mul(P, u, v)
    aL = supL(P, D, f); aS = supS(P, D, f); aQ = supQ(P, D, f)
    bL = supL(P, D, g); bS = supS(P, D, g); bQ = supQ(P, D, g)
    dropped = (aL * bS + aS * bL) + (aS * bS + (aL + aS) * bQ) + (aQ * (bL + bS) + aQ * bQ)
    supf = (pt_mod(f[0]) + aL) + (aS + aQ) + f[7]
    supg = (pt_mod(g[0]) + bL) + (bS + bQ)
    c = m(f[0], g[0])
    lx = pt_add(m(f[0], g[1]), m(g[0], f[1])); ly = pt_add(m(f[0], g[2]), m(g[0], f[2]))
    ls = lsMul(P, f[0], g[0], f[3], g[3])
    qxx = pt_add(pt_add(m(f[0], g[4]), m(g[0], f[4])), m(f[1], g[1]))
    qxy = pt_add(pt_add(m(f[0], g[5]), m(g[0], f[5])), pt_add(m(f[1], g[2]), m(f[2], g[1])))
    qyy = pt_add(pt_add(m(f[0], g[6]), m(g[0], f[6])), m(f[2], g[2]))
    e = cdivP(P, dropped + supf * g[7] + supg * f[7]) + rnd(P, D)
    return (c, lx, ly, ls, qxx, qxy, qyy, e)
def t2_toCB(P, D, f):
    c = f[0]
    return (c[0], c[1], c[2], c[3], (supL(P, D, f) + supS(P, D, f)) + (supQ(P, D, f) + f[7]))

class T2Ops:
    def __init__(s, P, D): s.P = P; s.D = D
    def add(s, f, g): return t2_add(f, g)
    def sub(s, f, g): return t2_sub(f, g)
    def mul(s, f, g): return t2_mul(s.P, s.D, f, g)
    def neg(s, f): return t2_neg(f)
    def cst(s, b, n): return t2_cst(s.P, b, n)

def t2_invCand(P, g):
    m = lambda u, v: pt_mul(P, u, v)
    ic = pt_inv(P, g[0]); ic2 = m(ic, ic); ic3 = m(ic2, ic)
    return (ic, pt_neg(m(g[1], ic2)), pt_neg(m(g[2], ic2)), lsNeg(lsScale(P, ic2, g[3])),
            pt_sub(m(m(g[1], g[1]), ic3), m(g[4], ic2)),
            pt_sub(m(m(pt_smul(2, g[1]), g[2]), ic3), m(g[5], ic2)),
            pt_sub(m(m(g[2], g[2]), ic3), m(g[6], ic2)), 0)
def t2_inv(P, D, g):
    u = t2_invCand(P, g)
    dm = t2_sub(t2_cst(P, False, 1), t2_mul(P, D, g, u))
    d = cb_up(t2_toCB(P, D, dm))
    one = 1 << P
    if not (d < one): return None
    return u[:7] + (ndiv(cb_up(t2_toCB(P, D, u)) * d, nsub(one, d)) + 1,)

def t2_ofPt(c): return (c, PT0, PT0, [], PT0, PT0, PT0, 0)
T2ZERO = t2_ofPt(PT0)
def t2_slot(P, k): return (PT0, PT0, PT0, [PT0] * k + [pt_ofNat(P, 1)], PT0, PT0, PT0, 0)
def t2_withSlot(P, k, f): return t2_add(f, t2_slot(P, k))
def t2_conjData(f): return (pt_conj(f[0]), pt_conj(f[1]), pt_conj(f[2]), [pt_conj(x) for x in f[3]], pt_conj(f[4]), pt_conj(f[5]),
                            pt_conj(f[6]), f[7])
def t2_node(c, lx, ly, qxx, qxy, qyy): return (c, lx, ly, [], qxx, qxy, qyy, 0)
def nodeBeq(f, g): return f[0] == g[0] and f[1] == g[1] and f[2] == g[2] and f[4] == g[4] and f[5] == g[5] and f[6] == g[6]

def cbrtCand(P, rho, u0):
    m = lambda u, v: pt_mul(P, u, v)
    u2 = m(u0, u0)
    k1 = pt_inv(P, pt_smul(3, u2))
    k2 = m(m(k1, k1), pt_inv(P, u0))
    return (u0, m(rho[1], k1), m(rho[2], k1), lsScale(P, k1, rho[3]),
            pt_sub(m(rho[4], k1), m(m(rho[1], rho[1]), k2)),
            pt_sub(m(rho[5], k1), m(m(pt_smul(2, rho[1]), rho[2]), k2)),
            pt_sub(m(rho[6], k1), m(m(rho[2], rho[2]), k2)), 0)

# ---------- moving-node Weierstrass ----------
def wInnerM(P, D, nk, nomk, nodes, oms, k):
    Dp = 1 << (P + P); sg = 0; sep = True; dis = True
    for idx, (c, o) in enumerate(zip(nodes, oms)):
        if idx == k: continue
        b = t2_toCB(P, D, t2_sub(nk, c))
        d2 = cb_lo2(b)
        di = nsub(distInf(nk[0], c[0]), b[4])
        Dp = (Dp * d2) >> (P + P)
        sg = sg + ndiv(o << P, nsub(di, nomk)) + 1
        sep = sep and (nomk < di); dis = dis and (0 < d2)
    return Dp, sg, sep, dis

def wcheckM(P, D, T, nodes, vals, oms, rads, verbose=False):
    Tlo2 = cb_lo2(T)
    if not (0 < Tlo2): return False
    n = len(nodes)
    if not (len(vals) == n and len(oms) == n and len(rads) == n): return False
    for k in range(n):
        ok = oms[k]; rk = rads[k]; nomk = n * ok
        Dp, sg, sep, dis = wInnerM(P, D, nodes[k], nomk, nodes, oms, k)
        vu = cb_up(vals[k]); one = 1 << P
        a = dis and ((vu * vu) << (4 * P)) <= ok * ok * Tlo2 * Dp
        b = (nomk <= rk) or (sep and sg < one and (ok << P) <= rk * nsub(one, sg))
        if not (a and b):
            if verbose: print('wcheckM fail k', k, 'dis', dis, 'a', a, 'b', b, file=sys.stderr)
            return False
    return True

def wclaimsM(P, D, T, nodes, vals):
    Tlo2 = cb_lo2(T); n = len(nodes); oms = []
    for k in range(n):
        Dp, _, _, _ = wInnerM(P, D, nodes[k], 0, nodes, [0] * n, k)
        vu = cb_up(vals[k])
        num = (vu * vu) << (4 * P); den = Tlo2 * Dp
        if den == 0: return None, None
        om = isqrt_ceil(-(-num // den)) if num > 0 else 0
        while om * om * den < num: om += 1
        oms.append(om)
    rads = []
    for k in range(n):
        nomk = n * oms[k]
        Dp, sg, sep, dis = wInnerM(P, D, nodes[k], nomk, nodes, oms, k)
        one = 1 << P
        rk = min(-(-(oms[k] << P) // (one - sg)), nomk) if (sep and sg < one) else nomk
        rads.append(rk)
    return oms, rads

# ---------- driver ----------
def mainEnv(p, t2, t3): return [t2, t3, p['r2'], p['r3'], p['z2'], p['z3'], p['w']]

def branches(P, D, om, rho, u0):
    o = T2Ops(P, D)
    u = cbrtCand(P, rho, u0)
    res = cb_up(t2_toCB(P, D, o.sub(rho, o.mul(u, o.mul(u, u)))))
    lo = cb_lo2(t2_toCB(P, D, u))
    if not (0 < lo): return None
    r0 = ndiv(res << (P + P), lo) + 1
    rr = r0 + cdivP(P, om['eps'] * cb_up(t2_toCB(P, D, u)))
    return rr, [t2_withSlot(P, 2, u), t2_withSlot(P, 3, o.mul(t2_ofPt(om['w1']), u)), t2_withSlot(P, 4, o.mul(t2_ofPt(om['w2']), u))]

def nodeVal(P, X, om, ra, p, dx, dy, nc):
    D0 = (dx, dy, [ra, 0, 0, 0, 0])
    rho = ev(T2Ops(P, D0), mainEnv(p, nc['node'], T2ZERO), T2ZERO, X['rho'])
    br = branches(P, D0, om, rho, nc['u0'])
    if br is None: return None
    rr, bs = br
    D = (dx, dy, [ra, 0, rr, rr, rr])
    o = T2Ops(P, D)
    vs = [ev(o, mainEnv(p, nc['node'], b), T2ZERO, X['main']) for b in bs]
    return t2_toCB(P, D, o.mul(o.mul(vs[0], vs[1]), vs[2]))

def vdOK(P, X, D, p, t2, t3, vd):
    o = T2Ops(P, D)
    if vd == 'main': return cb_nz(t2_toCB(P, D, ev(o, mainEnv(p, t2, t3), T2ZERO, X['main'])))
    if vd == 'check': return cb_nz(t2_toCB(P, D, ev(o, mainEnv(p, t2, t3), T2ZERO, X['check'])))
    if vd in ('phi', 'en'):
        num, den = (X['phiN'], X['phiD']) if vd == 'phi' else (X['enN'], X['enD'])
        iv = t2_inv(P, D, ev(o, mainEnv(p, t2, t3), T2ZERO, den))
        if iv is None: return False
        return cb_notNonnegReal(t2_toCB(P, D, o.mul(ev(o, mainEnv(p, t2, t3), T2ZERO, num), iv)))
    raise ValueError(vd)

VD_ORDER = ('main', 'check', 'phi', 'en')
def discBranches(P, X, om, ra, rt, p, dx, dy, nc):
    D0 = (dx, dy, [ra, rt, 0, 0, 0])
    t2 = t2_withSlot(P, 1, nc['node'])
    rho = ev(T2Ops(P, D0), mainEnv(p, t2, T2ZERO), T2ZERO, X['rho'])
    br = branches(P, D0, om, rho, nc['u0'])
    if br is None: return None
    rr, bs = br
    D = (dx, dy, [ra, rt, rr, rr, rr])
    return D, t2, bs

def discOK(P, X, om, ra, rt, p, dx, dy, nc):
    r = discBranches(P, X, om, ra, rt, p, dx, dy, nc)
    if r is None: return False
    D, t2, bs = r
    if len(nc['vds']) != 3: return False
    return all(vdOK(P, X, D, p, t2, b, v) for b, v in zip(bs, nc['vds']))

def chooseVerdicts(P, X, om, ra, rt, p, dx, dy, nc):
    r = discBranches(P, X, om, ra, rt, p, dx, dy, nc)
    if r is None: return None
    D, t2, bs = r
    out = []
    for b in bs:
        ch = None
        for v in VD_ORDER:
            if vdOK(P, X, D, p, t2, b, v): ch = v; break
        out.append(ch)
    return out

def a2Prm(P, sg2, sg3, r2, r3, dx, dy, an, ra):
    D = (dx, dy, [ra, 0, 0, 0, 0])
    o = T2Ops(P, D)
    a2 = t2_withSlot(P, 0, an)
    iv = t2_inv(P, D, o.add(a2, r2))
    if iv is None: return None
    a3 = o.neg(o.mul(r3, o.mul(a2, iv)))
    z2 = o.mul(a2, a2); z2 = o.neg(z2) if sg2 else z2
    z3 = o.mul(a3, a3); z3 = o.neg(z3) if sg3 else z3
    w = t2_inv(P, D, o.mul(r3, z3))
    if w is None: return None
    return {'r2': r2, 'r3': r3, 'z2': z2, 'z3': z3, 'w': w}

def topDT(P, X, D, p):
    o = T2Ops(P, D); od = DTOps(o)
    one = o.cst(False, 1)
    envD = [(1, one), BOT, (0, p['r2']), (0, p['r3']), (0, p['z2']), (0, p['z3']), (0, p['w'])]
    rhoD = ev(od, envD, BOT, X['rho'])
    oe = E3Ops(od, rhoD)
    envE = [e3_sc(od, x) for x in envD]; envE[1] = e3_gen(od)
    return e3_norm(od, rhoD, ev(oe, envE, e3_sc(od, BOT), X['main']))

def boxR(P, b):
    r2 = (b['c2'], b['ax2'], b['ay2'], [], PT0, PT0, PT0, 0)
    r3 = (b['c3'], b['ax3'], b['ay3'], [], PT0, PT0, PT0, 0)
    return r2, r3
