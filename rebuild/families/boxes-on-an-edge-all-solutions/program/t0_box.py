"""t0_box.py XC HX TAUC HTAU SIGN OUTDIR NAME PACKAGE: the 16 Lean files of one box at the edge t = 0 of Case 1 (theorem box_ok : BoxCovered1 C1Chart.XT ..).
For each of the 120 solutions: a tube over the box (krawrun: exactly one solution lies in it), and a test by sign or argument that excludes it as a true point, or (realU) that it is a real one; the same whole numbers as in the Lean files."""
import os, sys
ARGS = sys.argv[1:]
XCs, HXs, TAUCs, HTAUs, SIGs, OUTD, NAME, PKG = ARGS
KDL = [3, 4, 6]; PER = 10      # degrees of the tests: the first one that is enough for a solution
sys.argv = ["t0_families.py", XCs, HXs, TAUCs, HTAUs, SIGs]
import t0_families as T0
EK = T0.EK; mp = T0.mp; TK = EK.TK; V = EK.V
from tra1_mirror import cb_up, cb_nz, cb_imNz, cb_reNeg, cb_notNonnegReal
P, K, ONE = EK.P, EK.K, EK.ONE
fx, add, sub, neg = EK.fx, EK.add, EK.sub, EK.neg
XC, HX, TAUC, HTAU, SIGT = T0.XC, T0.HX, T0.TAUC, T0.HTAU, T0.SIGT
SLACK = 1 << 44
TK0 = TK.TK0
h = fx(HX)
ratio = HTAU / HX; k2 = int(mp.nint(mp.log(ratio, 2)))
assert mp.mpf(2) ** k2 == ratio and k2 >= 0, "HTAU / HX is not 2^k, k >= 0"
for q in (XC, HX, TAUC): assert mp.mpf(fx(q)) / EK.TWO_P == q, "not dyadic"
D = (h, h, [])
CK = EK.Ctx(D, K); KD = KDL[0]; CD = EK.Ctx(D, KD); SD = None
one = TK.tk_cst(P, False, 1)

def conv(f):
    """python coordinates (tau = TAUC + 2^k Y) -> Lean coordinates (t = SIGT TAUC + 2^k Y'): Y' = SIGT Y"""
    if SIGT > 0: return f
    return ([[EK.TK.pt_conj(EK.TK.pt_conj(a)) if j % 2 == 0 else (a[1], a[0], a[3], a[2]) for j, a in enumerate(row)] for row in f[0]], f[1], f[2])
def trunc(f, n): return (f[0][:n + 1], [], 0)
def up(C, f): return cb_up(C.cb(f))

# ---------------- base in the coordinates of the Lean files (t with its sign) ----------------
bx, bt, bii, bom, bom2 = V(0), V(1), V(2), V(3), V(4)
biden, biS, bix, bimx, biDp, biDm = (V(i) for i in range(5, 11))
bt2 = bt * bt; bt3 = bt2 * bt; bx2 = bx * bx; bx3 = bx2 * bx
bmu2 = -(bx * (1 + bt3)) * biden
bmu3h = (1 + bx3) * biden
BASE_STEPS = [('inv', 1 - bx3 * bt3), ('inv', 1 + bmu2 + bt2 * bmu3h), ('inv', bx), ('inv', bmu2 * bx2),
              ('inv', bx2 * (bx2 * bx2 - bmu2)), ('inv', bx2 * (-(bx2 * bx2) - bmu2))]
BASE_EX = [bx, bt, bt, -bx2, bmu2, bmu3h, biS, bmu2 * biS, bmu3h * biS, bix, bimx, biDp, biDm, bii, bom, bom2]
def base():
    xT = add(EK.cst(XC), ([[(0, 0, 0, 0)], [(ONE, 0, 0, 0), (0, 0, 0, 0)]], [], 0))
    tT = add(EK.cst(SIGT * TAUC), ([[(0, 0, 0, 0)], [(0, 0, 0, 0), (1 << (P + k2), 0, 0, 0)]], [], 0))
    env = [xT, tT, EK.TKI, TK0, TK0]; cands = []
    for kind, R in BASE_STEPS:
        Rv = EK.ev_tk(R.t, env, CK); c = EK.inv_cand(CK, Rv); y = EK.cert_step(CK, kind, Rv, c)
        assert y is not None, "base step"
        cands.append(c); env.append(y)
    raw = [EK.ev_tk(e.t, env, CK) for e in BASE_EX]
    bT = [(f[0], f[1], f[2] + SLACK) for f in raw]
    return cands, bT
BC, BTL = base()
def bfam(fam): return BTL if fam.startswith("FU") else BTL[:13] + [TK0, TK0, TK0]

# ---------------- the expressions for the charts BV / BVD in the shape of the Lean files ----------------
z, x, t, A2, mu2, mu3h, w1, w2, w3h, ix, imx, iDp, iDm = (V(i) for i in (0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13))
x2, x3, x4, t2, t3, t4 = x ** 2, x ** 3, x ** 4, t ** 2, t ** 3, t ** 4
E1 = EK.E(('c', False, 1))
def sgT(m, e): return -e if m else e
def T12T(s, v): return (E1 + x2) * (x2 * s ** 2 + v ** 2)
def T13T(v): return (E1 + t2) * (E1 + t2 * v ** 2)
def T23T(s): return -((E1 - x2 * t2) * (E1 - x2 * t2 * s ** 2))
def EwT(s, v, a, b, c):
    return s * (v ** 3 * a ** 3 - t3 * c ** 3) * (x4 * s ** 2 - v ** 2) - x * t3 * (v ** 3 * b ** 3 - s ** 3 * x3 * c ** 3) * (E1 - t4 * v ** 2)
def vDT(m, sD): return sgT(m, x2 * sD)
def progBV():
    s = V(17)
    return dict(steps=[('cbrt', (z ** 3 - mu3h) * imx), ('rsqrt', T12T(s, z)), ('rsqrt', T13T(z)), ('rsqrt', T23T(s))],
                F=EwT(s, z, V(18), V(19), V(20)),
                sv=[(s, 0), (z, 0), (V(18), 0), (V(19), 0), (V(20), 0), (x4 * s ** 2 - z ** 2, 0), (E1 - t4 * z ** 2, 0), (E1 - x4 * s ** 2 * t4, 0)])
def DGT(m, zz, s, sD, v, iw):
    return (zz * x2 * (sgT(m, E1) - mu2 * (s ** 2 + s * sD + sD ** 2) * iw)) * (sgT(m, x2 * s) + v)
def progBVD(m):
    s, sD, iw, it3 = V(17), V(21), V(22), V(23)
    zz = (s - sD) * it3
    return dict(steps=progBV()['steps'] + [('cbrt', mu3h * (iDm if m else iDp)), ('inv', z ** 2 + z * vDT(m, sD) + vDT(m, sD) ** 2), ('inv', t3),
                       ('rsqrt', T12T(sD, vDT(m, sD))), ('inv', s * V(18) + sD * V(24))],
                F=EwT(s, z, V(18), V(19), V(20)),
                sv=[(s, 0), (z, 0), (V(18), 0), (V(19), 0), (V(20), 0), (DGT(m, zz, s, sD, z, iw), 3), (E1 - t4 * z ** 2, 0), (E1 - x4 * s ** 2 * t4, 0)])
SVN = ['s', 'v', 'u12', 'u13h', 'u23h', 'D12', 'D13', 'D23']
def prog(fam, cons):
    """python program (numerics) and the Lean-shape program (steps, F, sv)"""
    pr = T0.prog(fam, cons)
    if fam == "BV": return pr, progBV()
    if fam == "BVD": return pr, progBVD(cons[0] < 0)
    old = T0.SIGT; T0.SIGT = 1
    q = T0.prog(fam, cons); sv = q['sv'](0); T0.SIGT = old
    return pr, dict(steps=q['steps'], F=q['F'], sv=[sv[n] for n in SVN], fsteps=q.get('fsteps'), foFT=q.get('foFT'), fo=q.get('fo'))
def lname(fam, cons):
    if fam in ("C", "B", "BV"): return ".BV" if fam == "BV" else "(.std .%s)" % fam
    sg = "p" if cons[0] > 0 else "m"
    return ".BVD" + sg if fam == "BVD" else "(.std .%s%s)" % (fam, sg)

# ---------------- values with a scale ----------------
SVE = EK.SVC
def tauL(): return neg(BTL[1]) if SIGT < 0 else BTL[1]
def setKD(n):
    global KD, CD, SD
    KD = n; CD = EK.Ctx(D, n); SD = SVE(CD, tauL())
setKD(KDL[0])
def sv18(st):
    b = BTL; s, v, a, bb, c, d12, d13, d23, n3 = st
    return [(b[0], 0), (TK.tk_cst(P, SIGT < 0, 1), -1), (b[3], 0), (TK.tk_cst(P, True, 1), -2), (b[6], 0), (b[7], 0), (b[8], 2),
            (sub(one, b[3]), 0), (add(CD.mul(b[1], b[1]), one), -2), s, v, a, (bb[0], bb[1] + 2), (c[0], c[1] + 2), d12, (d13[0], d13[1] - 4),
            (d23[0], d23[1] - 4), n3]
class Tr:
    """the quantities whose sign or argument excludes a true point"""
    def __init__(s, q): s.q = q; s.m = {}
    def u(s, ng, i): return SD.neg(s.q[i]) if ng else s.q[i]
    def memo(s, key, f):
        if key not in s.m: s.m[key] = f()
        return s.m[key]
    def P(s): M, Pw, q = SD.mul, SD.pow, s.q; return M(M(M(M(q[1], q[9]), Pw(q[10], 3)), q[14]), Pw(q[11], 3))
    def Q(s): M, Pw, q = SD.mul, SD.pow, s.q; return SD.neg(M(M(M(q[0], Pw(q[10], 3)), q[15]), Pw(q[12], 3)))
    def R(s): M, Pw, q = SD.mul, SD.pow, s.q; return M(M(M(q[9], Pw(q[10], 2)), q[16]), Pw(q[13], 3))
    def N5(s, ng):
        def f():
            M, Pw, A, q = SD.mul, SD.pow, SD.add, s.q
            a2, a3, A2_, A3_, oA2, oA3, s_, v = q[0], q[1], q[2], q[3], q[7], q[8], q[9], q[10]
            W12 = M(M(Pw(a2, 3), Pw(s_, 3)), Pw(s.u(ng, 11), 3)); W13 = M(Pw(a3, 3), Pw(s.u(ng, 12), 3))
            W23 = M(M(M(Pw(a2, 3), Pw(a3, 3)), Pw(s_, 3)), Pw(s.u(ng, 13), 3))
            return A(A(SD.neg(M(M(M(A3_, oA2), Pw(v, 3)), W12)), M(M(M(A2_, oA3), Pw(v, 3)), W13)), M(SD.sub(A3_, A2_), W23))
        return s.memo(('N5', ng), f)
    def NN(s, ng): return s.memo(('NN', ng), lambda: SD.mul(s.N5(ng), SD.conj(s.q[17])))
    def E3r(s, ng):
        def f():
            M, Pw, A, q = SD.mul, SD.pow, SD.add, s.q
            a2, a3, A2_, A3_, w1_, w2_, w3_, oA2, oA3, s_, v, N3 = q[0], q[1], q[2], q[3], q[4], q[5], q[6], q[7], q[8], q[9], q[10], q[17]
            C1 = A(A(M(w1_, Pw(s_, 2)), M(w2_, Pw(v, 2))), M(w3_, M(Pw(s_, 2), Pw(v, 2))))
            Z = A(A(M(M(oA2, M(Pw(a2, 3), Pw(s.u(ng, 11), 3))), SD.sub(M(w2_, N3), M(M(w3_, A3_), Pw(v, 3)))),
                    M(M(M(w3_, A2_), oA3), M(Pw(a3, 3), Pw(s.u(ng, 12), 3)))),
                  M(M(w3_, SD.sub(A3_, A2_)), M(M(Pw(a2, 3), Pw(a3, 3)), Pw(s.u(ng, 13), 3))))
            return M(M(Pw(C1, 3), Pw(Z, 2)), Pw(SD.conj(N3), 2))
        return s.memo(('E3r', ng), f)
    def HolN(s, ng):
        """the same divided by powers of N3 (None when N3 has no certified inverse)"""
        M, Pw, A, q = SD.mul, SD.pow, SD.add, s.q
        n3 = q[17]; iv = EK.cert_inv(CD, n3[0], TK.invCand(P, KD, D, n3[0]))
        if iv is None: return None
        iN = (iv, -n3[1])
        a2, a3, A2_, A3_, w1_, w2_, w3_, oA2, oA3, s_, v = q[0], q[1], q[2], q[3], q[4], q[5], q[6], q[7], q[8], q[9], q[10]
        rho = M(s.N5(ng), iN)
        ze = A(M(M(oA2, M(Pw(a2, 3), Pw(s.u(ng, 11), 3))), SD.sub(w2_, M(M(M(w3_, A3_), Pw(v, 3)), iN))),
               M(A(M(M(M(w3_, A2_), oA3), M(Pw(a3, 3), Pw(s.u(ng, 12), 3))), M(M(w3_, SD.sub(A3_, A2_)), M(M(Pw(a2, 3), Pw(a3, 3)), Pw(s.u(ng, 13), 3)))), iN))
        C1 = A(A(M(w1_, Pw(s_, 2)), M(w2_, Pw(v, 2))), M(w3_, M(Pw(s_, 2), Pw(v, 2))))
        uM = A(A(M(w1_, w2_), M(w1_, w3_)), M(w2_, w3_)); r9 = M(SD.cst(9), M(w3_, SD.re(rho)))
        return SD.sub(M(SD.re(M(Pw(C1, 3), Pw(ze, 2))), A(SD.cst(1), r9)), Pw(A(A(uM, r9), M(SD.cst(24), M(Pw(w3_, 2), M(rho, SD.conj(rho))))), 3))
    def Hol(s, ng):
        M, Pw, A, q = SD.mul, SD.pow, SD.add, s.q
        w1_, w2_, w3_, N3 = q[4], q[5], q[6], q[17]
        Rh = M(N3, SD.conj(N3)); w3Q = M(w3_, SD.re(s.NN(ng))); uM = A(A(M(w1_, w2_), M(w1_, w3_)), M(w2_, w3_))
        lhs = M(SD.re(s.E3r(ng)), A(Rh, M(SD.cst(9), w3Q)))
        rhs = Pw(A(A(M(uM, Rh), M(SD.cst(9), w3Q)), M(SD.cst(24), M(Pw(w3_, 2), M(s.N5(ng), SD.conj(s.N5(ng)))))), 3)
        return SD.sub(lhs, rhs)
def spot(st):
    b = BTL; M, Pw, A = SD.mul, SD.pow, SD.add; s, v, a, bb, c, d12, d13, d23, n3 = st
    x_, t_, A_, m2, m3 = (b[0], 0), (TK.tk_cst(P, SIGT < 0, 1), 1), (b[3], 0), (b[4], 0), (b[5], 0); o = SD.cst(1)
    t3_ = Pw(t_, 3); xs3 = M(Pw(x_, 3), Pw(s, 3))
    n5 = A(M(SD.sub(o, A_), M(Pw(v, 3), M(xs3, Pw(a, 3)))),
           M(t3_, SD.sub(M(M(A_, A(o, Pw(t_, 2))), M(Pw(v, 3), Pw(bb, 3))), M(A(o, M(A_, Pw(t_, 2))), M(xs3, Pw(c, 3))))))
    return A(M(n3, A(A(M(M(m2, v), M(M(x_, s), a)), M(M(M(m3, t3_), v), bb)), M(M(m2, M(m3, t3_)), M(M(x_, s), c)))),
             M(M(m3, n5), A(A(v, M(m2, s)), M(Pw(t_, 2), m3))))
def tkConj(f): return EK.tk_conj(f)
def allreal(f): return f[2] == 0 and all(a[2] == 0 and a[3] == 0 for row in f[0] for a in row)

# ---------------- numerics of one class (python coordinates) ----------------
def track(pr, zc, xs0, frefs0):
    G = EK.GRID; pts = sorted(range(len(G)), key=lambda i: G[i][0] ** 2 + G[i][1] ** 2); sol = {}
    zero4 = [mp.mpf(0)] * 4
    for i in pts:
        a, c = G[i]; b = T0.base_pt(XC + HX * a, TAUC + HTAU * c)
        if sol:
            j = min(sol, key=lambda j: (G[j][0] - a) ** 2 + (G[j][1] - c) ** 2); zs, rs, rf = sol[j]
        else: zs, rs, rf = zc, xs0, frefs0
        zn, xn = T0.newton(pr, b, zs, rs)
        fn = EK.run_steps_pt(pr["fsteps"], T0.env_pt(b, zn) + list(xn) + zero4, rf) if frefs0 is not None else None
        sol[i] = (zn, xn, fn)
    n = len(G)
    zf = EK.fit([sol[i][0] for i in range(n)], HX)
    xf = [EK.fit([sol[i][1][j] for i in range(n)], HX) for j in range(len(pr['steps']))]
    ff = [EK.fit([sol[i][2][j] for i in range(n)], HX) for j in range(len(pr["fsteps"]))] if frefs0 is not None else []
    return zf, xf, ff

RADS = [fx(mp.mpf(2) ** -e) for e in range(44, -4, -1)]
def krawrun(lp, envb, zC, cands):
    xc = EK.cert_steps(CK, lp['steps'], [zC] + envb, cands)
    if xc is None: return None, "centre_steps"
    FC = EK.ev_tk(lp['F'].t, xc, CK)
    zero = TK.tk_cst(P, False, 0)
    ssC = EK.slope_steps(CD, lp['steps'], xc, [(zC, one)] + [(q, TK0) for q in envb])
    if ssC is None: return None, "centre_slope"
    _, sl = EK.ev_ss(lp['F'].t, ssC, CD)
    A = TK.noE(TK.invCand(P, KD, D, sl)); A = (A[0][:KD + 1], [], 0)
    aEw = up(CK, CK.mul(A, FC)); last = "?"
    for rad in RADS:
        if rad <= aEw: continue
        zB = TK.tk_ballAt(zC, rad)
        xd = EK.cert_steps(CD, lp['steps'], [zB] + envb, cands)
        if xd is None: last = "disc_steps"; continue
        if any(a[2] > b[2] for a, b in zip(xc[17:], xd[17:])): last = "incl"; continue
        ssB = EK.slope_steps(CD, lp['steps'], xd, [(zB, one)] + [(q, TK0) for q in envb])
        if ssB is None: last = "slope"; continue
        _, slB = EK.ev_ss(lp['F'].t, ssB, CD)
        kL = up(CD, sub(one, CD.mul(A, slB)))
        if kL < ONE and aEw + ((kL * rad) >> P) + 1 <= rad: return dict(rad=rad, A=A, xd=xd, kL=kL, aEw=aEw), "ok"
        last = "contr aEw %.1e kL %.2f" % (float(aEw) / ONE, float(kL) / ONE)
    return None, "kraw: " + last

def stored(f, e, n):
    """literal of order n containing the model f: polynomial cut to order n, radius = f.e + |cut part| + slack"""
    g = trunc(f, n); r = f[2] + up(CD, sub(TK.noE(f), g)) + SLACK
    return ((g[0], [], r), e)

def lean_class(fam, cons, lab, z0p, refs0p):
    pr, lp = prog(fam, cons)
    b0 = T0.base_pt(XC, TAUC)
    zc, xs = T0.newton(pr, b0, z0p, refs0p)
    fr0 = T0.fs_refs0(pr, b0, zc, xs, [mp.mpf(0)] * 4, {1: xs[2], 2: xs[3]}) if fam == "FT" else None
    zf, xf, ff = track(pr, zc, xs, fr0)
    zf, xf, ff = conv(zf), [conv(q) for q in xf], [conv(q) for q in ff]
    r = None
    for n in KDL:
        setKD(n); r = tests(fam, cons, lab, lp, zf, xf, ff)
        r["KD"] = n
        if r["ok"]: break
    return r

def tests(fam, cons, lab, lp, zf, xf, ffull):
    ff = [trunc(q, KD) for q in ffull]
    envb = bfam(fam)
    kr, msg = krawrun(lp, envb, zf, xf)
    if kr is None: return dict(ok=False, why=msg, lab=lab, fam=fam)
    envD = kr['xd']
    raw = []
    for te, e in lp['sv']:
        f = EK.ev_tk(te.t, envD, CD)
        if SIGT < 0 and e % 2 != 0: f = neg(f)
        raw.append(stored(f, e, KD))
    n3 = SD.mul(SD.neg((BTL[3], 0)), SD.add(SD.pow(raw[1], 3), SD.neg(SD.pow(raw[0], 3))))
    st = raw + [stored(n3[0], n3[1], KD)]
    T = Tr(sv18(st))
    cb = lambda a: CD.cb(a[0])
    own = [cb_nz(cb(a)) for a in st[:8]]
    if not all(own): return dict(ok=False, why="own %s" % own, lab=lab, fam=fam, st=st)
    vT = st[1][0]; iv = EK.cert_inv(CD, vT, TK.invCand(P, KD, D, vT))
    imneg = iv is not None and T0.cb_imNeg(CD.cb(CD.mul(st[0][0], iv)))
    realOK = fam == "FT" and allreal(zf) and all(allreal(q) for q in xf)
    realU = realOK and cb_nz(cb(spot(st)))
    fo = {}
    def fo1():
        if 'v' in fo: return fo['v']
        r = False
        if fam == "D":
            ev = {n: EK.ev_tk(ex.t, envD, CD) for n, ex in lp["fo"].items()}
            cN3, cN31 = tkConj(ev["N3"]), tkConj(ev["N31"]); M = CD.mul
            inner = add(add(M(M(ev["V3"], ev["P"]), cN3), M(M(ev["rhoD"], ev["dP"]), cN3)), M(M(ev["rhoD"], ev["b3"]), cN31))
            r = cb_imNz(CD.cb(add(M(ev["cx"], inner), M(ev["Q5"], cN3))))
        elif fam == "FT" and all(allreal(q) for q in ff[:3]):
            envF = EK.cert_steps(CD, lp["fsteps"], envD + [TK0] * 4, ff)
            if envF is not None:
                ev = {n: EK.ev_tk(ex.t, envF, CD) for n, ex in lp["foFT"].items()}
                cN = tkConj(ev["N3h"]); M = CD.mul
                dE = add(M(ev["dA"], M(cN, cN)), M(M(ev["Ar"], tkConj(ev["dN3h"])), add(cN, ev["N3hr"])))
                r = cb_imNz(CD.cb(dE))
        fo['v'] = r; return r
    def kill(ng):
        if imneg: return "imNeg"
        if realU: return "realU"
        if cb_imNz(cb(T.NN(ng))): return "imNz"
        if cb_reNeg(cb(T.NN(ng))): return "reNeg"
        hn = T.HolN(ng)
        if hn is not None and cb_reNeg(cb(hn)): return "hol"
        if cb_reNeg(cb(T.Hol(ng))): return "hol"
        if cb_notNonnegReal(cb(T.E3r(ng))): return "e3"
        if fo1(): return "fo1"
        return None
    kP, kM = kill(False), kill(True)
    ok = kP is not None and kM is not None
    use_f = "fo1" in (kP, kM) and fam == "FT"
    return dict(ok=ok, why="" if ok else "kill %s/%s" % (kP, kM), fam=fam, cons=cons, lab=lab, lname=lname(fam, cons), zC=zf, rad=kr['rad'], A=kr['A'],
                cands=xf, fcands=ff if use_f else [], st=st, kP=kP, kM=kM, kL=float(kr['kL']) / ONE)

# ---------------- test that two solutions differ ----------------
KS = 1
SS1 = SVE(EK.Ctx(D, KS), tauL())
def nz1(a): return cb_nz(CD.cb(a[0]))
def sepcc(a, b):
    ne = lambda i: nz1(SS1.add(a[i], SS1.neg(b[i]))); ng = lambda i: nz1(SS1.add(a[i], b[i]))
    return ne(0) or ne(1) or ((ne(2) or ne(3) or ne(4)) and (ng(2) or ng(3) or ng(4)))

# ---------------- the 120 solutions: B in the chart B (v = t^3 W) or BV (v = z), D in the chart D or BVD, the other one when the first fails ----------------
def follow_B(cons, z0, r0):
    tau0 = abs(XC) / 16; prB = T0.prog("B", cons); zq, xq = T0.newton(prB, T0.base_pt(XC, tau0), z0, r0)
    for j in range(1, 33): zq, xq = T0.newton(prB, T0.base_pt(XC, tau0 + (TAUC - tau0) * mp.mpf(j) / 32), zq, xq)
    return zq, xq
def follow_BVD(cons, z0, r0):
    tau0 = abs(XC) / 16; tq = SIGT * tau0; zq, xq = T0.newton(T0.prog("D", cons), T0.base_pt(XC, tau0), z0, r0)
    vq = xq[1]; rq = [xq[0] + tq ** 3 * zq, xq[3], xq[4], xq[5], xq[0], xq[2], 1 / tq ** 3, xq[6], xq[7]]; prV = T0.prog("BVD", cons)
    for j in range(1, 33): vq, rq = T0.newton(prV, T0.base_pt(XC, tau0 + (TAUC - tau0) * mp.mpf(j) / 32), vq, rq)
    return vq, rq
def one_class(fam, cons, lab, z0, r0):
    lo = TAUC - HTAU
    if fam == "B":
        far = lo > 0 and 3 * lo >= abs(XC)      # follow the root from small t when the box is far from t = 0
        zq, xq = follow_B(cons, z0, r0) if far else (z0, r0)
        order = (["BV", "B"] if lo >= abs(XC) else ["B", "BV"]) if lo > 0 else ["B"]
        r = None
        for ch in order:
            if ch == "BV":
                zz, xx = T0.newton(T0.prog("B", cons), T0.base_pt(XC, TAUC), zq, xq)
                r = lean_class("BV", (), lab, (SIGT * TAUC) ** 3 * zz, [xx[0], xx[1], xx[2], xx[3]])
            else: r = lean_class("B", cons, lab, zq, xq)
            if r['ok']: return r
        return r
    if fam == "D":
        order = (["BVD", "D"] if 3 * lo >= abs(XC) else ["D", "BVD"]) if lo > 0 else ["D"]
        r = None
        for ch in order:
            try:
                if ch == "BVD": vq, rq = follow_BVD(cons, z0, r0); r = lean_class("BVD", cons, lab, vq, rq)
                else: r = lean_class("D", cons, lab, z0, r0)
            except ZeroDivisionError: r = dict(ok=False, why="numerics", lab=lab, fam=ch)
            if r['ok']: return r
        return r
    return lean_class(fam, cons, lab, z0, r0)
def classes(sel):
    """numbers = order of the start values, without the solutions of FT and FU that differ from an earlier one by the sign of all u's only"""
    b0 = T0.base_pt(XC, TAUC); seen = []; n = 0; todo = []
    for fam, cons, lab, z0, r0 in T0.seeds(b0):
        if fam in ("FT", "FU"):
            pr = T0.prog(fam, cons); zc, xs = T0.newton(pr, b0, z0, r0); env = T0.env_pt(b0, zc) + list(xs)
            q = {nm: EK.ev_c(ex.t, env) * (mp.mpf(b0['tau']) ** e) for nm, (ex, e) in pr['sv'](0).items()}
            key = (q['s'], q['v'])
            if any(abs(key[0] - u[0]) < mp.mpf(10) ** -30 * (1 + abs(u[0])) and abs(key[1] - u[1]) < mp.mpf(10) ** -30 * (1 + abs(u[1])) for u in seen): continue
            seen.append(key); z0, r0 = zc, xs
        todo.append((n, fam, cons, lab, z0, r0)); n += 1
    for n, fam, cons, lab, z0, r0 in todo:
        if sel is None or n in sel: yield n, one_class(fam, cons, lab, z0, r0)

# ---------------- Lean text ----------------
def fpt(a): return "⟨%d,%d,%d,%d⟩" % tuple(a)
def ftk(f): return "⟨[%s],[],%d⟩" % (",".join("[" + ",".join(fpt(a) for a in row) + "]" for row in f[0]), f[2])
def fsv(a): return "⟨%s,%d⟩" % (ftk(a[0]), a[1])
def flist(l, sep=",\n    "): return "[" + sep.join(l) + "]"
def cc_text(i, r):
    return ("noncomputable def c%03d : CC := ⟨%s, ⟨%s, %d, %s⟩,\n  %s,\n  %s,\n  ⟨%s⟩, .%s, .%s⟩\n" %
            (i, r['lname'], ftk(r['zC']), r['rad'], ftk(r['A']), flist([ftk(q) for q in r['cands']]), flist([ftk(q) for q in r['fcands']]),
             ",\n    ".join(fsv(a) for a in r['st']), r['kP'], r['kM']))
NS = {"T0Box": "TTRT0L3", "C41T0Box": "C41case1T0"}[PKG] + ".Box_%s" % NAME
OPENS = "open TTR41CX.T1 TTREnd1 TTRGlue1.T0F TTRT0L3"
TN = "true" if SIGT < 0 else "false"
def chk(kd): return "checkCC2 %d %d %d (devT bp) bT %s" % (P, K, kd, TN)
def head(what): return ["/-! %s.B%s%s (ttrT0Lean3 py/t0lean_v3.py, 2026-12-23): Case-1 XT t = 0 end-kit box x = %s +- %s, t = %d * (%s +- %s); P %d, K %d -/" % (
    PKG, NAME, what, XCs, HXs, SIGT, TAUCs, HTAUs, P, K), ""]
def write(what, lines):
    os.makedirs(OUTD, exist_ok=True)
    with open(os.path.join(OUTD, "B%s%s.lean" % (NAME, what)), "w") as fh: fh.write("\n".join(lines) + "\n")
from fractions import Fraction
def rat(v):
    v = Fraction(v); return "(%d : ℝ)" % v.numerator if v.denominator == 1 else "(%d / %d : ℝ)" % (v.numerator, v.denominator)

if __name__ == "__main__":
    good = sorted(classes(None), key=lambda q: q[0]); assert len(good) == 120 and all(r['ok'] for _, r in good), [(n, r['why']) for n, r in good if not r['ok']]
    data = ["import TTRT0L3.Box2T0V1", ""] + head("DataV1") + ["namespace %s" % NS, "", OPENS, "",
            "noncomputable def bp : BoxT := ⟨%s, %s, %d, %d⟩" % (fpt(EK.ptc(XC)), fpt(EK.ptc(SIGT * TAUC)), h, k2), "",
            "noncomputable def bc : List TK := %s" % flist([ftk(q) for q in BC]), "", "noncomputable def bT : List TK := %s" % flist([ftk(q) for q in BTL]), ""]
    chunks = [list(range(j, min(120, j + PER))) for j in range(0, 120, PER)]; R = dict(good)
    L = data + [cc_text(n, r) for n, r in good]
    for j, ch in enumerate(chunks): L.append("noncomputable def cl%02d : List CC := [%s]" % (j, ", ".join("c%03d" % i for i in ch)))
    L += ["", "noncomputable def classes : List CC := " + " ++ ".join("cl%02d" % j for j in range(len(chunks))), "", "end %s" % NS]
    write("DataV1", L)
    L = ["import %s.B%sDataV1" % (PKG, NAME), "", "set_option maxHeartbeats 0", ""] + head("BaseV1") + ["namespace %s" % NS, "", OPENS, "",
         "theorem base_ok : baseCheckB %d %d bp bc bT %s = true := by decide +kernel" % (P, K, TN), "",
         "theorem one_ok : Nat.ble (bp.t0.rp + bp.t0.rq + bp.h * 2 ^ bp.k) (2 ^ %d) = true := by decide +kernel" % P, "",
         "theorem len_ok : classes.length = 120 := by decide +kernel", "", "end %s" % NS]
    write("BaseV1", L)
    EXK = "∃ K Kd, checkCC2 %d K Kd (devT bp) bT %s c = true" % (P, TN)
    for j, ch in enumerate(chunks):
        L = ["import %s.B%sDataV1" % (PKG, NAME), "", "set_option maxHeartbeats 0", ""] + head("P%02dV1" % j) + ["namespace %s" % NS, "", OPENS, ""]
        for i in ch: L += ["theorem c%03d_ok : %s c%03d = true := by decide +kernel" % (i, chk(R[i]['KD']), i), ""]
        L += ["theorem cl%02d_ok : ∀ c ∈ cl%02d, %s := by" % (j, j, EXK), "  intro c hc", "  simp only [cl%02d, List.mem_cons, List.not_mem_nil, or_false] at hc" % j,
              "  rcases hc with %s" % " | ".join("rfl" for _ in ch)]
        L += ["  · exact ⟨%d, %d, c%03d_ok⟩" % (K, R[i]['KD'], i) for i in ch] + ["", "end %s" % NS]
        write("P%02dV1" % j, L)
    L = ["import %s.B%sDataV1" % (PKG, NAME), "", "set_option maxHeartbeats 0", ""] + head("PairsV1") + ["namespace %s" % NS, "", OPENS, "",
         "theorem pairs_ok : pairsAllT (fun c1 c2 : CC => sepCC %d %d (devT bp) (tauT bT %s) c1.st c2.st) classes = true := by decide +kernel" % (P, KS, TN), "", "end %s" % NS]
    write("PairsV1", L)
    c2v = SIGT * Fraction(TAUCs); acc = "cl00_ok"
    for j in range(1, len(chunks)): acc = "(List.forall_mem_append.mpr ⟨%s, cl%02d_ok⟩)" % (acc, j)
    L = ["import %s.B%sBaseV1" % (PKG, NAME)] + ["import %s.B%sP%02dV1" % (PKG, NAME, j) for j in range(len(chunks))] + ["import %s.B%sPairsV1" % (PKG, NAME), ""] + head("FinalV1") + \
        ["namespace %s" % NS, "", OPENS, "open R147KTTRW.C1NKB", "",
         "theorem all_ok : ∀ c ∈ classes, %s :=" % EXK, "  %s" % acc, "",
         "/-- the box is covered -/",
         "theorem box_ok : BoxCovered1 C1Chart.XT %s %s %s %s := by" % (rat(XCs), rat(c2v), rat(HXs), rat(HTAUs)),
         "  have h := boxCovered1_t0b base_ok one_ok len_ok all_ok pairs_ok",
         "  have e1 : (Pt.val %d bp.x0).re = %s := by simp only [bp, Pt.val_re, dv]; norm_num" % (P, rat(XCs)),
         "  have e2 : (Pt.val %d bp.t0).re = %s := by simp only [bp, Pt.val_re, dv]; norm_num" % (P, rat(c2v)),
         "  have e3 : (bp.h : ℝ) / 2 ^ %d = %s := by simp only [bp]; norm_num" % (P, rat(HXs)),
         "  have e4 : (bp.h : ℝ) * 2 ^ bp.k / 2 ^ %d = %s := by simp only [bp]; norm_num" % (P, rat(HTAUs)),
         "  rw [e1, e2, e3, e4] at h", "  exact h", "", "end %s" % NS]
    write("FinalV1", L)
