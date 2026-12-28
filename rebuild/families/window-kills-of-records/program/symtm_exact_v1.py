"""symtm_exact_v1.py:

Affine forms over the 6 complex radius symbols, on lean6eng8a's MixTM5 twin (mixtm4_twin_v1 / mixcore_twin_v4, bit-exact to
  Aff = (c, a, r): c a CT, a a list of CT or None (structurally zero), r an int (remainder radius at 2^(2S)).
Ops mirror SymTM.affOps exactly (aadd / asub / aneg / akmul / amul / ainv / ainvOK / acnj / asqrt / collapse), the evaluator
mirrors MixHoTM.KEval.kvalues, the record environment mirrors SymTM.envAff, the hulls mirror SymTM.affHullsB (hullB on the
collapse; hull data = lean6eng8a's F.hull_data on the collapse, i.e. centre = constant digits, radii = mag1 of T - centre).

r5c0_hull_aff(rec, g=8, W=160) -> dict(ok, flag1, flag2, hs1, hs2, hulls, rel, why):
  hs1 = [(reg, cr, ci, e, rr, ri)] (stage-1 sgA register), hs2 = the lay5 registers of R5.OUT_SLOTS (HullD at the kit scale),
"""
import os, sys
import mixtm4_twin_v1 as T
import mixcore_twin_v4 as C
import mixfact_twin_v1 as F
import m9mixr_twin_v1 as RR
import r5c0_kins_v2 as R5
import r5c0_hull_twin_v1 as H1
import r5c0_hull_twin_v3 as H3

NS = 6


def ceilDiv(n, d):
    """MixTMR.ceilDiv n d = (n + (d - 1)) / d in Nat (d - 1 truncated at 0; / 0 = 0)"""
    if d == 0:
        return 0
    return (n + d - 1) // d


def magC(K, t):
    return T.mag1(K, t[0]) + T.mag1(K, t[1])


def magO(K, o):
    return 0 if o is None else magC(K, o)


def mH(K, a, rs):
    """SymTM.mH: sum over the common prefix of a and rs"""
    return sum(magO(K, o) * r for o, r in zip(a, rs))


def getD(l, i):
    return l[i] if 0 <= i < len(l) else None


def zip2(f, xs, ys):
    return [f(getD(xs, i), getD(ys, i)) for i in range(max(len(xs), len(ys)))]


def natsub(a, b):
    return a - b if a >= b else 0


class AffOps:
    def __init__(self, K, rs):
        self.K, self.rs, self.S = K, list(rs), K.S
        self.zero = (T.czero, [], 0)

    # --- helpers
    def plain(self, t):
        return (t, [], 0)

    def sB(self, x):
        return 2 * mH(self.K, x[1], self.rs) + x[2]

    def collapse(self, x):
        E = ceilDiv(mH(self.K, x[1], self.rs) + x[2], 2 ** self.S)
        return T.caddErr(x[0], E, E)

    # --- COps
    def cst(self, kr, ki):
        return self.plain(T.ccst(self.K, kr, ki))

    def cstD(self, kr, ki, e):
        return self.plain((C.pcstD(self.K, kr, e), C.pcstD(self.K, ki, e)))

    def add(self, x, y):
        K = self.K

        def f(a, b):
            if a is None:
                return b
            if b is None:
                return a
            return T.cadd(K, a, b)
        return (T.cadd(K, x[0], y[0]), zip2(f, x[1], y[1]), x[2] + y[2])

    def sub(self, x, y):
        K = self.K

        def f(a, b):
            if a is None and b is None:
                return None
            if b is None:
                return a
            if a is None:
                return T.cneg(b)
            return T.csub(K, a, b)
        return (T.csub(K, x[0], y[0]), zip2(f, x[1], y[1]), x[2] + y[2])

    def neg(self, x):
        return (T.cneg(x[0]), [None if o is None else T.cneg(o) for o in x[1]], x[2])

    def kmul(self, x, kr, ki):
        K = self.K
        return (T.ckmul(K, x[0], kr, ki), [None if o is None else T.ckmul(K, o, kr, ki) for o in x[1]],
                x[2] * (abs(kr) + abs(ki)))

    def mul(self, x, y):
        K, S = self.K, self.S
        cx, cy = x[0], y[0]

        def f(a, b):
            if a is None and b is None:
                return None
            if b is None:
                return T.cmulC(K, a, cy)
            if a is None:
                return T.cmulC(K, cx, b)
            return T.cadd(K, T.cmulC(K, cx, b), T.cmulC(K, a, cy))
        r = ceilDiv(self.sB(x) * self.sB(y) + 2 ** S * (magC(K, cx) * y[2] + magC(K, cy) * x[2]), 2 ** (2 * S))
        return (T.cmulC(K, cx, cy), zip2(f, x[1], y[1]), r)

    # --- KOps extras
    def invR(self, r, s, my, my2):
        S = self.S
        return ceilDiv(r * my2, 2 ** S) + ceilDiv(s * s * my2 * my, 2 ** S * natsub(2 ** (3 * S), s * my))

    def inv(self, x):
        K = self.K
        y = RR.crecip(K, x[0])
        y2 = T.cmulC(K, y, y)
        a = [None if o is None else T.cneg(T.cmulC(K, o, y2)) for o in x[1]]
        return (y, a, self.invR(x[2], self.sB(x), magC(K, y), magC(K, y2)))

    def invOK(self, x):
        K = self.K
        return bool(RR.recipOK(K, x[0])) and self.sB(x) * magC(K, RR.crecip(K, x[0])) < 2 ** (3 * self.S)

    def cnj(self, x):
        t = self.collapse(x)
        return self.plain((t[0], T.pneg(t[1])))

    def sqrt(self, x):
        return self.plain(RR.csqrt(self.K, self.collapse(x)))

    def sqrtOK(self, x):
        return bool(RR.sqrtOK(self.K, self.collapse(x)))


def tget(O, regs, i):
    """MixHoTM.Eval.tget: regs.getD (len - 1 - i) zero on the reversed list = regs[i] for i < len; for i >= len the Lean
    index truncates to 0 (the newest register) -- mirrored here although valid programs never use it"""
    if i < len(regs):
        return regs[i]
    return regs[-1] if regs else O.zero


def akvalues(O, env, prog):
    """MixHoTM.KEval.kvalues over affOps: (registers in program order, accumulated certificate flag)"""
    regs, flag = [], True
    for ins in prog:
        t = ins[0]
        g = lambda i: tget(O, regs, i)
        if t == 'v':
            r = env[ins[1]] if 0 <= ins[1] < len(env) else O.zero
        elif t == 'c':
            r = O.cst(ins[1], ins[2])
        elif t == 'd':
            r = O.cstD(ins[1], ins[2], ins[3])
        elif t == 'a':
            r = O.add(g(ins[1]), g(ins[2]))
        elif t == 's':
            r = O.sub(g(ins[1]), g(ins[2]))
        elif t == 'm':
            r = O.mul(g(ins[1]), g(ins[2]))
        elif t == 'n':
            r = O.neg(g(ins[1]))
        elif t == 'k':
            r = O.kmul(g(ins[1]), ins[2], ins[3])
        elif t == 'p':
            A = g(ins[1])
            P = A
            for _ in range(max(ins[2] - 2, 0)):
                P = O.mul(P, A)
            r = O.mul(P, A)
        elif t == 'i':
            a = g(ins[1])
            flag = flag and O.invOK(a)
            r = O.inv(a)
        elif t == 'j':
            r = O.cnj(g(ins[1]))
        elif t == 'r':
            a = g(ins[1])
            flag = flag and O.sqrtOK(a)
            r = O.sqrt(a)
        else:
            raise ValueError(t)
        regs.append(r)
    return regs, flag


def radS(K, rad):
    k = 80 - K.S
    return [H1.cabs(rad[j] if j < len(rad) else 0, k) for j in range(NS)]


def unitA(K, j):
    return [T.ccst(K, 1, 0) if i == j else None for i in range(NS)]


def envAff(K, rec):
    """SymTM.envAff: 0..2 plain plin80 parameters, 3..8 (encP P_j, unit symbol j, 0), 9..11 plain ks_i / 2^80"""
    k = 80 - K.S
    for c in list(rec['pc']) + list(rec['h']):
        if c % (2 ** k) != 0:
            raise ValueError('pc / h not divisible by 2^%d (divRecB fails)' % k)
    env = [(T.plin(K, H1.fdiv(rec['pc'][t], k), H1.fdiv(rec['h'][t], k), t), T.pzero) for t in range(3)]
    env = [(x, [], 0) for x in env]
    env += [(H1.enc_p(K, rec['P'][j]), unitA(K, j), 0) for j in range(NS)]
    env += [((C.pcstD(K, rec['ks'][i], 80), C.pcstD(K, 0, 80)), [], 0) for i in range(3)]
    return env


def hull_aff(O, x):
    """(cr, ci, e, rr, ri) of the collapse (lean6eng8a's F.hull_data)"""
    return F.hull_data(O.K, O.collapse(x))


def hullB_aff(O, x, d):
    return F.hullB(O.K, O.collapse(x), d)


def r5c0_hull_aff(rec, g=8, W=160):
    K = T.mk_kit(g, 64, W)
    O = AffOps(K, radS(K, rec['rad']))
    try:
        env = envAff(K, rec)
    except ValueError as ex:
        return dict(ok=False, why=str(ex))
    front, outs = R5.build_front(rec['cls'], -1 if rec['sg'] else 1)
    regs1, flag1 = akvalues(O, env, front)
    env2 = [tget(O, regs1, r) for r in outs[:24]]
    prog2, lay5 = H3.kc_prog()
    regs2, flag2 = akvalues(O, env2, prog2)
    hs1, hs2, hulls = [], [], []
    sh = 80 - K.S
    d = hull_aff(O, tget(O, regs1, outs[24]))
    hs1.append((outs[24],) + tuple(d))
    hulls.append((2, (d[0] * 2 ** (80 - d[2]), d[3] * 2 ** sh), (d[1] * 2 ** (80 - d[2]), d[4] * 2 ** sh)))
    for s in R5.OUT_SLOTS:
        r = lay5[s]
        d = hull_aff(O, tget(O, regs2, r))
        hs2.append((r,) + tuple(d))
        hulls.append((s, (d[0] * 2 ** (80 - d[2]), d[3] * 2 ** sh), (d[1] * 2 ** (80 - d[2]), d[4] * 2 ** sh)))
    ok = bool(flag1 and flag2)
    why = '' if ok else 'flag1 %s flag2 %s' % (flag1, flag2)
    return dict(ok=ok, flag1=bool(flag1), flag2=bool(flag2), hs1=hs1, hs2=hs2, hulls=hulls, rel=H3.rel_widths(hulls),
                why=why, kit=dict(g=g, W=W, S=64), front=(rec['cls'], 'negd' if rec['sg'] else 'own'),
                regs1=regs1, regs2=regs2, O=O)


def inv_diag(rec, g=8, W=160):
    """diagnostic: per inverse of both stages (stage, position, recipOK, (M + r) |y| as a float)"""
    K = T.mk_kit(g, 64, W)
    O = AffOps(K, radS(K, rec['rad']))
    env = envAff(K, rec)
    front, outs = R5.build_front(rec['cls'], -1 if rec['sg'] else 1)
    out = []
    regs1, _ = akvalues(O, env, front)
    env2 = [tget(O, regs1, r) for r in outs[:24]]
    prog2 = H3.kc_prog()[0]
    for stage, prog, regs in ((1, front, regs1), (2, prog2, akvalues(O, env2, prog2)[0])):
        for t, ins in enumerate(prog):
            if ins[0] == 'i':
                a = regs[ins[1]]
                rok = bool(RR.recipOK(K, a[0]))
                sp = O.sB(a) * magC(K, RR.crecip(K, a[0])) / 2.0 ** (3 * K.S)
                out.append((stage, t, rok, sp))
    return out


if os.environ.get('FAST_WINDOWS'):          # the compiled program fast_windows.c, for speed only
    import fast_windows
    fast_windows.install(sys.modules[__name__], os.environ['FAST_WINDOWS'])
