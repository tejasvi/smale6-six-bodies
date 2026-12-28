# The quotient or the power of a complex number is formed in the order of steps of CPython (Objects/complexobject.c), written again here for single numbers:
# Copyright (c) 2001-2025 Python Software Foundation, PSF-2.0; the licence text stands in THIRD_PARTY of this release.
import cmath, math, os, sys, time, importlib.util
HERE = os.path.dirname(os.path.abspath(__file__))

def _load(name, fn):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, fn))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m
SS = _load('slice_spec_v3', 'slice_spec_v3.py')
length = _load('length_after_glibc', 'length_after_glibc.py').length
EM = _load('slice_lean_emit_v1', 'slice_lean_emit_v1.py')
POLICY = os.environ.get('SLICE_POLICY', 'sumT')
L = SS.load_tm2p_lib()
TE = SS.TMEval(L)
SC = L.SCALE
RP_I = EM.RP_I
RQ3_N = EM.RQ3_N

def deps(order, ops):
    d = {}
    for n in order:
        d[n.uid] = n.op in ops or any((d[a.uid] for a in n.args))
    return d

class Prog:

    def __init__(self, chart):
        self.chart = chart
        self.mode = EM.MODE_OF[chart]
        g, P, Q, out = SS.build_program(chart)
        self.g = g
        self.out = out
        roots = SS.roots_of(out)
        order = SS.topo(roots)
        geo_all = SS.topo(roots + list(EM.iface_nodes(self.mode, g).values()))
        SS.apply_policy(geo_all, POLICY)
        self.inodes = EM.iface_nodes(self.mode, g)
        dPQ = deps(order, ('varP', 'inQ'))
        dQ = deps(order, ('inQ',))
        self.ord_geomfull = [n for n in order if not dPQ[n.uid]]
        self.ord_P = [n for n in order if dPQ[n.uid] and (not dQ[n.uid])]
        self.ord_Q = [n for n in order if dQ[n.uid]]
        self.iface_list = [self.inodes[f] for f in EM.IFACE[self.mode]]
        o = out

        def sub(rs):
            need = set((x.uid for x in SS.topo(rs)))
            return [n for n in self.ord_Q if n.uid in need]
        s12 = self.seq(o['MF12'], o['MX12'], 3, o['DY12'], o['PAD12'])
        s13 = self.seq(o['MF13'], o['MX13'], 3, o['DY13'], o['PAD13'])
        s23 = self.seq([o['Q23']], o['MX23'], 1, o['DY23'], o['PAD23'])
        self.s12, self.s13, self.s23 = (s12, s13, s23)
        self.ord_LU = sub(s12 + s13 + s23)
        self.ord_F = sub([o['F13'], o['F23'], o['F1323']])
        self.ord_LAM = sub([o['lam2']])
        self.sens_nodes = [o['Q12'], o['Q13'], o['Q23']]
        self.ord_sens = sub(self.sens_nodes)

    @staticmethod
    def seq(fs, xn, xe, yn, pad):
        s = []
        for f in fs:
            s += [f, f]
        s += [xn] * xe + [yn] * 5
        if pad is not None:
            s.append(pad)
        return s
PROGS = {}

def prog(chart):
    if chart not in PROGS:
        PROGS[chart] = Prog(chart)
    return PROGS[chart]

def box_var(lo, hi):
    m = (lo + hi) // 2
    return (m, hi - m if hi - m >= m - lo else m - lo)

def geom_eval(pg, alo, ahi, slo, shi):
    am, ar = box_var(alo, ahi)
    sm, sr = box_var(slo, shi)
    val = TE.run(pg.ord_geomfull, {'var0': L.pVar1(am, ar), 'var1': L.pVar2(sm, sr)})
    ok = all((val[n.uid].ok for n in pg.iface_list))
    return (val, ok)

def P_eval(pg, gval, rlo, rhi, ilo, ihi):
    mr, rr = box_var(rlo, rhi)
    mi, ri = box_var(ilo, ihi)
    Ptm = L.pVar3(mr, mi, L.cNormHi(rr, ri))
    v = dict(gval)
    v = TE.run(pg.ord_P, {'varP': Ptm}, v)
    return v

def outside_disk(rlo, rhi, ilo, ihi, R):
    rmin = 0 if rlo <= 0 and 0 <= rhi else abs(rlo) if abs(rlo) <= abs(rhi) else abs(rhi)
    imin = 0 if ilo <= 0 and 0 <= ihi else abs(ilo) if abs(ilo) <= abs(ihi) else abs(ihi)
    return rmin * rmin + imin * imin > R * R

def cbrt_cert(Q3, seed):
    q0r, q0i, Y0r, Y0i = seed
    r, ok = L.pRootQuad([L.pNeg(Q3), L.P_ZERO, L.P_ZERO, L.P_ONE], q0r, q0i, Y0r, Y0i)
    return (r, ok and L.pNz(r))

def seed_from(c):
    if c == 0:
        return None
    Y0 = 1.0 / (3.0 * c * c)
    return (int(round(c.real * SC)), int(round(c.imag * SC)), int(round(Y0.real * SC)), int(round(Y0.imag * SC)))

def third_root(c):
    """c ** (1/3) as Python takes it, with this length"""
    l = length(c.real, c.imag) ** (1.0 / 3.0)
    t = math.atan2(c.imag, c.real) * (1.0 / 3.0)
    return complex(l * math.cos(t), l * math.sin(t))

def seed_of_Q3(Q3):
    c = complex(L.getSlot(Q3.R, L.SH0), L.getSlot(Q3.I, L.SH0)) / SC
    return None if c == 0 else seed_from(third_root(c))

def center(a):
    return complex(L.getSlot(a.R, L.SH0), L.getSlot(a.I, L.SH0)) / SC

def qBallOf(a):
    return ((L.getSlot(a.R, L.SH0), L.getSlot(a.I, L.SH0)), L.pTailExact(a))

def subT(a, b):
    return TE.subT(a, b)

def excludesOtherTwo(res, qp):
    qpc = L.pConst(qp[0][0], qp[0][1])
    s1 = subT(L.pTighten(L.pMulW3(res)), qpc)
    s2 = subT(L.pTighten(L.pMulW3Sq(res)), qpc)
    return s1.ok and s2.ok and (L.pLo(s1) > qp[1]) and (L.pLo(s2) > qp[1])

def mulLo(a, b):
    return a * b >> 40

def mulHi(a, b):
    return a * b + SC - 1 >> 40
LU_START = SC << 64

def prodLo(xs):
    r = LU_START
    for x in xs:
        r = mulLo(r, x)
    return r

def prodHi(xs):
    r = LU_START
    for x in xs:
        r = mulHi(r, x)
    return r

def kill_try(pg, pval, Qtm, allow_lam=True):
    o = pg.out
    v = dict(pval)
    v = TE.run(pg.ord_F, {'inQ': Qtm}, v)
    F13, F23, F1323 = (v[o['F13'].uid], v[o['F23'].uid], v[o['F1323'].uid])
    if L.pNz(F13):
        return ('f13', None)
    if L.pNz(F23):
        return ('f23', None)
    if L.pNz(F1323):
        return ('f1323', None)
    v = TE.run(pg.ord_LU, {'inQ': Qtm}, v)
    allf = pg.s12 + pg.s13 + pg.s23
    if all((v[n.uid].ok for n in allf)):
        lo = lambda s: prodLo([L.pLo(v[n.uid]) for n in s])
        hi = lambda s: prodHi([L.pHi(v[n.uid]) for n in s])
        L12, U12, L13, U13, L23, U23 = (lo(pg.s12), hi(pg.s12), lo(pg.s13), hi(pg.s13), lo(pg.s23), hi(pg.s23))
        if U12 < L13 or U13 < L12 or U12 < L23 or (U23 < L12) or (U13 < L23) or (U23 < L13):
            return ('lu', None)
    if F13.ok and F23.ok:
        w = L.find_precond4d(F13, F23)
        if w is not None and L.pPrecond4D(F13, F23, *w):
            return (('pre', w), None)
    if allow_lam:
        v = TE.run(pg.ord_LAM, {'inQ': Qtm}, v)
        lam = v[o['lam2'].uid]
        if lam.ok and (L.pImLo(lam) > 0 or L.pImHi(lam) < 0 or L.pReHi(lam) <= 0):
            return ('lam', None)
    v = TE.run(pg.ord_sens, {'inQ': Qtm}, v)
    sens = [0.0, 0.0, 0.0]
    for n in pg.sens_nodes:
        x = v[n.uid]
        if not x.ok:
            continue
        h = max(1, L.pHi(x))
        for k, sh in enumerate((L.SH1, L.SH2, L.SH3)):
            sens[k] += L.nNormHi(L.slotAbs(x.R, sh), L.slotAbs(x.I, sh)) / h
    return (None, sens)

class OverBudget(Exception):
    pass

class Builder:

    def __init__(self, chart, maxd=30, use_outQ0=True, max_leaves=10 ** 7, npiece=40):
        self.pg = prog(chart)
        self.maxd = maxd
        self.use_outQ0 = use_outQ0
        self.nleaf = 0
        self.max_leaves = max_leaves
        self.kstat = {}
        self.npiece = npiece
        self.budget = None

    def count(self, k):
        self.nleaf += 1
        kk = k if isinstance(k, str) else k[0]
        self.kstat[kk] = self.kstat.get(kk, 0) + 1
        if self.budget is not None:
            self.budget -= 1 if kk != 'outDisk' and kk != 'outQ0' else 0
            if self.budget < 0:
                raise OverBudget()

    def pick_axis(self, b, sens):
        wa = b[1] - b[0]
        ws = b[3] - b[2]
        wr = b[5] - b[4]
        wi = b[7] - b[6]
        wp = max(wr, wi)
        if sens is None:
            ws_ = [wa, ws, wr, wi]
            return max(range(4), key=lambda j: ws_[j])
        if wp >= 8 * max(wa, ws, 1):
            return 2 if wr >= wi else 3
        cand = [sens[0], sens[1], sens[2] * wr / max(wp, 1), sens[2] * wi / max(wp, 1)]
        return max(range(4), key=lambda j: cand[j])

    def children(self, b, ax):
        mid = (b[2 * ax] + b[2 * ax + 1]) // 2
        bl = list(b)
        br = list(b)
        bl[2 * ax + 1] = mid
        br[2 * ax] = mid
        return (bl, br)

    def build(self, b, gctx=None, qp=None, d=0):
        if self.nleaf > self.max_leaves:
            return None
        pg = self.pg
        if outside_disk(b[4], b[5], b[6], b[7], RP_I):
            self.count('outDisk')
            return ('outDisk',)
        g = gctx
        if g is None:
            gval, gok = geom_eval(pg, *b[0:4])
            if not gok:
                if d >= self.maxd:
                    return None
                ax = 0 if b[1] - b[0] >= b[3] - b[2] else 1
                return self.split_node(b, None, qp, ax, d)
            g = gval
        pval = P_eval(pg, g, *b[4:8])
        Q3 = pval[pg.out['Q3'].uid]
        if self.use_outQ0 and Q3.ok and (L.pHi(Q3) <= RQ3_N):
            self.count('outQ0')
            return ('outQ0',)
        if Q3.ok and qp is not None:
            return self.branch_node(b, g, pval, Q3, qp, d)
        sens = None
        if Q3.ok and L.pLo(Q3) > 0:
            seed = seed_of_Q3(Q3)
            if seed is not None:
                r0, ok = cbrt_cert(Q3, seed)
                if ok:
                    brs = [r0, L.pTighten(L.pMulW3(r0)), L.pTighten(L.pMulW3Sq(r0))]
                    if brs[1].ok and brs[2].ok:
                        kk = [kill_try(pg, pval, Qb) for Qb in brs]
                        ks = [k[0] for k in kk]
                        if all((k is not None for k in ks)):
                            for k in ks:
                                self.count(k)
                            return ('leafAll3', seed, ks[0], ks[1], ks[2])
                        sens = next((k[1] for k in kk if k[1] is not None), None)
                        outer = self.budget
                        if outer is None:
                            saved = (self.nleaf, dict(self.kstat))
                            self.budget = self.npiece
                            try:
                                subs = []
                                for j in range(3):
                                    t = self.branch_node(b, g, pval, Q3, qBallOf(brs[j]), d)
                                    if t is None:
                                        raise OverBudget()
                                    subs.append(t)
                                self.budget = None
                                return ('branch3', seed, subs[0], subs[1], subs[2])
                            except OverBudget:
                                self.budget = None
                                self.nleaf, self.kstat = (saved[0], saved[1])
                        else:
                            subs = []
                            for j in range(3):
                                t = self.branch_node(b, g, pval, Q3, qBallOf(brs[j]), d)
                                if t is None:
                                    return None
                                subs.append(t)
                            return ('branch3', seed, subs[0], subs[1], subs[2])
        if d >= self.maxd:
            return None
        ax = self.pick_axis(b, sens)
        return self.split_node(b, g, qp, ax, d)

    def branch_node(self, b, g, pval, Q3, qp, d):
        pg = self.pg
        seed = seed_from(complex(qp[0][0], qp[0][1]) / SC)
        r, ok = cbrt_cert(Q3, seed) if seed is not None else (None, False)
        if ok and excludesOtherTwo(r, qp):
            k, sn = kill_try(pg, pval, r)
            if k is not None:
                self.count(k)
                return ('leafBr', seed, k)
            if d >= self.maxd:
                return None
            ax = self.pick_axis(b, sn)
            t = self.split_node(b, g, qBallOf(r), ax, d)
            return None if t is None else ('stepQ', seed, t)
        if d >= self.maxd:
            return None
        ax = self.pick_axis(b, None)
        return self.split_node(b, g, qp, ax, d)

    def split_node(self, b, g, qp, ax, d):
        bl, br = self.children(b, ax)
        keep = g if ax >= 2 else None
        tl = self.build(bl, keep, qp, d + 1)
        if tl is None:
            return None
        tr = self.build(br, keep, qp, d + 1)
        if tr is None:
            return None
        return ('split', ax, tl, tr)

def wrap_geomB(t):
    if t[0] == 'split' and t[1] >= 2:
        return ('geomB', t)
    return t

def lean_kill(k):
    if isinstance(k, tuple):
        w = k[1]
        return '(SKill.pre ' + ' '.join((f'({x})' for x in w)) + ')'
    return 'SKill.' + k

def lean_seed(s):
    return ' '.join((f'({x})' for x in s))

def lean_tree(t):
    out = []

    def rec(t):
        tag = t[0]
        if tag == 'outDisk':
            out.append('STree.outDisk')
        elif tag == 'outQ0':
            out.append('STree.outQ0')
        elif tag == 'split':
            out.append(f'(STree.split {t[1]} ')
            rec(t[2])
            out.append(' ')
            rec(t[3])
            out.append(')')
        elif tag == 'geomB':
            out.append('(STree.geomB ')
            rec(t[1])
            out.append(')')
        elif tag == 'branch3':
            out.append(f'(STree.branch3 {lean_seed(t[1])} ')
            rec(t[2])
            out.append(' ')
            rec(t[3])
            out.append(' ')
            rec(t[4])
            out.append(')')
        elif tag == 'stepQ':
            out.append(f'(STree.stepQ {lean_seed(t[1])} ')
            rec(t[2])
            out.append(')')
        elif tag == 'leafAll3':
            out.append(f'(STree.leafAll3 {lean_seed(t[1])} {lean_kill(t[2])} {lean_kill(t[3])} {lean_kill(t[4])})')
        elif tag == 'leafBr':
            out.append(f'(STree.leafBr {lean_seed(t[1])} {lean_kill(t[2])})')
        elif tag == 'leafDisk':
            out.append(f'(STree.leafDisk {t[1]} {lean_kill(t[2])})')
        else:
            raise ValueError(tag)
    rec(t)
    return ''.join(out)

def add_geomB(t):

    def rec(t, cached):
        tag = t[0]
        if tag == 'split':
            if t[1] >= 2:
                inner = ('split', t[1], rec(t[2], True), rec(t[3], True))
                return inner if cached else ('geomB', inner)
            return ('split', t[1], rec(t[2], False), rec(t[3], False))
        if tag == 'branch3':
            return ('branch3', t[1], rec(t[2], cached), rec(t[3], cached), rec(t[4], cached))
        if tag == 'stepQ':
            return ('stepQ', t[1], rec(t[2], cached))
        return t
    return rec(t, False)

def int_box(bf):
    return [int(round(x * SC)) for x in bf]
