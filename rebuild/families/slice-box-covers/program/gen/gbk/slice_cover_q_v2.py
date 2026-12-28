import os, sys, time, importlib.util
HERE = os.path.dirname(os.path.abspath(__file__))

def _load(name, fn):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, fn))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m
CV = _load('slice_cover_v4', 'slice_cover_v4.py')
DL = _load('slice_deg_lib_v1', 'slice_deg_lib_v1.py')
L = CV.L
TE = CV.TE
SC = CV.SC
RQ_I = 343597383680
assert RQ_I * 16 == 5 * SC

def qvar(b):
    mr, rr = CV.box_var(b[4], b[5])
    mi, ri = CV.box_var(b[6], b[7])
    return L.pVar3(mr, mi, L.cNormHi(rr, ri))

def p3Q(pg, gval, q):
    ino = pg.inodes
    if pg.mode == 'U':
        apu = gval[ino['apu'].uid]
        a1 = gval[ino['a1'].uid]
        u = gval[ino['u'].uid]
        if not L.pNz(apu):
            return TE.FAIL
        return TE.mulT(TE.subT(TE.mulT(L.pMulI(TE.pow3T(q)), apu), a1), TE.invT(u))
    ap1 = gval[ino['ap1'].uid]
    a1 = gval[ino['a1'].uid]
    iu = gval[ino['iu'].uid]
    if not L.pNz(ap1):
        return TE.FAIL
    return TE.subT(TE.mulT(L.pMulI(TE.pow3T(q)), ap1), TE.mulT(a1, iu))

def P_eval_tm(pg, gval, Ptm):
    return TE.run(pg.ord_P, {'varP': Ptm}, dict(gval))

class BuilderQ(CV.Builder):

    def __init__(self, chart, maxd=30, max_leaves=10 ** 7, npiece=40):
        super().__init__(chart, maxd=maxd, use_outQ0=False, max_leaves=max_leaves, npiece=npiece)
        self.dg = DL.build_deg(CV.SS, self.pg.out, self.pg.inodes) if self.pg.mode == 'U' else None

    def killQ(self, g, Pb, q):
        pg = self.pg
        pv = P_eval_tm(pg, g, Pb)
        k, sn = CV.kill_try(pg, pv, q)
        if k is not None or self.dg is None:
            return (k, sn)
        vals = CV.TE.run(pg.ord_Q, {'inQ': q}, dict(pv))
        if DL.degQ_eval(L, TE, CV.prodHi, CV.prodLo, CV.SS, self.dg, vals):
            return ('degQ', None)
        return (None, sn)

    def build(self, b, gctx=None, qp=None, d=0):
        if self.nleaf > self.max_leaves:
            return None
        pg = self.pg
        if CV.outside_disk(b[4], b[5], b[6], b[7], RQ_I):
            self.count('outDisk')
            return ('outDisk',)
        g = gctx
        if g is None:
            gval, gok = CV.geom_eval(pg, *b[0:4])
            if not gok:
                if d >= self.maxd:
                    return None
                ax = 0 if b[1] - b[0] >= b[3] - b[2] else 1
                return self.split_node(b, None, qp, ax, d)
            g = gval
        q = qvar(b)
        p3 = p3Q(pg, g, q)
        if p3.ok and qp is not None:
            return self.branch_nodeQ(b, g, q, p3, qp, d)
        sens = None
        if p3.ok and L.pLo(p3) > 0:
            seed = CV.seed_of_Q3(p3)
            if seed is not None:
                r0, ok = CV.cbrt_cert(p3, seed)
                if ok:
                    brs = [r0, L.pTighten(L.pMulW3(r0)), L.pTighten(L.pMulW3Sq(r0))]
                    if brs[1].ok and brs[2].ok:
                        kk = [self.killQ(g, Pb, q) for Pb in brs]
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
                                    t = self.branch_nodeQ(b, g, q, p3, CV.qBallOf(brs[j]), d)
                                    if t is None:
                                        raise CV.OverBudget()
                                    subs.append(t)
                                self.budget = None
                                return ('branch3', seed, subs[0], subs[1], subs[2])
                            except CV.OverBudget:
                                self.budget = None
                                self.nleaf, self.kstat = (saved[0], saved[1])
                        else:
                            subs = []
                            for j in range(3):
                                t = self.branch_nodeQ(b, g, q, p3, CV.qBallOf(brs[j]), d)
                                if t is None:
                                    return None
                                subs.append(t)
                            return ('branch3', seed, subs[0], subs[1], subs[2])
        if d >= self.maxd:
            return None
        ax = self.pick_axis(b, sens)
        return self.split_node(b, g, qp, ax, d)

    def branch_nodeQ(self, b, g, q, p3, qp, d):
        pg = self.pg
        seed = CV.seed_from(complex(qp[0][0], qp[0][1]) / SC)
        r, ok = CV.cbrt_cert(p3, seed) if seed is not None else (None, False)
        if ok and CV.excludesOtherTwo(r, qp):
            k, sn = self.killQ(g, r, q)
            if k is not None:
                self.count(k)
                return ('leafBr', seed, k)
            if d >= self.maxd:
                return None
            ax = self.pick_axis(b, sn)
            t = self.split_node(b, g, CV.qBallOf(r), ax, d)
            return None if t is None else ('stepQ', seed, t)
        if d >= self.maxd:
            return None
        ax = self.pick_axis(b, None)
        return self.split_node(b, g, qp, ax, d)
