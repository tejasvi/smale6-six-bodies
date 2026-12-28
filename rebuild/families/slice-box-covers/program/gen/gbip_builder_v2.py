import os, importlib.util
HERE = os.path.dirname(os.path.abspath(__file__))

def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m
CQ = _load('slice_cover_q_v2', os.path.join(HERE, 'gbk', 'slice_cover_q_v2.py'))
CV = CQ.CV
L = CV.L

class PickMixin:

    def setup_pick(self, mode, root):
        self.pick_mode = mode
        self.pick_root = root
        self.pick_ex = float(mode[5:]) if mode.startswith('sensw') and len(mode) > 5 else 1.0

    def pick_axis(self, b, sens):
        base = CV.Builder.pick_axis(self, b, sens)
        if self.pick_mode == 'base' or sens is None:
            return base
        r = self.pick_root
        w = [(b[2 * j + 1] - b[2 * j]) / (r[2 * j + 1] - r[2 * j]) for j in range(4)]
        wa = b[1] - b[0]
        ws = b[3] - b[2]
        wr = b[5] - b[4]
        wi = b[7] - b[6]
        wp = max(wr, wi)
        if wp >= 8 * max(wa, ws, 1):
            return base
        cand = [sens[0], sens[1], sens[2] * wr / max(wp, 1), sens[2] * wi / max(wp, 1)]
        mw = max(w)
        cand = [cand[j] * (w[j] / mw) ** self.pick_ex for j in range(4)]
        return max(range(4), key=lambda j: cand[j])

    def _fail(self, why, b, d):
        if self.budget is not None:
            return None
        self.fails.append({'why': why, 'box': list(b), 'depth': d})
        if len(self.fails) >= self.max_fails:
            self.nleaf = self.max_leaves + 1
        return ('FAIL', list(b))

class BuilderPF(PickMixin, CV.Builder):

    def __init__(self, chart, root, pick='base', maxd=30, max_leaves=10 ** 7, npiece=40, max_fails=64):
        CV.Builder.__init__(self, chart, maxd=maxd, use_outQ0=True, max_leaves=max_leaves, npiece=npiece)
        self.fails = []
        self.max_fails = max_fails
        self.setup_pick(pick, root)

    def build(self, b, gctx=None, qp=None, d=0):
        if self.nleaf > self.max_leaves:
            return None
        pg = self.pg
        if CV.outside_disk(b[4], b[5], b[6], b[7], CV.RP_I):
            self.count('outDisk')
            return ('outDisk',)
        g = gctx
        if g is None:
            gval, gok = CV.geom_eval(pg, *b[0:4])
            if not gok:
                if d >= self.maxd:
                    return self._fail('geom', b, d)
                ax = 0 if b[1] - b[0] >= b[3] - b[2] else 1
                return self.split_node(b, None, qp, ax, d)
            g = gval
        pval = CV.P_eval(pg, g, *b[4:8])
        Q3 = pval[pg.out['Q3'].uid]
        if self.use_outQ0 and Q3.ok and (L.pHi(Q3) <= CV.RQ3_N):
            self.count('outQ0')
            return ('outQ0',)
        if Q3.ok and qp is not None:
            return self.branch_node(b, g, pval, Q3, qp, d)
        sens = None
        if Q3.ok and L.pLo(Q3) > 0:
            seed = CV.seed_of_Q3(Q3)
            if seed is not None:
                r0, ok = CV.cbrt_cert(Q3, seed)
                if ok:
                    brs = [r0, L.pTighten(L.pMulW3(r0)), L.pTighten(L.pMulW3Sq(r0))]
                    if brs[1].ok and brs[2].ok:
                        kk = [CV.kill_try(pg, pval, Qb) for Qb in brs]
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
                                    t = self.branch_node(b, g, pval, Q3, CV.qBallOf(brs[j]), d)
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
                                t = self.branch_node(b, g, pval, Q3, CV.qBallOf(brs[j]), d)
                                if t is None:
                                    return None
                                subs.append(t)
                            return ('branch3', seed, subs[0], subs[1], subs[2])
        if d >= self.maxd:
            return self._fail('depth', b, d)
        ax = self.pick_axis(b, sens)
        return self.split_node(b, g, qp, ax, d)

class BuilderQF(PickMixin, CQ.BuilderQ):

    def __init__(self, chart, root, pick='base', maxd=30, max_leaves=10 ** 7, npiece=40, max_fails=64):
        CQ.BuilderQ.__init__(self, chart, maxd=maxd, max_leaves=max_leaves, npiece=npiece)
        self.fails = []
        self.max_fails = max_fails
        self.setup_pick(pick, root)

    def build(self, b, gctx=None, qp=None, d=0):
        if self.nleaf > self.max_leaves:
            return None
        pg = self.pg
        if CV.outside_disk(b[4], b[5], b[6], b[7], CQ.RQ_I):
            self.count('outDisk')
            return ('outDisk',)
        g = gctx
        if g is None:
            gval, gok = CV.geom_eval(pg, *b[0:4])
            if not gok:
                if d >= self.maxd:
                    return self._fail('geom', b, d)
                ax = 0 if b[1] - b[0] >= b[3] - b[2] else 1
                return self.split_node(b, None, qp, ax, d)
            g = gval
        q = CQ.qvar(b)
        p3 = CQ.p3Q(pg, g, q)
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
            return self._fail('depth', b, d)
        ax = self.pick_axis(b, sens)
        return self.split_node(b, g, qp, ax, d)

def has_fail(t):
    st = [t]
    while st:
        x = st.pop()
        if x[0] == 'FAIL':
            return True
        if x[0] == 'split':
            st.append(x[2])
            st.append(x[3])
        elif x[0] == 'geomB':
            st.append(x[1])
        elif x[0] == 'stepQ':
            st.append(x[2])
        elif x[0] == 'branch3':
            st += [x[2], x[3], x[4]]
    return False
