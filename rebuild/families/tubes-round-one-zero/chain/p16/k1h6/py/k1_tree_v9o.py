import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import k1_tree_v9p as P
M, TR, T, K, G = P.M, P.TR, P.T, P.K, P.M.G
DO = int(os.environ.get('K1_DO', '8'))
Stop = TR.Stop


class LiftO(P.LiftP):
    def store(self, path, r, t):
        self.pieces.append(dict(path=[[a, bool(b)] for a, b in path], rec={k: r[k] for k in ('box', 'seed', 'radii')} if r is not None else None, tree=t))

    def top(self, path, kit):
        self.tick(path)
        t = self.easy(kit, path)
        if t:
            return t
        KM, O, env = kit
        node = dict(depth=len(path))
        pl = self.places(path)
        f = self.fresh(path) if path else None
        if f is not None and not pl:
            r, k2 = f; n0 = dict(self.st)
            t = self.mtree(path, k2, M.MT)
            if t:
                self.store(path, r, t); return None
            self.st.update({k: v for k, v in n0.items() if k not in ('nodes', 'maxdep')})
        if pl or len(path) >= min(9, DO):
            if not path or f is None:
                t = self.close(kit, node)
                if t:
                    return t
            if f is not None:
                r, k2 = f; n0 = dict(self.st); n2 = dict(depth=len(path))
                t = self.easy(k2, path) or self.close(k2, n2)
                if not t and self.err(n2) < 0.02:
                    try:
                        ax = self.axis(n2, path)
                        t = '(.node %d %s %s)' % ((ax,) + tuple(self.tree(path + [(ax, h)], (k2[0], k2[1], T.kid(k2[0], k2[2], ax, h)), 1) for h in (False, True)))
                    except Stop as ex:
                        if 'time' in str(ex):
                            raise
                        t = None
                if t:
                    self.store(path, r, t); return None
                self.st.update({k: v for k, v in n0.items() if k not in ('nodes', 'maxdep')})
                node = n2 if n2.get('inp') or n2.get('lab') else node
        if len(path) >= DO:
            self.left.append(dict(path=[[a, bool(b)] for a, b in path], rec=None if f is None else {k: f[0][k] for k in ('box', 'seed', 'radii')}, lab=str(node.get('lab'))[:160], places=pl, vol=2.0 ** -len(path)))
            return None
        if 'M' not in node:
            R = G.run9(KM, O, env, G.dfm_steps(self.sgn))
            if R is not None:
                node['M'] = K.tm_of(O, R[1], R[2], 27)
        ax = self.axis(node, path, True)
        k, kl = len(self.pieces), len(self.left)
        ts = [(self.top(path + [(ax, h)], (KM, O, T.kid(KM, env, ax, h))), path + [(ax, h)]) for h in (False, True)]
        if ts[0][0] and ts[1][0] and len(self.pieces) == k and len(self.left) == kl:
            return '(.node %d %s %s)' % (ax, ts[0][0], ts[1][0])
        for t, p in ts:
            if t:
                self.store(p, None, t)
        return None

    def solve(self):
        self.left = []
        why = None
        try:
            t = self.top([], self.kit0)
            if t:
                self.store([], None, t)
        except Stop as ex:
            why = str(ex)
        vol = sum(x['vol'] for x in self.left)
        if why is None and self.left:
            why = 'left open %d pieces, volume %.4f' % (len(self.left), vol)
        return dict(ok=why is None, why=why, parts=self.pieces, open=self.left, volopen=vol, n=len(self.pieces), stats=dict(self.st, left=len(self.left)), W=self.W, al=TR.ONE, region=None,
                    secs=round(time.time() - self.t0, 1), places=len(self.X))


TR.Lift = LiftO

if __name__ == '__main__':
    TR.main()
