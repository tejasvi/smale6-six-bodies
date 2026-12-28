import os
import sys

sys.path.insert(0, os.environ.get('K1_KIT', '@ROOT@/p34/k1kit_v7'))
import k1_tree_v9 as TR
T, K, G = TR.T, TR.K, TR.G
MT = int(os.environ.get('K1_MT', '3'))
BASE = TR.Lift


class LiftM(BASE):
    def fresh(self, path):
        f = BASE.fresh(self, path)
        if f is not None and not f[0].get('contB', True):
            self.st['certs'] -= 1
            return None
        return f

    def mtree(self, path, kit, left):
        self.tick(path)
        t = self.easy(kit, path)
        if t:
            return t
        if left <= 0 or len(path) >= self.dmax:
            return None
        KM, O, env = kit
        R = G.run9(KM, O, env, G.dfm_steps(self.sgn))
        if R is None:
            return None
        ax = self.axis(dict(M=K.tm_of(O, R[1], R[2], 27)), path)
        ts = []
        for h in (False, True):
            t = self.mtree(path + [(ax, h)], (KM, O, T.kid(KM, env, ax, h)), left - 1)
            if t is None:
                return None
            ts.append(t)
        return '(.node %d %s %s)' % (ax, ts[0], ts[1])

    def top(self, path, kit):
        if path and len(path) < 9 and not self.places(path) and self.reg_axis(path) is None:
            t0 = self.easy(kit, path)
            if t0:
                self.tick(path)
                return t0
            f = self.fresh(path)
            if f is not None:
                r, k2 = f
                n0 = dict(self.st)
                t = self.mtree(path, k2, MT)
                if t:
                    self.pieces.append(dict(path=[[a, bool(b)] for a, b in path], rec={k: r[k] for k in ('box', 'seed', 'radii')}, tree=t))
                    return None
                self.st.update(n0, certs=n0['certs'] - 1, nodes=self.st['nodes'], maxdep=max(n0['maxdep'], self.st['maxdep']))
        return BASE.top(self, path, kit)


TR.Lift = LiftM

if __name__ == '__main__':
    TR.main()
