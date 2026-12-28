import os
import sys
import time

os.environ.setdefault('K1_DO', '99')
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import k1_tree_v9o as Q
TR, T, Stop = Q.TR, Q.T, Q.Stop
DO0 = int(os.environ['K1_DO'])


class LiftS(Q.LiftO):
    def __init__(self, rec, lift, lim=300.0, dmax=22):
        self.start = [(int(a), bool(h)) for a, h in rec.get('start') or []]
        self.do = DO0 + len(self.start)
        super().__init__(rec, lift, lim, dmax)

    def top(self, path, kit):
        Q.DO = self.do
        if len(path) >= self.dmax and self.do > self.dmax:
            t = self.easy(kit, path)
            if t:
                return t
            node = dict(depth=len(path)); f = self.fresh(path)
            t = self.close(f[1] if f else kit, node)
            if t:
                self.store(path, f[0] if f else None, t); return None
            raise Stop('depth at %s: %s' % (TR.name(path), str(node.get('lab'))[:200]))
        if self.do > self.dmax:
            return super().top(path, kit)
        if time.time() - self.t0 > self.lim:
            return self.late(path)
        try:
            return super().top(path, kit)
        except Stop as ex:
            if 'time' not in str(ex):
                raise
            return self.late(path)

    def late(self, path):
        self.left.append(dict(path=[[a, bool(b)] for a, b in path], rec=None, lab='time', places=self.places(path), vol=2.0 ** -len(path)))
        return None

    def solve(self):
        self.left = []; why = None
        kit = self.kit0
        for a, h in self.start:
            kit = (kit[0], kit[1], T.kid(kit[0], kit[2], a, h))
        try:
            t = self.top(list(self.start), kit)
            if t:
                self.store(self.start, None, t)
        except Stop as ex:
            why = str(ex)
        vol = sum(x['vol'] for x in self.left)
        if why is None and self.left:
            why = 'left open %d pieces, volume %.4f' % (len(self.left), vol)
        return dict(ok=why is None, why=why, parts=self.pieces, open=self.left, volopen=vol, n=len(self.pieces), stats=dict(self.st, left=len(self.left)), W=self.W, al=TR.ONE, region=None,
                    secs=round(time.time() - self.t0, 1), places=len(self.X), start=[[a, h] for a, h in self.start])


TR.Lift = LiftS

if __name__ == '__main__':
    TR.main()
