import os
import sys
_a = list(sys.argv); sys.argv = [_a[0]]
sys.path.insert(0, '@ROOT@/p05/py')
import dz_tree_v26 as D
sys.argv = _a
assert D.JS == [0, 1, 2]


def full(r, W, orders=None):
    return dict(id='piece', chart='factored_mix1', cls='mix1', box=r['box'], seed=r['seed'], radii=r['radii'], orders=orders or dict(cdeg=8, ydeg=4, gR=12, gM=7), kit=dict(S=64, W=int(W)))


def leaf(r, sgn, W, orders=None):
    D.setw(int(W)); return D.Box(full(r, W, orders), [], sgn)


def tree(r, sgn, W, depth, nodes, first=None, orders=None):
    D.setw(int(W)); rec = full(r, W, orders); n = [0]

    def go(p, d, b=None):
        if b is None:
            if n[0] >= nodes: return None
            n[0] += 1; b = D.Box(rec, [list(q) for q in p], sgn, None, 0)
        if b.kind: return '.leaf', [b]
        if d == 0: return None
        c = [sum(1 for q in p if q[0] == a) for a in range(3)]
        ax = max(range(3), key=lambda a: float(b.share[a]) - 0.05 * c[a]) if b.share is not None else min(range(3), key=lambda a: (c[a], a))
        kids = [D.Box(rec, [list(q) for q in p] + [[ax, h]], sgn, None, 0) for h in (0, 1)]; n[0] += 2
        order = sorted((0, 1), key=lambda h: (kids[h].kind is not None, (kids[h].sc if kids[h].sc is not None else -99)))
        out = [None, None]
        for h in order:
            out[h] = go(p + [[ax, h]], d - 1, kids[h])
            if out[h] is None: return None
        return '(.node %d %s %s)' % (ax, out[0][0], out[1][0]), out[0][1] + out[1][1]
    return go([], depth, first)
