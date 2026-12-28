import os
import sys
_a = list(sys.argv); sys.argv = [_a[0]]
sys.path.insert(0, '@ROOT@/p02/py')
import dz_tree_v26 as D
sys.argv = _a
assert D.JS == [0, 1, 2]


def leaf(r, sgn, W, orders=None):
    D.setw(int(W))
    return D.Box(dict(id='piece', chart='factored_mix1', cls='mix1', box=r['box'], seed=r['seed'], radii=r['radii'], orders=orders or dict(cdeg=8, ydeg=4, gR=12, gM=7), kit=dict(S=64, W=int(W))), [], sgn)
