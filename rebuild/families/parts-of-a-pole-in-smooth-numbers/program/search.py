"""python3 search.py POLE PATH [DEPTH] [PROCESSES]      for instance   python3 search.py RGPK12pn6_2_c7 0d1d2u0d1d2u2u0d2u0d2u1u1u2u2u
How a tree is found: a box that does not close as a leaf (leaf.py) is halved along the axis on which the failing number depends most, until every box
closes.  Straight boxes and slanted boxes (halving.shear) are both tried on random points first, and the way with fewer expected leaves is taken.
Prints: straight or slanted, the number of leaves, and the tree in the form of data/parts.tsv."""
import random
import sys

import fast
import halving as H
import make
import pole as B
import texts
from leaf import leaf
from pole import K, No


def axis(path, w):
    n = [sum(1 for q in path if q[0] == i) for i in range(3)]; return max(range(3), key=lambda i: w[i]) if w and max(w) > 0 else min(range(3), key=lambda i: n[i])


def look(a):
    """-> None for a leaf, else the axis to halve"""
    path, E = a
    try: leaf(E, 9, True); return None
    except No as x: return axis(path, x.args[1] if len(x.args) > 1 else None)


def expected(E0, depth, points=10):
    """the expected number of leaves from random points, None when a point stays open at the depth"""
    rnd = random.Random(11); seen = {}; s = 0.
    for _ in range(points):
        v = [rnd.random() for _ in range(3)]; E, p = E0, ()
        while True:
            if p not in seen: seen[p] = look((p, E))
            a = seen[p]
            if a is None: break
            if len(p) >= depth: return None
            up = v[a] >= .5; v[a] = 2 * v[a] - (1 if up else 0); E = H.envRestr(K, a, up, E); p += ((a, up),)
        s += 2. ** len(p)
    return s / points


def grow(E0, depth, pool):
    """the tree: all open boxes of one depth side by side"""
    todo, ax = [((), E0)], {}
    while todo:
        r = pool.map(look, todo, chunksize=1); nx = []
        for (p, E), a in zip(todo, r):
            ax[p] = a
            if a is not None:
                if len(p) >= depth: raise No('open at ' + ','.join('%d%s' % (i, '+' if u else '-') for i, u in p))
                nx += [(p + ((a, u),), H.envRestr(K, a, u, E)) for u in (False, True)]
        todo = nx
    def spell(p): return '.' if ax[p] is None else '%d' % ax[p] + spell(p + ((ax[p], False),)) + spell(p + ((ax[p], True),))
    sys.setrecursionlimit(10000); return spell(())


if __name__ == '__main__':
    import os
    import re
    from multiprocessing import get_context
    fast.switch_on(); p = make.pole(sys.argv[1]); path = [(int(a), u == 'u') for a, u in re.findall('([012])([ud])', sys.argv[2])]; depth = int(sys.argv[3]) if len(sys.argv) > 3 else 60; n = int(sys.argv[4]) if len(sys.argv) > 4 else os.cpu_count()
    pc, h = B.box(p, path); rec, env = B.record(p, pc, h); E0 = [B.model(t) for t in B.front(env)]; Es = texts.slanted_box(E0, h)[4]
    with get_context('fork').Pool(n) as pool:
        x, y = pool.starmap(expected, [(E0, depth), (Es, depth)]); s = y is not None and (x is None or y < .8 * x); t = grow(Es if s else E0, depth, pool); print('slanted' if s else 'straight', t.count('.'), t, sep='\t')
