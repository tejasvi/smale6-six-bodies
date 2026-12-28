"""known_tree.py: the trees of boxes as they were found. A tree is a string in preorder: u, C or t = the box is halved along that axis, a dot = a piece. The pieces are computed and tested as in the search;
only the tries that failed, and the choice of the axis, are left out."""
import importlib

def boxes(B, cuts):
    """B = a search program for single boxes (ea_par_*); cuts() gives the string of the box that is being closed"""
    X = B.X; P = X.P
    def tree(T0, sd, pcs, maxp, st):
        w = iter(cuts())
        def go(box):
            key = tuple(box); q = st['sub'].get(key) or (T0 if list(box) == list(T0.box) else P.sub(T0, box)); st['sub'][key] = q; a = next(w)
            if a == '.':
                d = X.phase(q, sd)
                if d is None: d, y = X.xpiece(q, sd)
                if d is None: st['why'] = str(y); raise X.Stop
                pcs.append((q, d, sd)); return ('leaf', len(pcs) - 1)
            i = 'uCt'.index(a); c, h = box[2 * i], box[2 * i + 1]; r = (h + 1) // 2; e = h - r; o = []
            for s in (-1, 1): b = list(box); b[2 * i], b[2 * i + 1] = c + s * e, r; o.append((c + s * e, r, go(b)))
            return (a, (o[0][0], r), (o[1][0], r), o[0][2], o[1][2])
        return go(list(T0.box))
    X.tree = tree
    if hasattr(B, 'ftree'): B.ftree = lambda *a: True

def spread(box, w):
    """box -> letter, and box -> string of its finer tube, for the string w read from its beginning; r = a finer tube is made in this box, its own tree follows"""
    at, inner = {}, {}; w = iter(w)
    def go(box, deep):
        a = next(w)
        if deep: deep.append(a)
        else: at[tuple(box)] = a
        if a in 'uCt':
            i = 'uCt'.index(a); c, h = box[2 * i], box[2 * i + 1]; r = (h + 1) // 2; e = h - r
            for s in (-1, 1): b = list(box); b[2 * i], b[2 * i + 1] = c + s * e, r; go(b, deep)
        elif a == 'r': d = ['']; go(box, d); inner[tuple(box)] = ''.join(d)
    go(list(box), None); return at, inner

def tubes(B, trees, apart):
    """B = a search program for whole tubes (ea_cbatch_*); trees[tube, side] = 'T' + string: pieces of the tube itself, or 'C' + string: finer tubes (r) and pieces p; apart = tubes whose two sides were searched
    one after the other. The functions of the program are watched: on a box that was halved every test answers no, and the axis is given."""
    X = B.X; M = X if hasattr(X, 'tree') else X.X3; RF = importlib.import_module('ea_ref_v1'); big = 10 ** 6; now = dict(tube=None, box=None, tree=None); old = {}; MAP = {}
    def level(T, s):                                    # the tree of the whole tube on this side
        k = T.name, s
        if k not in MAP: w = trees.get(k); MAP[k] = ({}, {}) if w is None or w[0] != 'C' else spread(now['whole'][T.name], w[1:])
        return MAP[k]
    def letter(q, s, box=None): return (now['tree'] if now['tree'] is not None else level(q, s)[0]).get(tuple(q.box if box is None else box))
    def phase(q, s): return old['phase'](q, s) if letter(q, s) in (None, 'p', '.') else None
    def cone(q): return old['cone'](q) if letter(q, None) == '.' else (None, 'known')
    def xpiece(q, s): return old['xpiece'](q, s) if letter(q, s) == '.' else (None, 'known')
    def axis(q, box):
        L = [now['tree'].get(tuple(box))] if now['tree'] is not None else [level(q, s)[0].get(now['box']) for s in (0, 1)]; a = next(a for a in L if a and a in 'uCt'); return 'uCt'.index(a)
    def hot(q, *a): w = [0.] * 3; w[axis(q, q.box)] = 1.; return w
    def look(T0, box, *a): return axis(T0, box)
    def make(T0, box):
        now['tube'], now['box'] = T0.name, tuple(box)
        return old['make'](T0, box) if any(level(T0, s)[0].get(tuple(box)) == 'r' for s in (0, 1)) else (None, 'known')
    def raxis(T0, box): now['tube'], now['box'] = T0.name, tuple(box); w = [0.] * 3; w[axis(T0, box)] = 1.; return w
    def tree(T0, s, pcs, maxp, st):
        w = trees.get((T0.name, s))
        if w is None: raise M.Stop
        if w[0] == 'T': m = spread(T0.box, w[1:])[0]
        elif now['tube'] == T0.name and now['box'] in level(T0, s)[1]: m = spread(T0.box, level(T0, s)[1][now['box']])[0]
        else: raise M.Stop
        now['tree'] = m
        try: return old['tree'](T0, s, pcs, big, st)
        finally: now['tree'] = None
    def cover(T0, sides, maxl, st):
        if len(sides) > 1 and T0.name in apart: raise X.Many('one after the other')
        return old['cover'](T0, sides, big, st)
    def text(T0, *a, **k): now.setdefault('whole', {})[T0.name] = list(T0.box); now['tube'] = now['box'] = None; return old['tube_text'](T0, *a, **k)
    for m, n, f in [(M, 'phase', phase), (M, 'cone', cone), (M, 'xpiece', xpiece), (M, 'tree', tree), (X, 'cover', cover), (X, 'tube_text', text), (RF, 'make', make)]:
        if hasattr(m, n): old[n] = getattr(m, n); setattr(m, n, f)
    RF.axis = raxis
    for m in {id(m): m for m in [M, X] + [getattr(X, n) for n in ('C', 'X3', 'XW', 'OTH', 'H8') if hasattr(X, n)] + [getattr(M, n) for n in ('C', 'OTH') if hasattr(M, n)]}.values():
        if hasattr(m, 'weights'): m.weights = hot
        for n in ('look', 'lookx'):
            if hasattr(m, n): setattr(m, n, look)
        for n in ('TM', 'DEEP', 'DBOX'):
            if hasattr(m, n): setattr(m, n, big if n == 'TM' else 99)
    if hasattr(X, 'wts'): X.wts = hot
