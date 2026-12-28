"""slopes.py: first and second slopes of the equations of a chart, as trees.

Variables 0 1 2 are the parameters, 3 .. 8 the unknowns.  The slope of f by the unknown j is the tree g with  f(x) - f(y) = sum_j g_j(x, y) (x_j - y_j);
the variables of the second point have the numbers 9 .. 17.  Second slopes are the slopes of these trees, their second pair of points has the numbers 18 .. 35."""
SC = 1 << 80
ZERO, ONE = ('cst', 0, 0), ('cst', SC, 0)


def slope_maker(shift_by):
    occ_, shift_ = {}, {}

    def occ(j, e):
        k = j, id(e)
        r = occ_.get(k)
        if r is None:
            t = e[0]
            r = False if t == 'cst' else e[1] == j if t == 'var' else occ(j, e[1]) if t in ('neg', 'conj') else occ(j, e[1]) or occ(j, e[2])
            occ_[k] = r
        return r

    def shift(e):
        r = shift_.get(id(e))
        if r is None:
            t = e[0]
            r = e if t == 'cst' else ('var', e[1] + shift_by) if t == 'var' else (t, shift(e[1])) if t in ('neg', 'conj') else (t, shift(e[1]), shift(e[2]))
            shift_[id(e)] = r
        return r

    def slope(j, e, memo):
        r = memo.get(id(e))
        if r is None:
            t = e[0]
            if t in ('cst', 'conj') or not occ(j, e):
                r = ZERO
            elif t == 'var':
                r = ONE
            elif t in ('add', 'sub'):
                r = t, slope(j, e[1], memo), slope(j, e[2], memo)
            elif t == 'neg':
                r = t, slope(j, e[1], memo)
            else:
                x, y = e[1], e[2]
                if occ(j, x) and occ(j, y):
                    r = 'add', ('mul', slope(j, x, memo), y), ('mul', shift(x), slope(j, y, memo))
                elif occ(j, x):
                    r = 'mul', slope(j, x, memo), y
                else:
                    r = 'mul', shift(x), slope(j, y, memo)
            memo[id(e)] = r
        return r
    return slope


def first(F):
    """6 x 6 trees"""
    s = slope_maker(9)
    out = []
    for f in F:
        out.append([s(3 + j, f, {}) for j in range(6)])
    return out


def order(roots):
    """nodes below the roots, children first, each object once; number of every node"""
    o, index, seen = [], {}, set()
    for r in roots:
        st = [(r, False)]
        while st:
            e, done = st.pop()
            if done:
                index[id(e)] = len(o)
                o.append(e)
            elif id(e) not in seen:
                seen.add(id(e))
                st.append((e, True))
                st += [(x, False) for x in reversed(e[1:]) if isinstance(x, tuple)]
    return o, index


LETTER = {'cst': 'C', 'var': 'V', 'add': 'A', 'sub': 'S', 'mul': 'M', 'neg': 'N', 'conj': 'J'}


def lines(o, index):
    return ['%s %s' % (LETTER[e[0]], ' '.join(str(index[id(x)] if isinstance(x, tuple) else x) for x in e[1:])) for e in o]


class Second:
    """second slopes T[jj][c][b] by the unknowns jj of both points, as one graph"""
    def __init__(self, S):
        s = slope_maker(18)
        self.jlist = [3 + j for j in range(6)] + [12 + j for j in range(6)]
        T = {}
        for jj in self.jlist:
            memo = {}
            T[jj] = [[s(jj, S[c][b], memo) for b in range(6)] for c in range(6)]
        self.T = T
        self.nodes, ix = order([T[jj][c][b] for jj in self.jlist for c in range(6) for b in range(6)])
        self.lines = lines(self.nodes, ix)
        self.entry = [ix[id(T[jj][c][b])] for jj in self.jlist for c in range(6) for b in range(6)]
