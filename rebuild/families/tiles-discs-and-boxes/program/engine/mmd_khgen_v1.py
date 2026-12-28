import itertools
import sys

class B:
    def __init__(self):
        self.n, self.ix = [], {}

    def put(self, t):
        if t not in self.ix:
            self.ix[t] = len(self.n)
            self.n.append(t)
        return self.ix[t]

    def fv(self, j): return self.put(('fv', j))
    def pv(self, j): return self.put(('pv', j))
    def one(self): return self.put(('cst',))
    def add(self, a, b): return self.put(('add', a, b))
    def sub(self, a, b): return self.put(('sub', a, b))
    def mul(self, a, b):
        return self.put(('mul', a, b))

    def lean(self, i):
        t = self.n[i]
        if t[0] == 'cst':
            return '.cst 1152921504606846976 0'
        if t[0] in ('fv', 'pv'):
            return '.%s %d' % t
        return '.%s %d %d' % (t[0], i - t[1], i - t[2])

    def tree(self, i):
        t = self.n[i]
        if t[0] == 'cst':
            return '(.cst 1152921504606846976 0)'
        if t[0] in ('fv', 'pv'):
            return '(.%s %d)' % t
        return '(.%s %s %s)' % (t[0], self.tree(t[1]), self.tree(t[2]))

def prog(p12, p13, p23):
    b = B()
    x, y = b.fv(0), b.fv(1)
    z = [b.fv(2), b.fv(3), b.fv(4)]
    m1, m2, m3, U2, U3 = [b.pv(k) for k in range(5)]
    one = b.one()
    P = (p12, p13, p23)
    sq = [b.mul(v, v) for v in z]
    cu = [b.mul(v, w) for v, w in zip(sq, z)]
    den = lambda k: cu[k] if P[k] else None
    mm = lambda *v: __import__('functools').reduce(lambda p, q: q if p is None else (p if q is None else b.mul(p, q)), v, None)
    oth = [mm(*[den(j) for j in range(3) if j != k]) for k in range(3)]
    H = [mm(None if P[k] else cu[k], oth[k]) for k in range(3)]
    G = [mm(sq[k] if P[k] else z[k], oth[k]) for k in range(3)]
    Z = mm(*[den(j) for j in range(3)])
    x3, y3 = b.mul(b.mul(x, x), x), b.mul(b.mul(y, y), y)
    e2, e3, e23 = b.sub(U2, one), b.sub(U3, one), b.sub(U2, U3)
    X3 = b.sub(one, x3)
    a0 = b.mul(U3, X3)
    A = mm(a0, Z)
    t12, t13, t23 = mm(b.mul(e2, x3), H[0]), mm(b.mul(e3, y3), H[1]), mm(b.mul(e23, b.mul(x3, y3)), H[2])
    N = b.mul(m3, b.sub(b.sub(t12, t13), t23))
    w = b.mul(m3, U2)
    D = b.sub(b.mul(w, b.add(b.mul(x3, t13), t23)), b.mul(t12, b.add(w, b.mul(m2, a0))))
    lin = b.add(b.add(m1, b.mul(m2, x)), b.mul(m3, y))
    m12, m13, m23 = b.mul(m1, m2), b.mul(m1, m3), b.mul(m2, m3)
    g = b.add(b.add(b.mul(m12, b.mul(x, G[0])), b.mul(m13, b.mul(y, G[1]))), b.mul(m23, b.mul(b.mul(x, y), G[2])))
    E = b.add(b.mul(a0, g), b.mul(N, lin))
    S = b.add(b.add(m12, m13), m23)
    return b, [A, N, D, E, S]

def compact(b, outs):

    use, st = set(), list(outs)
    while st:
        i = st.pop()
        if i in use:
            continue
        use.add(i)
        if b.n[i][0] in ('add', 'sub', 'mul'):
            st += list(b.n[i][1:])
    c, mp = B(), {}
    for i in sorted(use):
        t = b.n[i]
        mp[i] = c.put(t if t[0] in ('fv', 'pv', 'cst') else (t[0], mp[t[1]], mp[t[2]]))
    return c, [mp[o] for o in outs]

def all_progs():
    R = {}
    for p in itertools.product((False, True), repeat=3):
        b, o = prog(*p)
        R[p] = compact(b, o)
    return R

if __name__ == '__main__':
    R = all_progs()
    tf = lambda v: 'true' if v else 'false'
    L = ['def KH (p12 p13 p23 : Bool) : List Node :=', '  match p12, p13, p23 with']
    for p, (b, o) in R.items():
        L.append('  | %s => [%s]' % (', '.join(map(tf, p)), ', '.join(b.lean(i) for i in range(len(b.n)))))
    L += ['', '/-- the nodes of `A, N, D, E, S` -/', 'def oH (p12 p13 p23 : Bool) : List Nat :=', '  match p12, p13, p23 with']
    for p, (b, o) in R.items():
        L.append('  | %s => [%s]' % (', '.join(map(tf, p)), ', '.join(map(str, o))))
    open(sys.argv[1], 'w').write('\n'.join(L) + '\n')
    T = []
    for p, (b, o) in R.items():
        s = ''.join('t' if v else 'f' for v in p)
        for nm, i in zip('ANDES', o):
            T.append('theorem %s_%s : symAt (PD.KH %s) %d = %s := by decide +kernel' % (nm, s, ' '.join(map(tf, p)), i, b.tree(i)))
    open(sys.argv[2], 'w').write('\n'.join(T) + '\n')
    print({''.join('t' if v else 'f' for v in p): (len(b.n), o) for p, (b, o) in R.items()}, sum(len(t) for t in T))
