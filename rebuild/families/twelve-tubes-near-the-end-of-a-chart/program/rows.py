"""rows.py: formulas as lists of nodes with shared parts. The same list is computed with models (models.run), with numpy arrays (evaluate) and
by the compiled Newton step (newton.c); derivatives by the unknowns are formed on the nodes.

A node is ('fv', j) unknown j, ('pv', k) parameter k, ('cst', a, b) the number (a + b i) / 2^SC, ('add', x, y), ('sub', x, y), ('neg', x), ('mul', x, y) or
('smul', k, x) with a whole number k; x and y are numbers of earlier nodes."""


class Rows:
    def __init__(self, ONE):
        self.ONE = ONE
        self.nodes = []
        self.key = {}
        self.dcache = {}

    def mk(self, *t):
        if t in self.key:
            return self.key[t]
        self.nodes.append(t)
        self.key[t] = len(self.nodes) - 1
        return len(self.nodes) - 1

    def fv(self, j):
        return self.mk('fv', j)

    def pv(self, k):
        return self.mk('pv', k)

    def cst(self, a, b=0):
        return self.mk('cst', int(a), int(b))

    def one(self):
        return self.cst(self.ONE, 0)

    def add(self, x, y):
        if x is None:
            return y
        if y is None:
            return x
        return self.mk('add', min(x, y), max(x, y))

    def sub(self, x, y):
        if y is None:
            return x
        if x is None:
            return self.neg(y)
        return self.mk('sub', x, y)

    def neg(self, x):
        return None if x is None else self.mk('neg', x)

    def mul(self, x, y):
        if x is None or y is None:
            return None
        o = self.key.get(('cst', self.ONE, 0))
        if x == o:
            return y
        if y == o:
            return x
        return self.mk('mul', min(x, y), max(x, y))

    def smul(self, k, x):
        if x is None:
            return None
        if k == 1:
            return x
        if k == -1:
            return self.neg(x)
        return self.mk('smul', int(k), x)

    def d(self, x, j):
        """the derivative of node x by the unknown j (None = 0)"""
        kk = (x, j)
        if kk in self.dcache:
            return self.dcache[kk]
        t = self.nodes[x]
        op = t[0]
        if op == 'fv':
            r = self.one() if t[1] == j else None
        elif op in ('pv', 'cst'):
            r = None
        elif op == 'add':
            r = self.add(self.d(t[1], j), self.d(t[2], j))
        elif op == 'sub':
            r = self.sub(self.d(t[1], j), self.d(t[2], j))
        elif op == 'neg':
            r = self.neg(self.d(t[1], j))
        elif op == 'mul':
            r = self.add(self.mul(self.d(t[1], j), t[2]), self.mul(t[1], self.d(t[2], j)))
        elif op == 'smul':
            r = self.smul(t[1], self.d(t[2], j))
        else:
            raise ValueError(op)
        self.dcache[kk] = r
        return r

    def order(self, outs):
        """the nodes that the outputs need, in order"""
        need, stack = set(), list(outs)
        while stack:
            v = stack.pop()
            if v in need:
                continue
            need.add(v)
            t = self.nodes[v]
            if t[0] in ('add', 'sub', 'mul'):
                stack += [t[1], t[2]]
            elif t[0] == 'neg':
                stack.append(t[1])
            elif t[0] == 'smul':
                stack.append(t[2])
        return sorted(need)

    def program(self, outs):
        """(list of nodes with distances to earlier nodes, place of every output)"""
        order = self.order(outs)
        pos = {v: p for p, v in enumerate(order)}
        prog = []
        for p, v in enumerate(order):
            t = self.nodes[v]
            if t[0] in ('fv', 'pv', 'cst'):
                prog.append(t)
            elif t[0] == 'neg':
                prog.append(('neg', p - pos[t[1]]))
            elif t[0] == 'smul':
                prog.append(('smul', t[1], p - pos[t[2]]))
            else:
                prog.append((t[0], p - pos[t[1]], p - pos[t[2]]))
        return prog, [pos[o] for o in outs]

    def evaluate(self, outs, fvals, pvals):
        """the values of the outputs for numpy arrays"""
        val = {}
        for v in self.order(outs):
            t = self.nodes[v]
            op = t[0]
            if op == 'fv':
                r = fvals[t[1]]
            elif op == 'pv':
                r = pvals[t[1]]
            elif op == 'cst':
                r = complex(t[1] / self.ONE, t[2] / self.ONE)
            elif op == 'add':
                r = val[t[1]] + val[t[2]]
            elif op == 'sub':
                r = val[t[1]] - val[t[2]]
            elif op == 'neg':
                r = -val[t[1]]
            elif op == 'mul':
                r = val[t[1]] * val[t[2]]
            elif op == 'smul':
                r = t[1] * val[t[2]]
            val[v] = r
        return [val[o] for o in outs]


class System:
    """n rows in n unknowns with their derivatives"""

    def __init__(self, ONE, n, rows):
        self.B = Rows(ONE)
        self.n = n
        self.F = rows(self.B)
        zero = self.B.cst(0, 0)
        self.J = [[(self.B.d(f, j) if self.B.d(f, j) is not None else zero) for j in range(n)] for f in self.F]
        self.Fprog, self.Fo = self.B.program(self.F)
        self.Jprog, jo = self.B.program([o for row in self.J for o in row])
        self.Jo = [jo[i * n:(i + 1) * n] for i in range(n)]

    def Fnum(self, fv, pv):
        return self.B.evaluate(self.F, fv, pv)

    def Jnum(self, fv, pv):
        v = self.B.evaluate([o for row in self.J for o in row], fv, pv)
        return [v[i * self.n:(i + 1) * self.n] for i in range(self.n)]
