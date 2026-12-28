"""a small language for straight-line programs"""
class B:

    def __init__(self, ONE, nf):
        self.ONE = ONE
        self.nf = nf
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

    def bv(self, i):
        return self.mk('bv', i)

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
        if x is None:
            return None
        return self.mk('neg', x)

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

    def rcp(self, x, r):
        return self.mk('rcp', x, int(r))

    def pow(self, x, k):
        r = x
        for _ in range(k - 1):
            r = self.mul(r, x)
        return r

    def d(self, x, j):
        kk = (x, j)
        if kk in self.dcache:
            return self.dcache[kk]
        t = self.nodes[x]
        op = t[0]
        if op == 'fv':
            r = self.one() if t[1] == j else None
        elif op in ('pv', 'bv', 'cst'):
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

    def emit(self, outs):
        need = set()
        stack = [o for o in outs if o is not None]
        while stack:
            v = stack.pop()
            if v in need:
                continue
            need.add(v)
            t = self.nodes[v]
            if t[0] in ('add', 'sub', 'mul'):
                stack += [t[1], t[2]]
            elif t[0] in ('neg', 'rcp'):
                stack.append(t[1])
            elif t[0] == 'smul':
                stack.append(t[2])
        order = sorted(need)
        pos = {v: p for p, v in enumerate(order)}
        prog = []
        for p, v in enumerate(order):
            t = self.nodes[v]
            op = t[0]
            if op in ('fv', 'pv', 'bv'):
                prog.append((op, t[1]))
            elif op == 'cst':
                prog.append(('cst', t[1], t[2]))
            elif op in ('add', 'sub', 'mul'):
                prog.append((op, p - pos[t[1]], p - pos[t[2]]))
            elif op == 'neg':
                prog.append(('neg', p - pos[t[1]]))
            elif op == 'smul':
                prog.append(('smul', t[1], p - pos[t[2]]))
            elif op == 'rcp':
                prog.append(('rcp', p - pos[t[1]], t[2]))
        return prog, pos

    def evaluate(self, outs, fvals, pvals, bvals):
        import numpy as np
        need = set()
        stack = [o for o in outs if o is not None]
        while stack:
            v = stack.pop()
            if v in need:
                continue
            need.add(v)
            t = self.nodes[v]
            if t[0] in ('add', 'sub', 'mul'):
                stack += [t[1], t[2]]
            elif t[0] in ('neg', 'rcp'):
                stack.append(t[1])
            elif t[0] == 'smul':
                stack.append(t[2])
        val = {}
        for v in sorted(need):
            t = self.nodes[v]
            op = t[0]
            if op == 'fv':
                r = fvals[t[1]]
            elif op == 'pv':
                r = pvals[t[1]]
            elif op == 'bv':
                r = bvals[t[1]]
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
            elif op == 'rcp':
                r = 1 / val[t[1]]
            val[v] = r
        return [val[o] if o is not None else 0 for o in outs]
