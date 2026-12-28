"""Programs: lists of nodes that evaluate polynomials in unknowns ('fv', j) and parameters ('pv', k)."""
import sys

from engine import ONE, READS

sys.setrecursionlimit(60000)          # derivatives go down through long programs


class Builder:
    """collects nodes without repetition; a node is named by its number, None stands for zero"""

    def __init__(self, unknowns):
        self.unknowns = unknowns
        self.nodes = []
        self.key = {}
        self.derivative = {}

    def mk(self, *t):
        if t not in self.key:
            self.nodes.append(t)
            self.key[t] = len(self.nodes) - 1
        return self.key[t]

    def fv(self, j):
        return self.mk('fv', j)

    def pv(self, k):
        return self.mk('pv', k)

    def cst(self, a, b=0):
        return self.mk('cst', int(a), int(b))

    def one(self):
        return self.cst(ONE, 0)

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
        o = self.key.get(('cst', ONE, 0))
        if x == o:
            return y
        if y == o:
            return x
        return self.mk('mul', min(x, y), max(x, y))

    def smul(self, k, x):
        if x is None or k == 1:
            return x
        if k == -1:
            return self.neg(x)
        return self.mk('smul', int(k), x)

    def d(self, x, j):
        """derivative of node x with respect to unknown j"""
        kk = (x, j)
        if kk in self.derivative:
            return self.derivative[kk]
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
        else:
            r = self.smul(t[1], self.d(t[2], j))
        self.derivative[kk] = r
        return r

    def needed(self, outs):
        need, stack = set(), list(outs)
        while stack:
            v = stack.pop()
            if v not in need:
                need.add(v)
                stack += self.reads(v)
        return sorted(need)

    def reads(self, v):
        t = self.nodes[v]
        return READS[t[0]](t) if t[0] in READS else ()

    def emit(self, outs, own=None):
        """the nodes that `outs` need, with references counted backwards, and the places of `outs`.
        own: the nodes from this number on (derivatives) go directly behind the last of the others that they need"""
        order = self.needed(outs)
        if own is not None:
            when = {}
            for v in order:
                when[v] = v if v < own else max([when[x] for x in self.reads(v)], default=0)
            order.sort(key=lambda v: (when[v], v))
        pos = {v: p for p, v in enumerate(order)}
        prog = []
        for p, v in enumerate(order):
            t = self.nodes[v]
            if t[0] in ('add', 'sub', 'mul'):
                t = (t[0], p - pos[t[1]], p - pos[t[2]])
            elif t[0] == 'neg':
                t = ('neg', p - pos[t[1]])
            elif t[0] == 'smul':
                t = ('smul', t[1], p - pos[t[2]])
            prog.append(t)
        return prog, [pos[o] for o in outs]

    def evaluate(self, outs, unknowns, pins):
        """values in floating point (numbers or arrays)"""
        val = {}
        for v in self.needed(outs):
            t = self.nodes[v]
            op = t[0]
            if op == 'fv':
                r = unknowns[t[1]]
            elif op == 'pv':
                r = pins[t[1]]
            elif op == 'cst':
                r = complex(t[1] / ONE, t[2] / ONE)
            elif op == 'add':
                r = val[t[1]] + val[t[2]]
            elif op == 'sub':
                r = val[t[1]] - val[t[2]]
            elif op == 'neg':
                r = -val[t[1]]
            elif op == 'mul':
                r = val[t[1]] * val[t[2]]
            else:
                r = t[1] * val[t[2]]
            val[v] = r
        return [val[o] for o in outs]


def replay(prog, outs, unknowns):
    """a Builder with the nodes of a program, and its outputs there"""
    b, v = Builder(unknowns), []
    for k, n in enumerate(prog):
        op = n[0]
        if op in ('fv', 'pv'):
            v.append(b.mk(op, n[1]))
        elif op == 'cst':
            v.append(b.cst(n[1], n[2]))
        elif op in ('add', 'sub', 'mul'):
            v.append(getattr(b, op)(v[k - n[1]], v[k - n[2]]))
        elif op == 'smul':
            v.append(b.smul(n[1], v[k - n[2]]))
        else:
            v.append(b.neg(v[k - n[1]]))
    return b, [v[o] for o in outs]


def with_derivatives(prog, outs, n):
    """the program with the derivatives with respect to the unknowns 0 .. n - 1, node by node in the order in which Lean's PTM.diffP
    writes them, and the places of the n x n derivatives of `outs` (1 = the zero in front)"""
    out = [('cst', ONE, 0), ('cst', 0, 0)]
    ents = []

    def emit(t):
        out.append(t)
        return len(out) - 1

    def br(p):
        return len(out) - p

    for t in prog:
        op = t[0]
        if op in ('fv', 'pv', 'cst'):
            p = emit(tuple(t))
            ents.append((p, [0 if op == 'fv' and j == t[1] else None for j in range(n)]))
            continue
        x = ents[len(ents) - (t[2] if op == 'smul' else t[1])]
        if op in ('neg', 'smul'):
            head = ('neg',) if op == 'neg' else ('smul', t[1])
            p = emit(head + (br(x[0]),))
            ents.append((p, [None if a is None else emit(head + (br(a),)) for a in x[1]]))
            continue
        y = ents[len(ents) - t[2]]
        p = emit((op, br(x[0]), br(y[0])))
        ds = []
        for a, b in zip(x[1], y[1]):
            if a is None and b is None:
                r = None
            elif op == 'mul':
                r1 = None if a is None else emit(('mul', br(a), br(y[0])))
                r2 = None if b is None else emit(('mul', br(x[0]), br(b)))
                r = r2 if a is None else r1 if b is None else emit(('add', br(r1), br(r2)))
            elif b is None:
                r = a
            elif a is None:
                r = b if op == 'add' else emit(('neg', br(b)))
            else:
                r = emit((op, br(a), br(b)))
            ds.append(r)
        ents.append((p, ds))
    return out, [1 if ents[k][1][j] is None else ents[k][1][j] for k in outs for j in range(n)]
