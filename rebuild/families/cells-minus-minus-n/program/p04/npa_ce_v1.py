import sys
SC = 2 ** 80
sys.setrecursionlimit(1000000)

def load(x, H):
    op = x[0]
    if op == 'cst':
        key = ('cst', int(x[1]), int(x[2]))
        node = key
    elif op == 'var':
        key = ('var', int(x[1]))
        node = key
    elif op in ('neg', 'conj'):
        a = load(x[1], H)
        key = (op, id(a))
        node = (op, a)
    elif op in ('add', 'sub', 'mul'):
        a = load(x[1], H)
        b = load(x[2], H)
        key = (op, id(a), id(b))
        node = (op, a, b)
    else:
        raise ValueError(op)
    got = H.get(key)
    if got is not None:
        return got[0]
    H[key] = (node,)
    return node

def to_json(e):
    op = e[0]
    if op in ('cst', 'var'):
        return list(e)
    if op in ('neg', 'conj'):
        return [op, to_json(e[1])]
    return [op, to_json(e[1]), to_json(e[2])]

def size(e, seen=None):
    if seen is None:
        seen = set()
    if id(e) in seen:
        return 0
    seen.add(id(e))
    op = e[0]
    if op in ('cst', 'var'):
        return 1
    if op in ('neg', 'conj'):
        return 1 + size(e[1], seen)
    return 1 + size(e[1], seen) + size(e[2], seen)

def cst(z):
    z = complex(z)
    return ('cst', int(round(z.real * SC)), int(round(z.imag * SC)))

class CEx:
    __slots__ = ('e',)

    def __init__(self, e):
        self.e = e

    @staticmethod
    def _w(o):
        if isinstance(o, CEx):
            return o
        assert isinstance(o, int), 'only integer constants (use CEx(cst(z)) for others)'
        return CEx(('cst', o * SC, 0))

    def __add__(self, o):
        return CEx(('add', self.e, CEx._w(o).e))

    def __radd__(self, o):
        return CEx(('add', CEx._w(o).e, self.e))

    def __sub__(self, o):
        return CEx(('sub', self.e, CEx._w(o).e))

    def __rsub__(self, o):
        return CEx(('sub', CEx._w(o).e, self.e))

    def __mul__(self, o):
        return CEx(('mul', self.e, CEx._w(o).e))

    def __rmul__(self, o):
        return CEx(('mul', CEx._w(o).e, self.e))

    def __neg__(self):
        return CEx(('neg', self.e))

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 1
        r = self
        for _ in range(n - 1):
            r = r * self
        return r

def var(i):
    return CEx(('var', i))
I_CE = CEx(('cst', 0, SC))

def feval(e, env, memo=None):
    if memo is None:
        memo = {}
    k = id(e)
    if k in memo:
        return memo[k]
    op = e[0]
    if op == 'cst':
        r = complex(e[1], e[2]) / SC
    elif op == 'var':
        r = complex(env[e[1]])
    elif op == 'add':
        r = feval(e[1], env, memo) + feval(e[2], env, memo)
    elif op == 'sub':
        r = feval(e[1], env, memo) - feval(e[2], env, memo)
    elif op == 'mul':
        r = feval(e[1], env, memo) * feval(e[2], env, memo)
    elif op == 'neg':
        r = -feval(e[1], env, memo)
    elif op == 'conj':
        r = feval(e[1], env, memo).conjugate()
    else:
        raise ValueError(op)
    memo[k] = r
    return r
