"""the equations of a chart as a straight-line program, the way the Lean texts hold them

An instruction is a tuple: ('var', i), ('cst', re, im), ('cstD', re, im, e) = (re + i im) / 2^e, ('add' | 'sub' | 'mul', a, b), ('neg', a), ('kmul', a, re, im);
a, b are numbers of earlier lines.  A chart file (rows_kprime_v1.py) computes with ordinary + - *; called with Reg objects in place of numbers it writes its own program."""
import importlib.util


class Prog:
    def __init__(self):
        self.ins, self.cache = [], {}

    def emit(self, t):
        self.ins.append(t)
        return len(self.ins) - 1

    def once(self, key):
        if key not in self.cache: self.cache[key] = self.emit(key)
        return self.cache[key]

    def var(self, i): return self.emit(('var', i))
    def cst(self, kr, ki=0): return self.once(('cst', kr, ki))
    def cstD(self, kr, ki, e): return self.once(('cstD', kr, ki, e))
    def add(self, a, b): return self.emit(('add', a, b))
    def sub(self, a, b): return self.emit(('sub', a, b))
    def mul(self, a, b): return self.emit(('mul', a, b))
    def neg(self, a): return self.emit(('neg', a))
    def kmul(self, a, kr, ki=0): return self.emit(('kmul', a, kr, ki))


def dyadic_of(c):
    """c = (nr + i ni) / 2^e"""
    c = complex(c)
    nr, dr = float(c.real).as_integer_ratio()
    ni, di = float(c.imag).as_integer_ratio()
    e = max(dr.bit_length() - 1, di.bit_length() - 1)
    return nr * (2 ** e // dr), ni * (2 ** e // di), e


class Reg:
    """a line of a program; every operation adds a line"""
    __slots__ = ('P', 'i')

    def __init__(self, P, i): self.P, self.i = P, i

    def _c(self, o):
        if isinstance(o, Reg): return o.i
        kr, ki, e = dyadic_of(o)
        return self.P.cst(kr, ki) if e == 0 else self.P.cstD(kr, ki, e)

    def __add__(self, o): return self if not isinstance(o, Reg) and o == 0 else Reg(self.P, self.P.add(self.i, self._c(o)))
    def __radd__(self, o): return self if not isinstance(o, Reg) and o == 0 else Reg(self.P, self.P.add(self._c(o), self.i))
    def __sub__(self, o): return self if not isinstance(o, Reg) and o == 0 else Reg(self.P, self.P.sub(self.i, self._c(o)))
    def __rsub__(self, o): return Reg(self.P, self.P.sub(self._c(o), self.i))
    def __neg__(self): return Reg(self.P, self.P.neg(self.i))
    def __pos__(self): return self

    def __mul__(self, o):
        if isinstance(o, Reg): return Reg(self.P, self.P.mul(self.i, o.i))
        if o == 1: return self
        kr, ki, e = dyadic_of(o)
        return Reg(self.P, self.P.kmul(self.i, kr, ki) if e == 0 else self.P.mul(self.P.cstD(kr, ki, e), self.i))
    __rmul__ = __mul__

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 1
        r = self
        for _ in range(n - 1): r = r * self
        return r


def varsP(n):
    return [('var', i) for i in range(n)]


def ins_lean(t):
    """an instruction as a Lean term"""
    o = t[0]
    if o == 'cst': return '.cst (%d) (%d)' % t[1:]
    if o == 'cstD': return '.cstD (%d) (%d) %d' % t[1:]
    if o == 'kmul': return '.kmul %d (%d) (%d)' % t[1:]
    return '.%s %s' % (o, ' '.join(str(a) for a in t[1:]))


def rmap(nin, base, inp, r):
    """the new number of line r: the first nin lines are inputs and go to inp(r), the others follow base"""
    return inp(r) if r < nin else base + (r - nin)


def relocIns(nin, base, inp, t):
    """an instruction with its lines renamed"""
    if t[0] in ('add', 'sub', 'mul'): return (t[0], rmap(nin, base, inp, t[1]), rmap(nin, base, inp, t[2]))
    if t[0] in ('neg', 'kmul'): return (t[0], rmap(nin, base, inp, t[1])) + tuple(t[2:])
    if t[0] in ('var', 'cst', 'cstD'): return t
    raise ValueError(t)


def wfB(nin, body):
    """does every instruction use earlier lines only?"""
    return all(t[0] != 'var' and (t[0] in ('cst', 'cstD') or all(a < nin + k for a in (t[1:3] if t[0] in ('add', 'sub', 'mul') else t[1:2]))) for k, t in enumerate(body))


def chart(path, N):
    """the program of the N equations in N unknowns and three parameters (body), and the lines that hold the equations"""
    spec = importlib.util.spec_from_file_location('chart_rows', path)
    RM = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(RM)
    P = Prog()
    x = [Reg(P, P.var(i)) for i in range(N + 3)]
    out = [r.i for r in RM.rows(x[:N], x[N:])]
    body = P.ins[N + 3:]
    assert len(out) == N and wfB(N + 3, body)
    return body, out


def around(N, body, out):
    """the same program at (centre + unknown deviation): inputs are three parameters, N centres, N deviations"""
    inp = lambda a: 2 * N + 3 + a if a < N else a - N
    return (varsP(2 * N + 3) + [('add', 3 + j, N + 3 + j) for j in range(N)] + [relocIns(N + 3, 3 * N + 3, inp, t) for t in body],
            [rmap(N + 3, 3 * N + 3, inp, o) for o in out])
