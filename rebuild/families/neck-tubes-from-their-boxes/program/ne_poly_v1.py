#!/usr/bin/env python3
# ne_poly_v1.py: nt_poly_v1 for the e-pin rows of fam_ne_v1: rows_poly(ch) for NTep / NSep (VARS
# depend on the chart: NT uses S12, NS uses s; both use e instead of g). Text below unchanged otherwise.
"""c5r_poly_v2.py = c5r_poly_v1 with the SLP index bug fixed (node indices taken after nested emits) + common-monomial factoring + greedy / ordered variable choice. v1 text: c5r_poly_v1.py:
rows_C5rp / rows_C5rm) over the 13 row inputs, and a Horner + CSE straight-line program for them.

usage: c5r_poly_v1.py probe     (monomial counts / degrees per row, node count of the Horner SLP, exact identity check at random points)
Library: rows_poly(ch) -> list of SP; horner_slp(polys, order) -> (ops, outs) with ops = list of ('var', name) / ('const', Fraction) /
('add' | 'mul' | 'sub', i, j); eval_slp(ops, outs, env) (any ring: Fractions, program nodes)."""
import os
import random
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
import fam_ne_v1 as FC  # noqa: E402

VARS_NT = ['e', 'S12', 'm3', 'P', 'U2', 'V3', 'X', 'Yp', 'P12', 'P13', 'C23', 'Wi', 'iu']
VARS_NS = ['e', 's', 'm3', 'P', 'U2', 'V3', 'X', 'Yp', 'P12', 'P13', 'C23', 'Wi', 'iu']
VARS = VARS_NT
NV = len(VARS)


class SP:
    """sparse polynomial: dict exponent-tuple -> Fraction"""
    __slots__ = ('t',)

    def __init__(self, t=None):
        self.t = t if t is not None else {}

    @staticmethod
    def var(i):
        e = [0] * NV
        e[i] = 1
        return SP({tuple(e): Fr(1)})

    @staticmethod
    def const(c):
        c = Fr(c)
        return SP({(0,) * NV: c} if c else {})

    def _co(self, o):
        return o if isinstance(o, SP) else SP.const(o)

    def __add__(self, o):
        o = self._co(o)
        t = dict(self.t)
        for e, c in o.t.items():
            v = t.get(e, 0) + c
            if v:
                t[e] = v
            else:
                t.pop(e, None)
        return SP(t)

    __radd__ = __add__

    def __neg__(self):
        return SP({e: -c for e, c in self.t.items()})

    def __sub__(self, o):
        return self + (-self._co(o))

    def __rsub__(self, o):
        return self._co(o) - self

    def __mul__(self, o):
        o = self._co(o)
        t = {}
        for e1, c1 in self.t.items():
            for e2, c2 in o.t.items():
                e = tuple(a + b for a, b in zip(e1, e2))
                v = t.get(e, 0) + c1 * c2
                if v:
                    t[e] = v
                else:
                    t.pop(e, None)
        return SP(t)

    __rmul__ = __mul__

    def __pow__(self, k):
        r = SP.const(1)
        for _ in range(k):
            r = r * self
        return r


def rows_poly(ch):
    global VARS, NV
    VARS = VARS_NT if ch.startswith('NT') else VARS_NS
    NV = len(VARS)
    V = {n: SP.var(i) for i, n in enumerate(VARS)}
    f = getattr(FC, 'rows_%s' % ch)
    return f(V)


def horner_slp(polys, mode='greedy', order=None):
    """straight-line program for the polynomials: common-monomial factoring + Horner over one variable per sub-problem
    (mode 'greedy': the variable present in the most terms; mode 'order': the first variable of `order` present), memoized on the
    exact sub-polynomial (CSE across rows and levels).  ops: ('var', name) / ('const', Fraction) / ('add' | 'mul', i, j)."""
    ops, memo, cmemo, vmemo, pmemo = [], {}, {}, {}, {}

    def emit(op):
        ops.append(op)
        return len(ops) - 1

    def const(c):
        if c not in cmemo:
            cmemo[c] = emit(('const', c))
        return cmemo[c]

    def var(i):
        if i not in vmemo:
            vmemo[i] = emit(('var', VARS[i]))
        return vmemo[i]

    def powv(i, k):
        key = (i, k)
        if key not in pmemo:
            if k == 1:
                pmemo[key] = var(i)
            else:
                a = powv(i, k // 2)
                r = emit(('mul', a, a))
                if k % 2:
                    b = var(i)
                    r = emit(('mul', r, b))
                pmemo[key] = r
        return pmemo[key]

    def mono(e):
        """product of powers for exponent tuple e (not all zero); memoized via a polynomial key"""
        key = ('m', e)
        if key in memo:
            return memo[key]
        r = None
        for i, k in enumerate(e):
            if k:
                p = powv(i, k)
                r = p if r is None else emit(('mul', r, p))
        memo[key] = r
        return r

    def build(t):
        key = frozenset(t.items())
        if key in memo:
            return memo[key]
        if len(t) == 1:
            (e, c), = t.items()
            if not any(e):
                r = const(c)
            elif c == 1:
                r = mono(e)
            else:
                m = mono(e)
                k = const(c)
                r = emit(('mul', k, m))
            memo[key] = r
            return r
        # common monomial factor
        g = [min(e[i] for e in t) for i in range(NV)]
        if any(g):
            t2 = {tuple(a - b for a, b in zip(e, g)): c for e, c in t.items()}
            inner = build(t2)
            m = mono(tuple(g))
            r = emit(('mul', inner, m))
            memo[key] = r
            return r
        # choose the split variable
        if mode == 'order':
            vi = next(VARS.index(n) for n in order if any(e[VARS.index(n)] for e in t))
        else:
            cnt = [sum(1 for e in t if e[i]) for i in range(NV)]
            vi = max(range(NV), key=lambda i: (cnt[i], -i))
        groups = {}
        for e, c in t.items():
            groups.setdefault(e[vi], {})[e[:vi] + (0,) + e[vi + 1:]] = c
        degs = sorted(groups)
        acc = build(groups[degs[-1]])
        prev = degs[-1]
        for d in reversed(degs[:-1]):
            p = powv(vi, prev - d)
            m = emit(('mul', acc, p))
            q = build(groups[d])
            acc = emit(('add', m, q))
            prev = d
        if prev > 0:
            p = powv(vi, prev)
            acc = emit(('mul', acc, p))
        memo[key] = acc
        return acc

    outs = [build(p.t) if p.t else const(Fr(0)) for p in polys]
    return ops, outs


def eval_slp(ops, outs, env, mk_const=lambda c: c):
    val = []
    for op in ops:
        if op[0] == 'var':
            val.append(env[op[1]])
        elif op[0] == 'const':
            val.append(mk_const(op[1]))
        elif op[0] == 'add':
            val.append(val[op[1]] + val[op[2]])
        elif op[0] == 'sub':
            val.append(val[op[1]] - val[op[2]])
        else:
            val.append(val[op[1]] * val[op[2]])
    return [val[i] for i in outs]


def eval_poly(p, env):
    s = Fr(0)
    xs = [env[n] for n in VARS]
    for e, c in p.t.items():
        term = c
        for x, k in zip(xs, e):
            if k:
                term *= x ** k
        s += term
    return s


def main():
    if sys.argv[1:2] != ['probe']:
        print(__doc__)
        return 2
    random.seed(1)
    orders = {'g_first': ['g', 'U2', 'X', 'Yp', 'V3', 'S12', 'P12', 'P13', 'C23', 'Wi', 'P', 'm3', 'iu'],
              'g_last': ['U2', 'X', 'Yp', 'V3', 'S12', 'P12', 'P13', 'C23', 'Wi', 'P', 'm3', 'iu', 'g'],
              'unk_first': ['X', 'Yp', 'P12', 'P13', 'C23', 'Wi', 'U2', 'V3', 'S12', 'P', 'm3', 'iu', 'g']}
    for ch in ('NTp', 'NTm'):
        polys = rows_poly(ch)
        print(ch, 'monomials per row', [len(p.t) for p in polys], flush=True)
        for name, (mode, order) in [('greedy', ('greedy', None))] + [(k, ('order', v)) for k, v in orders.items()]:
            ops, outs = horner_slp(polys, mode, order)
            nar = sum(1 for o in ops if o[0] in ('add', 'mul'))
            ok = True
            for trial in range(3):
                env = {n: Fr(random.randint(-50, 50), random.randint(1, 30)) for n in VARS}
                if eval_slp(ops, outs, env) != [eval_poly(p, env) for p in polys]:
                    ok = False
            print('%s %-9s ops %d arith %d identity %s' % (ch, name, len(ops), nar, ok), flush=True)
    return 0


