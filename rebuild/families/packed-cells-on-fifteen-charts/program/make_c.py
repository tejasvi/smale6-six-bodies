#!/usr/bin/env python3
"""make_c.py OUT.c CHART ..: writes the C program that computes the numbers of fixed.py for these charts: the same operations on 64-bit numbers in the same order.
The equations of a chart are the python file rows_<chart>.py; its rows(z, p) is run once with recorded numbers, and every + - * becomes a line of C."""
import importlib.util
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import tables as F  # noqa: E402

N = F.N


class T:
    """a recorded complex number: its name in C and the derivatives that are not zero by structure (None: no derivatives at all)"""
    code = []
    count = 0

    def __init__(s, g, name=None):
        if name is None:
            name = 'v%d' % T.count
            T.count += 1
        s.n, s.g = name, g

    @staticmethod
    def put(line):
        T.code.append(line)

    @staticmethod
    def val(z, r, i):
        T.put('E(%s.r[q] = %s; %s.i[q] = %s;)' % (z.n, r, z.n, i))

    @staticmethod
    def der(z, k, r, i):
        T.put('E(%s.gr[%d][q] = %s; %s.gi[%d][q] = %s;)' % (z.n, k, r, z.n, k, i))

    def __add__(s, o):
        if not isinstance(o, T):
            o = complex(o)
            z = T(s.g)
            T.val(z, '%s.r[q] + %s' % (s.n, o.real.hex()), '%s.i[q] + %s' % (s.n, o.imag.hex()))
            for k in sorted(s.g or ()):
                T.der(z, k, '%s.gr[%d][q]' % (s.n, k), '%s.gi[%d][q]' % (s.n, k))
            return z
        z = T(None if s.g is None and o.g is None else (s.g or frozenset()) | (o.g or frozenset()))
        T.val(z, '%s.r[q] + %s.r[q]' % (s.n, o.n), '%s.i[q] + %s.i[q]' % (s.n, o.n))
        for k in sorted(z.g or ()):
            a, b = s.g is not None and k in s.g, o.g is not None and k in o.g
            f = lambda c: ' + '.join(['%s.%s[%d][q]' % (x.n, c, k) for x, y in ((s, a), (o, b)) if y])
            T.der(z, k, f('gr'), f('gi'))
        return z
    __radd__ = __add__

    def __neg__(s):
        z = T(s.g)
        T.val(z, '-%s.r[q]' % s.n, '-%s.i[q]' % s.n)
        for k in sorted(s.g or ()):
            T.der(z, k, '-%s.gr[%d][q]' % (s.n, k), '-%s.gi[%d][q]' % (s.n, k))
        return z

    def __sub__(s, o):
        if not isinstance(o, T):
            return s + (-complex(o))
        z = T(None if s.g is None and o.g is None else (s.g or frozenset()) | (o.g or frozenset()))
        T.val(z, '%s.r[q] - %s.r[q]' % (s.n, o.n), '%s.i[q] - %s.i[q]' % (s.n, o.n))
        for k in sorted(z.g or ()):
            a, b = s.g is not None and k in s.g, o.g is not None and k in o.g
            f = lambda c: ('%s.%s[%d][q]' % (s.n, c, k) if a else '') + (' - ' if a and b else '-' if b else '') + ('%s.%s[%d][q]' % (o.n, c, k) if b else '')
            T.der(z, k, f('gr'), f('gi'))
        return z

    def __rsub__(s, o):
        return (-s) + o

    def __mul__(s, o):
        z = T(None)
        if not isinstance(o, T):
            o = complex(o)
            a, b = o.real.hex(), o.imag.hex()
            z.g = s.g
            f = (lambda x, y: ('%s * %s' % (a, x), '%s * %s' % (a, y))) if o.imag == 0 else (lambda x, y: ('%s * %s - %s * %s' % (a, x, b, y), '%s * %s + %s * %s' % (a, y, b, x)))
            T.val(z, *f(s.n + '.r[q]', s.n + '.i[q]'))
            for k in sorted(s.g or ()):
                T.der(z, k, *f('%s.gr[%d][q]' % (s.n, k), '%s.gi[%d][q]' % (s.n, k)))
            return z
        z.g = None if s.g is None and o.g is None else (s.g or frozenset()) | (o.g or frozenset())
        a, b, c, d = s.n + '.r[q]', s.n + '.i[q]', o.n + '.r[q]', o.n + '.i[q]'
        T.val(z, '%s * %s - %s * %s' % (a, c, b, d), '%s * %s + %s * %s' % (a, d, b, c))
        for k in sorted(z.g or ()):
            r, i = [], []
            if s.g is not None and k in s.g:
                u, v = '%s.gr[%d][q]' % (s.n, k), '%s.gi[%d][q]' % (s.n, k)
                r.append('%s * %s - %s * %s' % (u, c, v, d))
                i.append('%s * %s + %s * %s' % (u, d, v, c))
            if o.g is not None and k in o.g:
                u, v = '%s.gr[%d][q]' % (o.n, k), '%s.gi[%d][q]' % (o.n, k)
                r.append('%s * %s - %s * %s' % (u, a, v, b))
                i.append('%s * %s + %s * %s' % (u, b, v, a))
            j = lambda x: x[0] if len(x) == 1 else '(%s) + (%s)' % tuple(x)
            T.der(z, k, j(r), j(i))
        return z
    __rmul__ = __mul__


def rows_c(letter, path):
    s = importlib.util.spec_from_file_location('rows_' + letter, path)
    m = importlib.util.module_from_spec(s)
    s.loader.exec_module(m)
    T.code, T.count = [], 0
    out = m.rows([T(frozenset([k]), 'z[%d]' % k) for k in range(N)], [T(None, 'p[%d]' % b) for b in range(3)])
    L = ['static void rows_%s(const C *z, const C *p, C *f) {' % letter, '  C ' + ', '.join('v%d' % k for k in range(T.count)) + ';'] + ['  ' + c for c in T.code]
    for a, f in enumerate(out):
        L.append('  E(f[%d].r[q] = %s.r[q]; f[%d].i[q] = %s.i[q];)' % (a, f.n, a, f.n))
        for k in range(N):
            if f.g is not None and k in f.g:
                L.append('  E(f[%d].gr[%d][q] = %s.gr[%d][q]; f[%d].gi[%d][q] = %s.gi[%d][q];)' % (a, k, f.n, k, a, k, f.n, k))
            else:
                L.append('  E(f[%d].gr[%d][q] = 0; f[%d].gi[%d][q] = 0;)' % (a, k, a, k))
    return '\n'.join(L + ['}'])


def array(name, v):
    f = lambda x: '{' + ', '.join(f(y) for y in x) + '}' if hasattr(x, '__len__') else float(x).hex()
    d, x = [], v
    while hasattr(x, '__len__'):
        d.append(len(x))
        x = x[0]
    return 'static const double %s%s = %s;' % (name, ''.join('[%d]' % n for n in d), f(v))


def main():
    out, charts = sys.argv[1], [(k, os.path.join(HERE, 'rows_%s.py' % k)) for k in sys.argv[2:]]
    parts = [array('WR', F.WR), array('WI', F.WI), array('UR', F.UR), array('UI', F.UI), array('P27', F.P27), array('FIT', F.FIT), array('Q2', F.Q2),
             'static const int M6[84][3] = {%s};' % ', '.join('{%d, %d, %d}' % m for m in F.M6), 'static const int M2[10][3] = {%s};' % ', '.join('{%d, %d, %d}' % m for m in F.M2)]
    t = open(os.path.join(HERE, 'fixed.c')).read()
    t = t.replace('/*TABLES*/', '\n'.join(parts)).replace('/*ROWS*/', '\n\n'.join(rows_c(k, p) for k, p in charts))
    t = t.replace('/*CHARTS*/', '\n'.join('  if (!strcmp(chart, "%s")) return rows_%s;' % (k, k) for k, _ in charts))
    open(out, 'w').write(t)


if __name__ == '__main__':
    main()
