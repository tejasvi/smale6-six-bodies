"""Centre polynomials of a stored tube."""
import json, itertools, math, sys
import numpy as np
from fractions import Fraction as Q
from math import comb
from complex_sum import csum
sys.set_int_max_str_digits(0)
FAMS = ['P1_mix%d_%s' % (c, s) for c in (1, 2, 3) for s in ('am', 'ap')]

def monos(D):
    return [(i, j, n - i - j) for n in range(D + 1) for i in range(n, -1, -1) for j in range(n - i, -1, -1)]

def digs(w, wd, n):
    o = []
    for _ in range(n):
        d = w & (1 << wd) - 1
        w >>= wd
        o.append(-(d >> 1) if d & 1 else d >> 1)
    assert w == 0
    return o

class Kit:

    def __init__(s, fam, half, ts=None):
        s.fam, s.half = (fam, half)
        s.path = KD + '%s_%s_cert.json' % (fam, half)
        d = json.load(open(s.path))
        s.d = d
        s.cls = fam.split('_')[1]
        s.D = d['DC']
        s.wd = d['wd']
        s.ts = [tuple(t) for t in ts] if ts else monos(s.D)
        s.cen = [[digs(st[0][q], s.wd, len(s.ts)) for q in (0, 1)] for st in d['cen_st']]
        s.rad, s.rin = (d['radN'], d['rinN'])
        s.p0, s.H = ([Q(x) for x in d['p0']], [Q(x) for x in d['H']])
        b = {'s248C31': (Q(995, 1024), Q(1, 1024)), 's249C31': (Q(997, 1024), Q(1, 1024))}[half]
        s.b = [b[0], Q(125, 128), Q(99, 2 ** 20)]
        s.g = [b[1], Q(1, 128), Q(99, 2 ** 20)]
        s.m = []
        for i in range(3):
            M = (s.b[i] - s.p0[i]) / s.g[i]
            e = s.H[i] / s.g[i]
            assert M.denominator == 1 and e.denominator == 1 and (e.numerator & e.numerator - 1 == 0), (i, M, e)
            s.m.append((int(M), e.numerator.bit_length() - 1))

    def val(s, l, p):
        z = [float((Q(p[i]) - s.p0[i]) / s.H[i]) for i in range(3)]
        v = csum((complex(a, b) * z[0] ** t[0] * z[1] ** t[1] * z[2] ** t[2] for a, b, t in zip(s.cen[l][0], s.cen[l][1], s.ts)))
        return v / 2 ** 64

    def sub(s, l, D):
        o, rest = ({}, 0.0)
        f = [(float(Q(M, 2 ** e)), 2.0 ** (-e)) for M, e in s.m]
        for a, b, t in zip(s.cen[l][0], s.cen[l][1], s.ts):
            c = complex(a, b) / 2 ** 64
            if c == 0:
                continue
            for q in itertools.product(*[range(k + 1) for k in t]):
                w = c
                for i in range(3):
                    w *= comb(t[i], q[i]) * f[i][0] ** (t[i] - q[i]) * f[i][1] ** q[i]
                if sum(q) <= D:
                    o[q] = o.get(q, 0) + w
                else:
                    rest += abs(w.real) + abs(w.imag)
        return (o, rest)
