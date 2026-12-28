#!/usr/bin/env python3

import importlib.util as _u
import math
import os
import re
import sys
from fractions import Fraction as Fr
_h = os.path.dirname(os.path.abspath(__file__))
sys.set_int_max_str_digits(0)

def _load(name):
    s = _u.spec_from_file_location(name, _h + '/' + name + '.py')
    m = _u.module_from_spec(s)
    s.loader.exec_module(m)
    return m

P = _load('pcs2_v1')
Z = _load('q2int_v2')
SC = Z.SC

def ida(x, y):
    return (Z.ga(x[0], y[0]), x[1] + y[1])

def tube(tag, src):
    s = open('%s/W%s.lean' % (src, tag)).read()
    g = lambda n: re.search(r'^noncomputable def %s : [^:]*? := (.*?)\n\n' % n, s, re.S | re.M).group(1)
    num = lambda t: [int(x) for x in re.findall(r'-?\d+', t)]
    pc = re.findall(r'\(\((\d), (\d), (\d)\), \((-?\d+)\)\)', re.search(r'def pcs : .*? := (.*?)\n\n', s, re.S).group(1))
    assert len(pc) == 6
    a = [int(pc[2 * i][3]) for i in range(3)]
    b = [int(pc[2 * i + 1][3]) for i in range(3)]
    for i in range(3):
        assert pc[2 * i][:3] == ('0', '0', '0') and pc[2 * i + 1][:3] == tuple('1' if k == i else '0' for k in range(3))
    rN = num(re.search(r'def radN : List ℕ := \[(.*?)\]', s, re.S).group(1))
    cs = re.search(r'def cenSt : .*? := (.*?)\n\n', s, re.S).group(1)
    st = re.findall(r'\((\d+), (\d+)\)', cs)
    wd = int(re.search(r'def wd : ℕ := (\d+)', s).group(1))
    ts = re.search(r'def ts6 : .*? := \[(.*?)\]', s, re.S).group(1)
    D = max(sum(int(v) for v in t) for t in re.findall(r'\((\d+), (\d+), (\d+)\)', ts))
    assert len(rN) == 32 and len(st) == 16, (len(rN), len(st))
    J = int(re.search(r'E3KP\.PairTube 8 (\d) PKC\.F_w0\.RJ\.body', open('%s/W%sPT.lean' % (src, tag)).read()).group(1))
    C = dict(N=16, NX=8, par_st=[[]] * 16, cen_st=[[x] for x in st], radN=rN, SDATA=64, wd=wd, DC=D, pcs=[[[[0, 0, 0], a[i]], [[1 if k == i else 0 for k in range(3)], b[i]]] for i in range(3)], J=J)
    t = P.load(C)
    assert t['ts'] == [tuple(int(v) for v in x) for x in re.findall(r'\((\d+), (\d+), (\d+)\)', ts)], 'order of the monomials'
    q = open('%s/W%sIQ.lean' % (src, tag)).read()
    m = re.search(r'\.pcs \(\((.*?) : ℚ\), \((.*?) : ℚ\), \((.*?) : ℚ\)\) \(\((.*?) : ℚ\), \((.*?) : ℚ\), \((.*?) : ℚ\)\) 0 = true', q)
    fr = [Fr(x.strip('() ').replace(' ', '')) for x in m.groups()]
    return t, fr[:3], fr[3:]

def pf(t):

    f = 65536
    assert t['S'] == 64 and [tuple(x) for x in t['ts'][:10]] == Z.MON10
    F = [Z.Q2((f * t['a'][b], 0), [(f * t['b'][b], 0) if k == b else (0, 0) for k in range(3)]) for b in range(3)]
    for j in range(16):
        re_, im_ = t['st'][j]
        g = [(f * a, f * b) for a, b in zip(re_[:10], im_[:10])]
        F.append(Z.Q2(g[0], g[1:4], g[4:10], f * (sum(map(abs, re_[10:])) + sum(map(abs, im_[10:])) + t['rN'][j] + t['rN'][16 + j])))
    return F

idq = lambda f: (f.c, f.rest())
vi = lambda J, j: 8 + j if j < J else 7 + j

def zP(J, F, T, j):
    return ida(idq(F[3 + j]), Z.idm(T, ((SC, 0), 0) if j == J else idq(F[3 + vi(J, j)])))

def wone(F):
    W = math.isqrt(SC * F[18].hi()) + 1
    assert SC * F[18].hi() <= W * W
    return W
