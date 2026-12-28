#!/usr/bin/env python3
# sg_twin.py (2026-12-23): order-2 Taylor models in 3 parameters over many leaves at once (floats), for sign tests of the rows without real masses (c6dev c7dev c8dev c9dev). Feasibility only, no proof.
import numpy as np, re, json, gzip, sys
SC = float(1 << 80)
class TM:   # arrays: c (N), l (N,3), q (N,6) in the order 00 01 02 11 12 22, e (N)
    __slots__ = ('c', 'l', 'q', 'e')
    def __init__(s, c, l, q, e): s.c, s.l, s.q, s.e = c, l, q, e
IDX = [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]
class Eng:
    def __init__(s, h): s.h = h; s.hh = np.stack([h[:, i] * h[:, j] for i, j in IDX], 1); s.n = len(h); s.u = 2.0 ** -75
    def cst(s, x): return TM(np.full(s.n, float(x)), np.zeros((s.n, 3)), np.zeros((s.n, 6)), np.zeros(s.n))
    def L(s, a): return (abs(a.l) * s.h).sum(1)
    def Q(s, a): return (abs(a.q) * s.hh).sum(1)
    def add(s, a, b): return TM(a.c + b.c, a.l + b.l, a.q + b.q, a.e + b.e)
    def neg(s, a): return TM(-a.c, -a.l, -a.q, a.e)
    def sub(s, a, b): return s.add(a, s.neg(b))
    def mul(s, a, b):
        c = a.c * b.c; l = a.c[:, None] * b.l + b.c[:, None] * a.l; q = a.c[:, None] * b.q + b.c[:, None] * a.q
        for k, (i, j) in enumerate(IDX):
            q[:, k] += a.l[:, i] * b.l[:, j] + (a.l[:, j] * b.l[:, i] if i != j else 0)
        La, Lb, Qa, Qb = s.L(a), s.L(b), s.Q(a), s.Q(b)
        e = abs(a.c) * b.e + abs(b.c) * a.e + La * (Qb + b.e) + Qa * (Lb + Qb + b.e) + a.e * (Lb + Qb + b.e) + s.u
        return TM(c, l, q, e)
    def rad(s, a): return s.L(a) + s.Q(a) + a.e
NODES = {}
def parse(t):
    toks = re.findall(r'\(|\)|\.[a-z]+|-?\d+|KN|KD', t); p = 0
    def go():
        nonlocal p
        assert toks[p] == '(', toks[p:p + 6]
        p += 1; k = toks[p]; p += 1
        if k == '.cst':
            v = []
            while len(v) < 2:
                if toks[p] == '(': v.append(int(toks[p + 1])); p += 3
                else: v.append(int(toks[p])); p += 1
            r = ('c', v[0] / SC, v[1] / SC)
        elif k == '.var': r = ('v', int(toks[p])); p += 1
        elif k in ('.neg', '.conj'): r = (k[1:], go())
        else: a = go(); b = go(); r = (k[1:], a, b)
        assert toks[p] == ')'; p += 1
        key = r if r[0] in ('c', 'v') else (r[0],) + tuple(id(x) for x in r[1:])
        return NODES.setdefault(key, r)
    return go()
def defs(fn, names):
    t = open(fn).read(); out = {}
    for n in names:
        m = re.search(r'def %s : CE :=\s*(\(.*?\))\s*(?:\n\s*\n|\Z)' % n, t, re.S); out[n] = parse(m.group(1))
    return out
def ev(E, c, env, memo):
    k = id(c)
    if k in memo: return memo[k]
    t = c[0]; f = lambda x: ev(E, x, env, memo)
    if t == 'c': r = (E.cst(c[1]), E.cst(c[2]))
    elif t == 'v': r = env[c[1]]
    elif t in ('add', 'sub'):
        a, b = f(c[1]), f(c[2])
        if t == 'sub': b = (E.neg(b[0]), E.neg(b[1]))
        r = (E.add(a[0], b[0]), E.add(a[1], b[1]))
    elif t == 'mul': a, b = f(c[1]), f(c[2]); r = (E.sub(E.mul(a[0], b[0]), E.mul(a[1], b[1])), E.add(E.mul(a[0], b[1]), E.mul(a[1], b[0])))
    elif t == 'neg': a = f(c[1]); r = (E.neg(a[0]), E.neg(a[1]))
    else: a = f(c[1]); r = (a[0], E.neg(a[1]))
    memo[k] = r; return r
def cmul(E, a, b): return (E.sub(E.mul(a[0], b[0]), E.mul(a[1], b[1])), E.add(E.mul(a[0], b[1]), E.mul(a[1], b[0])))
def load(rows, wide=1):
    g = lambda k: np.array([[float(x) for x in r[k]] for r in rows]) / SC
    pc, h, cR, cI, rR, rI = [g(k) for k in ('pc', 'h', 'cR', 'cI', 'rR', 'rI')]; V = np.array([[[float(x) for x in y] for y in r['V']] for r in rows]) / SC; n = len(rows)
    E = Eng(h); z = E.cst(0); env = []
    for t in range(3):
        l = np.zeros((n, 3)); l[:, t] = 1; env.append((TM(pc[:, t].copy(), l, np.zeros((n, 6)), np.zeros(n)), z))
    for j in range(6): env.append((TM(cR[:, j].copy(), V[:, j].copy(), np.zeros((n, 6)), rR[:, j] * wide), TM(cI[:, j].copy(), V[:, 6 + j].copy(), np.zeros((n, 6)), rI[:, j] * wide)))
    return E, env, pc, h
