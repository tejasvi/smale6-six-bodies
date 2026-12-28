"""fast.py: puts the C versions of the small integer functions in place (module S = the leaf search, module D = the discs below it); a None from C means: outside of its range, the Python function does it"""
import os, sys, struct
import numpy as np
def install(S, D):
    try: import fastforms as F
    except ImportError: return False
    def two(c, p):
        def f(x, y):
            r = c(x, y); return p(x, y) if r is None else r
        return f
    def one(c, p):
        def f(x):
            r = c(x); return p(x) if r is None else r
        return f
    u0 = D.up2; D.up2 = S.up2 = two(F.up2, u0)
    for n in ('mul', 'add', 'sub'): setattr(S, n, two(getattr(F, n), getattr(S, n)))
    for n in ('lin', 'szA', 'hiA'): setattr(S, n, one(getattr(F, n), getattr(S, n)))
    # the 49 entries of the matrix as one straight program over its atoms
    atoms, code, reg = [], [], {}
    def ev(e):
        if e in reg: return reg[e]
        if isinstance(e, str): atoms.append(e); reg[e] = ('a', len(atoms) - 1); return reg[e]
        a = [ev(q) for q in e[1:]]; code.append((dict(add=0, neg=1, hf=2, th=3, mul=4)[e[0]], a[0], a[-1])); reg[e] = ('c', len(code) - 1); return reg[e]
    E = [[ev(S.ENT[i, j]) for j in range(7)] for i in range(7)]; na = len(atoms); ix = lambda r: r[1] if r[0] == 'a' else na + r[1]; BC = b''.join(struct.pack('HHH', o, ix(x), ix(y)) for o, x, y in code); spl = [t.split() for t in atoms]; EX = [[ix(r) for r in q] for q in E]; old = S.smat; ONE, ZERO = S.ONE, S.ZERO
    def smat(P, k1, k2):
        at = []; K = {'k1': k1, 'k2': k2}
        for t in spl:
            h = t[0]
            if h == 'one': at.append(ONE)
            elif h == 'zero': at.append(ZERO)
            elif h == 'rk': k = K[t[1]]; j = int(t[2]); at.append(ONE if j == k else P['r'][(k, j)])
            elif h == 's': at.append(P['s'][k2 if t[1] == 'k2' else int(t[1])])
            elif h in 'EJ': at.append(P[h][int(t[1])])
            elif h == 'p': at.append(P['p'][int(t[1])][int(t[2])])
            else: at.append(P[h][(int(t[1]), int(t[2]))])
        r = F.prog(at, BC)
        if r is None: return old(P, k1, k2)
        r = at + r; return [[r[i] for i in q] for q in EX]
    S.smat = smat; old_raw = S.raw
    def raw(M):
        b = np.empty((9, len(M), len(M[0]))); return old_raw(M) if F.fill(M, b) is None else b
    S.raw = raw; return True
