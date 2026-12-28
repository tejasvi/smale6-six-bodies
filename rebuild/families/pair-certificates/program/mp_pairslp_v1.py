"""The straight-line program of a pair of zeros that nearly meet: centre c, direction eta, square tau of half the distance; out of the program of the chart equations (Lean: MixPair1.PairSLP.pairProg)."""
import cmath
import random
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))


def mul_block(p, tauR, A1, x, A2, y):
    L = len(p)
    p = p + [('m', A1, A2), ('m', x, y), ('m', tauR, L + 1), ('a', L, L + 2), ('m', A1, y), ('m', x, A2),
             ('a', L + 4, L + 5)]
    return p, L + 3, L + 6


def pow_emit(tauR, A, x, j, p):
    if j == 0:
        return p, A, x
    p, P, Q = pow_emit(tauR, A, x, j - 1, p)
    return mul_block(p, tauR, P, Q, A, x)


def step(k, n, tauR, kind, img, p, ins):
    L = len(p)

    def get(a):
        return img[a] if a < len(img) else (0, None)
    t = ins[0]
    if t == 'v':
        i = ins[1]
        if i < k:
            return p + [('v', i)], (L, None)
        if i < k + n:
            kd = kind[i - k]
            if kd == 'zero':
                return p + [('v', i)], (L, None)
            if kd == 'one':
                return p + [('v', i), ('c', 1, 0)], (L, L + 1)
            return p + [('v', i), ('v', k + n + kd[1])], (L, L + 1)
        return p + [('c', 0, 0)], (L, None)
    if t == 'c':
        return p + [('c', ins[1], ins[2])], (L, None)
    if t == 'd':
        return p + [('d', ins[1], ins[2], ins[3])], (L, None)
    if t in ('a', 's', 'm'):
        (A1, x), (A2, y) = get(ins[1]), get(ins[2])
        if t == 'a':
            if x is None and y is None:
                return p + [('a', A1, A2)], (L, None)
            if y is None:
                return p + [('a', A1, A2)], (L, x)
            if x is None:
                return p + [('a', A1, A2)], (L, y)
            return p + [('a', A1, A2), ('a', x, y)], (L, L + 1)
        if t == 's':
            if x is None and y is None:
                return p + [('s', A1, A2)], (L, None)
            if y is None:
                return p + [('s', A1, A2)], (L, x)
            if x is None:
                return p + [('s', A1, A2), ('n', y)], (L, L + 1)
            return p + [('s', A1, A2), ('s', x, y)], (L, L + 1)
        if x is None and y is None:
            return p + [('m', A1, A2)], (L, None)
        if y is None:
            return p + [('m', A1, A2), ('m', x, A2)], (L, L + 1)
        if x is None:
            return p + [('m', A1, A2), ('m', A1, y)], (L, L + 1)
        p2, A, B = mul_block(p, tauR, A1, x, A2, y)
        return p2, (A, B)
    if t == 'n':
        A1, x = get(ins[1])
        if x is None:
            return p + [('n', A1)], (L, None)
        return p + [('n', A1), ('n', x)], (L, L + 1)
    if t == 'k':
        A1, x = get(ins[1])
        if x is None:
            return p + [('k', A1, ins[2], ins[3])], (L, None)
        return p + [('k', A1, ins[2], ins[3]), ('k', x, ins[2], ins[3])], (L, L + 1)
    if t == 'p':
        A1, x = get(ins[1])
        m = ins[2]
        if x is None:
            return p + [('p', A1, m)], (L, None)
        if m == 0:
            return p + [('c', 1, 0)], (L, None)
        p2, P, Q = pow_emit(tauR, A1, x, m - 1, p)
        return p2, (P, Q)
    raise ValueError(ins)


def pair_prog(k, n, tau_var, kind, prog):
    p, img = [('v', tau_var)], []
    for ins in prog:
        p, im = step(k, n, 0, kind, img, p, ins)
        img.append(im)
    return p, img


def pair_out(img, out):
    return [img[o][0] for o in out] + [img[o][1] for o in out if img[o][1] is not None]


def wfb(prog):
    for m, ins in enumerate(prog):
        refs = []
        if ins[0] in ('a', 's', 'm'):
            refs = [ins[1], ins[2]]
        elif ins[0] in ('n', 'k', 'p'):
            refs = [ins[1]]
        if any(r >= m for r in refs):
            return False
    return True


def ceval(env, prog):
    regs = []
    for ins in prog:
        t = ins[0]
        if t == 'v':
            v = env(ins[1])
        elif t == 'c':
            v = complex(ins[1], ins[2])
        elif t == 'd':
            v = complex(ins[1], ins[2]) / (2 ** ins[3])
        elif t == 'a':
            v = regs[ins[1]] + regs[ins[2]]
        elif t == 's':
            v = regs[ins[1]] - regs[ins[2]]
        elif t == 'm':
            v = regs[ins[1]] * regs[ins[2]]
        elif t == 'n':
            v = -regs[ins[1]]
        elif t == 'k':
            v = complex(ins[2], ins[3]) * regs[ins[1]]
        elif t == 'p':
            v = regs[ins[1]] ** ins[2]
        regs.append(v)
    return regs
