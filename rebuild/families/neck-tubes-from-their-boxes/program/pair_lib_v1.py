#!/usr/bin/env python3
"""pair_lib_v1.py: Python mirror of the Lean functions of E3KP.ProgV1 (pairBody, pairOut) and E3KP.PosV1 (posBody, posOut): MUST stay identical to the Lean definitions (Lean checks the equality of the lists by decide)."""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); FL = os.path.join(HERE, '..', 'fl2')
for q in (FL, os.path.join(HERE, '..', 'rows')):
    if q not in sys.path: sys.path.insert(0, q)
import pk2_gen_v7 as G


def tr_i(rD, n, st, t):
    o = t[0]
    if o in ('cst', 'cstD'): return [t], (n, None)
    if o in ('neg', 'kmul'):
        x, x1 = st[t[1]]; f = (lambda r: ('neg', r)) if o == 'neg' else (lambda r: ('kmul', r, t[2], t[3]))
        return ([f(x)], (n, None)) if x1 is None else ([f(x), f(x1)], (n, n + 1))
    a, b = t[1], t[2]; (x, x1), (y, y1) = st[a], st[b]
    if o == 'add':
        if x1 is None or y1 is None: return [('add', x, y)], (n, y1 if x1 is None else x1)
        return [('add', x, y), ('add', x1, y1)], (n, n + 1)
    if o == 'sub':
        if y1 is None: return [('sub', x, y)], (n, x1)
        return [('sub', x, y), ('neg', y1) if x1 is None else ('sub', x1, y1)], (n, n + 1)
    if o == 'mul':
        if x1 is None and y1 is None: return [('mul', x, y)], (n, None)
        if y1 is None: return [('mul', x, y), ('mul', x1, y)], (n, n + 1)
        if x1 is None: return [('mul', x, y), ('mul', x, y1)], (n, n + 1)
        if a == b: return [('mul', x, x), ('mul', x1, x1), ('mul', rD, n + 1), ('add', n, n + 2), ('mul', x, x1), ('kmul', n + 4, 2, 0)], (n + 3, n + 5)
        return [('mul', x, y), ('mul', x1, y1), ('mul', rD, n + 1), ('add', n, n + 2), ('mul', x, y1), ('mul', x1, y), ('add', n + 4, n + 5)], (n + 3, n + 6)
    raise ValueError(t)


def ent(N, J, a):
    if a < N: return (a, 2 * N + 3 if a == J else N + a if a < J else N + a - 1)
    return (a + N, None)


def pair_t(N, J, body):
    n = 2 * N + 4; st = [ent(N, J, a) for a in range(N + 3)]; out = []
    for t in body:
        l, s = tr_i(2 * N - 1, n, st, tuple(t)); out += l; st.append(s); n += len(l)
    return out, st


def pair_body(N, J, body): return [('cst', 1, 0)] + pair_t(N, J, body)[0]


def pair_out(N, J, body, outB):
    st = pair_t(N, J, body)[1]; assert all(st[o][1] is not None for o in outB)
    return [st[o][0] for o in outB] + [st[o][1] for o in outB]


def pos_body(N, J, nz, nzOut, k, e):
    """bound H = k / 2^e for the half difference of the unknown J"""
    pb = pair_body(N, J, nz); st = pair_t(N, J, nz)[1]; n1 = 2 * N + 3 + len(pb); rD = 2 * N - 1
    h = [('cstD', k, k, e), ('cstD', k, -k, e), ('cstD', k * k, 0, 2 * e + 1), ('add', n1 + 2, rD), ('sub', n1 + 2, rD), ('kmul', rD, 0, 1), ('add', n1 + 2, n1 + 5), ('sub', n1 + 2, n1 + 5)]
    I, O, n = [], [], n1 + 8
    for o in nzOut:
        x, x1 = st[o]
        if x1 is None: O.append(x); continue
        I += [('mul', n1, x1), ('mul', n1 + 1, x1), ('add', x, n), ('sub', x, n), ('add', x, n + 1), ('sub', x, n + 1)]; O += [n + 2, n + 3, n + 4, n + 5]; n += 6
    return pb + h + I, [n1 + 3, n1 + 4, n1 + 6, n1 + 7] + O


def replay(body, outs, x, p, nin):
    """value of a program on the inputs x + p: registers of the tracer (instructions appended one by one, unchanged) or numbers / arrays"""
    if isinstance(x[0], G.Reg):
        P = x[0].P; assert len(P.ins) == nin
        for t in body: P.emit(tuple(t))
        return [G.Reg(P, o) for o in outs]
    v = list(x) + list(p)
    for t in body:
        o = t[0]
        if o == 'add': a = v[t[1]] + v[t[2]]
        elif o == 'sub': a = v[t[1]] - v[t[2]]
        elif o == 'mul': a = v[t[1]] * v[t[2]]
        elif o == 'neg': a = 0 - v[t[1]]
        elif o == 'kmul': a = v[t[1]] * complex(t[2], t[3])
        elif o == 'cst': a = x[0] * 0 + complex(t[1], t[2])
        elif o == 'cstD': a = x[0] * 0 + complex(t[1], t[2]) / 2.0 ** t[3]
        else: raise ValueError(t)
        v.append(a)
    return [v[o] for o in outs]
