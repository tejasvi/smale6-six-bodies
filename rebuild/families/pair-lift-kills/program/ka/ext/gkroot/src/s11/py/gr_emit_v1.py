#!/usr/bin/env python3
""
import math
import mpmath as mp

SC = 2 ** 80


def l2(v):
    a = abs(v)
    return float(mp.log(a, 2)) if a > 0 else None


def _cst(re, im=0):
    return ['cst', re, im]


def pw(n, e):
    if n == 0:
        return e
    q, r = divmod(n, 60)
    if r:
        e = ['mul', _cst(2 ** (80 - r)), e]
    for _ in range(q):
        e = ['mul', _cst(2 ** 20), e]
    return e


def up(k, e):
    if k == 0:
        return e
    return ['mul', _cst(2 ** (80 + k)), e]


def sc2(k, e):
    return up(k, e) if k >= 0 else pw(-k, e)


def _norm_cst(x):
    """r5c0tprog JSON writes plain integer constants ['cst', k]; Lean CE.cst is at SC = 2^80"""
    if x[0] == 'cst' and len(x) == 2:
        return _cst(x[1] * SC, 0)
    return x


def exCE(x, ex):
    op = x[0]
    if op == 'cst':
        return 0
    if op == 'var':
        return ex[x[1]]
    if op in ('neg', 'conj'):
        return exCE(x[1], ex)
    a, b = exCE(x[1], ex), exCE(x[2], ex)
    return a + b if op == 'mul' else min(a, b)


def trCE(x, ex, ix, n0):
    op = x[0]
    if op == 'cst':
        return _norm_cst(x)
    if op == 'var':
        i = x[1]
        return sc2(ex[i] - ix.get(i, 0), ['var', i]) if i < n0 else ['var', i]
    if op in ('neg', 'conj'):
        return [op, trCE(x[1], ex, ix, n0)]
    a, b = trCE(x[1], ex, ix, n0), trCE(x[2], ex, ix, n0)
    if op == 'mul':
        return ['mul', a, b]
    ea, eb = exCE(x[1], ex), exCE(x[2], ex)
    m = min(ea, eb)
    return [op, pw(ea - m, a), pw(eb - m, b)]


def reads_of(x, acc):
    if x[0] == 'var':
        acc.add(x[1])
    elif x[0] != 'cst':
        for y in x[1:]:
            if isinstance(y, list):
                reads_of(y, acc)
    return acc


def grade_lean(steps, n0, ref, ix=None, ties=()):
    ix = dict(ix or {})
    rd = set()
    for st in steps:
        if st['kind'] == 'ce':
            reads_of(st['x'], rd)
        elif st['kind'] == 'rcp':
            rd.add(st['x'])
        else:
            raise ValueError('only ce / rcp steps (EBS1.GradeV1.wfG): %s' % st['kind'])
    ex = {}
    for i in sorted(v for v in rd if v < n0):
        v = ref.get(i)
        ex[i] = -int(round(l2(v))) if (v is not None and l2(v) is not None) else 0
    tie_of = {}
    for g in ties:
        for k in g:
            tie_of[k] = tuple(g)
    # pass 1: free exponents (no ties) to know each group's target
    free = {}
    ex1 = dict(ex)
    for st in steps:
        k = st['slot']
        if st['kind'] == 'ce':
            e = exCE(st['x'], ex1)
            v = ref.get(k)
            sh = max(0, int(round(l2(v) + e))) if (v is not None and l2(v) is not None) else 0
            ex1[k] = e - sh
        else:
            i = st['x']
            ex1[k] = -(ix.get(i, 0) if i < n0 else ex1[i])
        free[k] = ex1[k]
    target = {}
    for g in ties:
        target[tuple(g)] = min(free[k] for k in g)
    gsteps, shs = [], []
    for st in steps:
        k = st['slot']
        if st['kind'] == 'ce':
            e = exCE(st['x'], ex)
            v = ref.get(k)
            sh = max(0, int(round(l2(v) + e))) if (v is not None and l2(v) is not None) else 0
            if k in tie_of:
                sh = max(sh, e - target[tie_of[k]])
            ex[k] = e - sh
            shs.append(sh)
            gsteps.append(dict(slot=k, kind='ce', x=pw(sh, trCE(st['x'], ex, ix, n0)), name=st.get('name', '')))
        else:
            i = st['x']
            ex[k] = -(ix.get(i, 0) if i < n0 else ex[i])
            shs.append(0)
            gsteps.append(dict(slot=k, kind='rcp', x=i, name=st.get('name', '')))
    hi = n0 + len(steps)
    return dict(ex=ex, shs=shs, gsteps=gsteps, exlist=[ex.get(k, 0) for k in range(hi)])


def lean_data(ns, exlist, shs):
    def il(v):
        return '(%d)' % v if v < 0 else str(v)
    return ('namespace %s\n\n/-- exponent table (slot k -> ex k) -/\ndef exT : List Int := [%s]\n\n/-- step shifts -/\ndef shT : List Nat := [%s]\n\n'
            'def ex (k : Nat) : Int := exT.getD k 0\n\nend %s\n' % (ns, ', '.join(il(v) for v in exlist), ', '.join(str(v) for v in shs), ns))
