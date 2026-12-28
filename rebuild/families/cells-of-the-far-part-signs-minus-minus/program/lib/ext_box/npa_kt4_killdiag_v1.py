#!/usr/bin/env python3
"""tests with which margin an expression is positive or not zero over a tube"""
import os
_ROOT = __import__('os').path.dirname(__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import sys
import json
import time
sys.dont_write_bytecode = True
sys.setrecursionlimit(1000000)
sys.path.insert(0, (_ROOT + '/ext_box'))
import kt4_twin_v1 as KT4  # noqa: E402
sys.path.insert(0, _ROOT)
os.environ.setdefault("OMP_NUM_THREADS", "1")
import npa_tm2_gen_v1 as G  # noqa: E402

P = KT4.P
SC = P.SC
K4 = 4


def to_tuple(e):
    if e[0] in ('cst', 'var'):
        return tuple(e)
    return (e[0],) + tuple(to_tuple(x) for x in e[1:])


def subst_buggy(e, sig, memo):
    k = id(e)
    if k in memo:
        return memo[k]
    t = e[0]
    if t == 'var':
        r = sig(e[1])
    elif t == 'cst':
        r = e
    else:
        r = (t,) + tuple(subst_buggy(x, sig, memo) for x in e[1:])
    memo[k] = r
    return r


def subst_ok(e, sig, memo):
    k = id(e)
    if k in memo:
        return memo[k][1]
    t = e[0]
    if t == 'var':
        r = sig(e[1])
    elif t == 'cst':
        r = e
    else:
        r = (t,) + tuple(subst_ok(x, sig, memo) for x in e[1:])
    memo[k] = (e, r)
    return r


def env4k(D, t):
    n = D['n']
    if t < K4:
        return (P.t4ofTM2(D['pc'][t], [SC if s == t else 0 for s in range(K4)], P.zQ(), 0), P.t4const(0))
    if t < K4 + n:
        j = t - K4
        return (P.t4ofTM2(D['cR'][j], list(D['V'][j][:K4]), P.zQ(), D['rR'][j]),
                P.t4ofTM2(D['cI'][j], list(D['V'][n + j][:K4]), P.zQ(), D['rI'][j]))
    return (P.t4const(0), P.t4const(0))


def c4evalk(e, D, h, memo):
    key = id(e)
    if key in memo:
        return memo[key][1]
    t = e[0]
    if t == 'cst':
        r = (P.t4const(int(e[1])), P.t4const(int(e[2])))
    elif t == 'var':
        r = env4k(D, e[1])
    elif t in ('add', 'sub'):
        a, b = c4evalk(e[1], D, h, memo), c4evalk(e[2], D, h, memo)
        if t == 'sub':
            b = (P.t4neg(b[0]), P.t4neg(b[1]))
        r = (P.t4add(a[0], b[0]), P.t4add(a[1], b[1]))
    elif t == 'mul':
        a, b = c4evalk(e[1], D, h, memo), c4evalk(e[2], D, h, memo)
        r = (P.t4add(P.t4mul(a[0], b[0], h), P.t4neg(P.t4mul(a[1], b[1], h))),
             P.t4add(P.t4mul(a[0], b[1], h), P.t4mul(a[1], b[0], h)))
    elif t == 'neg':
        a = c4evalk(e[1], D, h, memo)
        r = (P.t4neg(a[0]), P.t4neg(a[1]))
    elif t == 'conj':
        a = c4evalk(e[1], D, h, memo)
        r = (a[0], P.t4neg(a[1]))
    else:
        raise ValueError(t)
    memo[key] = (e, r)
    return r


def posT4(D, e):
    h = list(D['h'])
    if not all(x >= 0 for x in h):
        return False, None
    re_ = c4evalk(e, D, h, {})[0]
    dev = P.t4M(re_, h) + re_.e
    return dev < re_.c, (re_.c - dev) / max(abs(re_.c), 1)


def fmt(pm):
    p, m = pm
    return '%s:%s' % ('P' if p else 'f', ('%.4g' % m) if isinstance(m, (int, float)) else str(m))


def main():
    tag, rec_f, trees_f, key = sys.argv[1:5]
    kl = sys.argv[5] if len(sys.argv) > 5 else 'all'
    line = int(sys.argv[6]) if len(sys.argv) > 6 else 0
    if rec_f.endswith('.jsonl'):
        with open(rec_f) as f:
            for i, ln in enumerate(f):
                if i == line:
                    R = json.loads(ln)
                    break
        D = dict(R['D4'])
    else:
        R = json.load(open(rec_f))
        D = dict(R['D'])
    assert D['k'] == 4 and D['n'] == 7 and D['h'][3] == 0
    Q = [to_tuple(q) for q in R['Q']]
    T = json.load(open(trees_f))
    spec = T['kinds'][key]
    kills = list(spec['kills'].keys()) if kl == 'all' else kl.split(',')

    def sig(v):
        if v < 3:
            return ('var', v)
        if v < 10:
            return ('add', ('var', v + 1), Q[v - 3])
        raise ValueError('kill tree reads var %d' % v)
    # buggy replay: the record tool's loop (all kills of the kind, dict order, one shared memo)
    bug, memob = {}, {}
    for kid, e in spec['kills'].items():
        try:
            bug[kid] = G.posT(D, subst_buggy(to_tuple(e), sig, memob))
        except Exception as ex:
            bug[kid] = (False, repr(ex)[:40])
    for kid in kills:
        t0 = time.time()
        src = to_tuple(spec['kills'][kid])
        E = subst_ok(src, sig, {})
        f2 = G.posT(D, E)
        t2 = time.time() - t0
        f4 = posT4(D, E)
        t4 = time.time() - t0 - t2
        print('\t'.join([tag, key, kid, fmt(bug.get(kid, (False, 'na'))), fmt(f2), fmt(f4), '%.1f' % t2, '%.1f' % t4]), flush=True)


if __name__ == "__main__":
    main()
