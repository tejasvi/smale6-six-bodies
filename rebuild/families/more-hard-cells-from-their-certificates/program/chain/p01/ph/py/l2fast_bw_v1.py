import math, sys


def _me(t):
    _s, man, exp, bc = t
    if not man: return (0., 0) if not exp else None
    man = int(man); bc = man.bit_length(); k = bc - 60
    return ((man >> k) / 2. ** 60 if k > 0 else man / 2. ** bc), exp + bc


def make(old):
    log2, hyp = math.log2, math.hypot

    def l2(v):
        c = getattr(v, '_mpc_', None)
        if c is not None: p = [_me(c[0]), _me(c[1])]
        else:
            m = getattr(v, '_mpf_', None)
            if m is not None: p = [_me(m)]
            elif type(v) is int: p = [_me((0, abs(v), 0, 0))]
            else: return old(v)
        if None in p: return old(v)
        p = [x for x in p if x[0]]
        if not p: return None
        if len(p) == 1: t = log2(p[0][0]) + p[0][1]
        else:
            (a, i), (b, j) = p
            if i < j: a, i, b, j = b, j, a, i
            t = log2(hyp(a, b * 2. ** (j - i)) if i - j < 1000 else a) + i
        f = t - math.floor(t)
        return old(v) if abs(f - .5) < 1e-9 * (1. + abs(t) * 1e-3) else t
    l2.old = old
    return l2


def on(G=None):
    G = G or sys.modules.get('gr_emit_v1')
    if G is None: return False
    if not hasattr(G.l2, 'old'): G.l2 = make(G.l2)
    return True


def selftest(G, n=200000, seed=1):
    import random
    import mpmath as mp
    r = random.Random(seed); old = getattr(G.l2, 'old', G.l2); f = make(old); bad = 0; mx = 0.; tie = 0
    for i in range(n):
        q = [mp.mpf(r.getrandbits(r.choice((1, 20, 53, 80, 192)))) * mp.mpf(2) ** r.randint(-700, 700) * r.choice((1, -1)) for _ in (0, 1)]
        v = mp.mpc(*q) if i % 3 else q[0]
        if i % 7 == 0: v = mp.mpf(2) ** (r.randint(-300, 300) + mp.mpf(1) / 2)
        if i % 11 == 0: v = mp.mpc(0, q[1])
        a, b = old(v), f(v)
        if (a is None) != (b is None): bad += 1; continue
        if a is None: continue
        mx = max(mx, abs(a - b)); bad += round(a) != round(b) or any(round(a + e) != round(b + e) for e in (-37, 0, 5, 118)); tie += abs(a - math.floor(a) - .5) < 1e-9
    return dict(n=n, wrong=bad, largest_difference=mx, ties=tie)
