#!/usr/bin/env python3
"""tells for a record whether the fast forms of the checks in Lean accept it"""
KSC = 1 << 80
PAIRS3 = [(s, t) for t in range(3) for s in range(t + 1)]
LIM = {256: (174, 253), 384: (302, 381)}


class Fail(Exception):
    pass


def fast_eval(E, envf, h, width, lists=True):
    """state = (cr, ci, b1, b2, b3, b4, e): centres, running bounds (re + im, doubled), bound of e + e'"""
    A, G = LIM[width]; a, g = 1 << A, 1 << G
    h = [int(x) for x in h[:3]]; S = sum(h)
    if min(h) < 0 or S >= 1 << 78:
        raise Fail("h")
    # R = 2 + 2 (1 + hsum + qsum + csum + dsum), sums of the rounding units (upper bounds)
    r1 = (S >> 80) + 4; r2 = (S * S >> 160) + 7; r3 = (S ** 3 >> 240) + 11; r4 = (S ** 4 >> 320) + 16
    R = 2 + 2 * (1 + r1 + r2 + r3 + r4); memo = {}

    def sizes(x):
        cr, ci, b1, b2, b3, b4, e = x
        return (abs(cr) + abs(ci), (S * b1 >> 81) + 2, (S * S * b2 >> 161) + 2, (S ** 3 * b3 >> 241) + 2, (S ** 4 * b4 >> 321) + 2, e)

    def rng(x):
        if abs(x[0]) + abs(x[1]) >= a or x[2] >= a or x[3] >= a or x[4] >= a or x[5] >= a:
            raise Fail("bound")
        return x

    def go(e):
        k = id(e)
        if k in memo:
            return memo[k][1]
        op = e[0]
        if op == 'cst':
            r = rng((int(e[1]), int(e[2]), 0, 0, 0, 0, 0))
        elif op == 'var':
            p, q = envf(e[1])
            f = sum if lists else (lambda g: max(g, default=0))
            bl = [f([abs(x) for x in z.l[:3]]) if z.l else 0 for z in (p, q)]; bq = [f([abs(z.Q.get(w, 0)) for w in PAIRS3]) for z in (p, q)]
            r = (p.c, q.c, 2 * sum(bl), 2 * sum(bq), 0, 0, p.e + q.e)
            if p.e < 0 or q.e < 0 or abs(r[0]) + abs(r[1]) + r[2] + r[3] >= a:
                raise Fail("env")
        elif op in ('add', 'sub'):
            x, y = go(e[1]), go(e[2]); s = 1 if op == 'add' else -1
            r = rng((x[0] + s * y[0], x[1] + s * y[1]) + tuple(x[i] + y[i] for i in range(2, 7)))
        elif op == 'neg':
            x = go(e[1]); r = (-x[0], -x[1]) + x[2:]
        elif op == 'conj':
            x = go(e[1]); r = (x[0], -x[1]) + x[2:]
        elif op == 'mul':
            x, y = go(e[1]), go(e[2])
            one = [z[0] == 'cst' and int(z[1]) == KSC and int(z[2]) == 0 for z in (e[1], e[2])]
            if one[0] or one[1]:
                z = y if one[0] else x
                r = rng((z[0], z[1]) + tuple(z[i] + 8 for i in range(2, 6)) + (z[6] + 2 * R,))
            else:
                u = (abs(x[0]) + abs(x[1]),) + x[2:6]; v = (abs(y[0]) + abs(y[1]),) + y[2:6]
                P = [sum(u[i] * v[n - i] for i in range(n + 1)) for n in range(5)]
                if max(P) >= g or x[6] + y[6] >= a:
                    raise Fail("product")
                su, sv = sizes(x), sizes(y)
                er = (sum(su[i] * sv[j] for i in range(6) for j in range(6) if i + j >= 5) >> 80) + 2 * R + 2
                r = ((x[0] * y[0] // KSC) - (x[1] * y[1] // KSC), (x[0] * y[1] // KSC) + (x[1] * y[0] // KSC)) + tuple((p >> 80) + 8 for p in P[1:]) + (er,)
        else:
            raise ValueError(op)
        memo[k] = (e, r)
        return r
    return go(E)


def fast_ok(E, envf, h, width=256, lists=True):
    try:
        fast_eval(E, envf, h, width, lists)
        return True
    except Fail:
        return False


def choose(E, envf, h, lists=True):
    """256 (KT4F), 384 (KT4W) or 0 (neither)"""
    return 256 if fast_ok(E, envf, h, 256, lists) else 384 if fast_ok(E, envf, h, 384, lists) else 0
