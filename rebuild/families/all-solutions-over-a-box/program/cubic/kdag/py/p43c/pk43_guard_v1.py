KBIG = 1 << 255
KSC = 1 << 80
PAIRS3 = [(s, t) for t in range(3) for s in range(t + 1)]


class PS:
    __slots__ = ("c", "bL", "bQ", "bC", "bD", "ok")

    def __init__(self, c, bL, bQ, bC, bD, ok):
        self.c, self.bL, self.bQ, self.bC, self.bD, self.ok = c, bL, bQ, bC, bD, ok


def _lim(margin):
    return KBIG // margin


def ps_env(c, l, Q, e, lim):
    bL = max(abs(x) for x in l[:3]) if l else 0
    bQ = max((abs(Q.get(p, 0)) for p in PAIRS3), default=0)
    return PS(c, bL, bQ, 0, 0, abs(c) < lim and bL < lim and bQ < lim and e >= 0)


def ps_cst(x, lim):
    return PS(x, 0, 0, 0, 0, abs(x) < lim)


def ps_add(a, b, lim):
    c = a.c + b.c
    bL, bQ, bC, bD = a.bL + b.bL, a.bQ + b.bQ, a.bC + b.bC, a.bD + b.bD
    return PS(c, bL, bQ, bC, bD, a.ok and b.ok and abs(c) < lim and bL < lim and bQ < lim and bC < lim and bD < lim)


def ps_neg(a):
    return PS(-a.c, a.bL, a.bQ, a.bC, a.bD, a.ok)


def ps_mul(a, b, lim):
    ca, cb = abs(a.c), abs(b.c)
    g1 = ca * cb
    gL = ca * b.bL + cb * a.bL
    gQ = ca * b.bQ + cb * a.bQ + 2 * a.bL * b.bL
    gC = ca * b.bC + cb * a.bC + a.bL * b.bQ + b.bL * a.bQ
    gD = ca * b.bD + cb * a.bD + a.bL * b.bC + b.bL * a.bC + a.bQ * b.bQ
    ok = a.ok and b.ok and g1 < lim and gL < lim and gQ < lim and gC < lim and gD < lim
    return PS((a.c * b.c) // KSC, gL // KSC + 1, gQ // KSC + 1, gC // KSC + 1, gD // KSC + 1, ok)


def ceval_guard(e, env, memo, lim):
    pass
    key = id(e)
    if key in memo:
        return memo[key][1]
    op = e[0]
    if op == 'cst':
        r = (ps_cst(int(e[1]), lim), ps_cst(int(e[2]), lim))
    elif op == 'var':
        r = env(e[1])
    elif op in ('add', 'sub', 'mul'):
        a = ceval_guard(e[1], env, memo, lim)
        b = ceval_guard(e[2], env, memo, lim)
        if op == 'add':
            r = (ps_add(a[0], b[0], lim), ps_add(a[1], b[1], lim))
        elif op == 'sub':
            r = (ps_add(a[0], ps_neg(b[0]), lim), ps_add(a[1], ps_neg(b[1]), lim))
        else:
            re = ps_add(ps_mul(a[0], b[0], lim), ps_neg(ps_mul(a[1], b[1], lim)), lim)
            im = ps_add(ps_mul(a[0], b[1], lim), ps_mul(a[1], b[0], lim), lim)
            r = (re, im)
    elif op == 'neg':
        a = ceval_guard(e[1], env, memo, lim)
        r = (ps_neg(a[0]), ps_neg(a[1]))
    elif op == 'conj':
        a = ceval_guard(e[1], env, memo, lim)
        r = (a[0], ps_neg(a[1]))
    else:
        raise ValueError(op)
    memo[key] = (e, r)
    return r


def env_from_t4(envf, lim):
    pass
    cache = {}

    def env(t):
        if t not in cache:
            a, b = envf(t)
            cache[t] = (ps_env(a.c, a.l, a.Q, a.e, lim), ps_env(b.c, b.l, b.Q, b.e, lim))
        return cache[t]
    return env


def guard_ok(E, envf, margin=16):
    pass
    lim = _lim(margin)
    r = ceval_guard(E, env_from_t4(envf, lim), {}, lim)
    return bool(r[0].ok and r[1].ok)


def guard_report(E, envf, margin=16):
    pass
    lim = _lim(margin)
    r = ceval_guard(E, env_from_t4(envf, lim), {}, lim)
    out = []
    for p in r:
        m = max(abs(p.c), p.bL, p.bQ, p.bC, p.bD, 1)
        out.append((p.ok, m.bit_length()))
    return out
