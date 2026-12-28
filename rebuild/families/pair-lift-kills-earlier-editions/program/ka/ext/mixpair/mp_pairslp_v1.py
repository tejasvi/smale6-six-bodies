#!/usr/bin/env python3


# ('v', i) ('c', kr, ki) ('a', a, b) ('s', a, b) ('m', a, b) ('n', a) ('k', a, kr, ki) ('p', a, m). No memoisation (the Lean
# transform emits without CSE). kind[j] in {'zero', 'one', ('var', e)}; register 0 = ('v', tau_var); tauR = 0.
# selftest: float evaluation of the pair program at (c, eta, tau) against the rows at c +- t etahat (t^2 = tau).
import cmath
import random
import sys

sys.path.insert(0, '/pair-lift-kit/src/s22/py')
sys.path.insert(0, '/pair-lift-kit/src/s24/py')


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


class SLPLike:
    def __init__(self, ins, out):
        self.ins, self.out = list(ins), list(out)

    def counts(self):
        cnt = {}
        for x in self.ins:
            cnt[x[0]] = cnt.get(x[0], 0) + 1
        return cnt, cnt.get('m', 0) + sum(x[2] - 1 for x in self.ins if x[0] == 'p')


def fact_pair_slp(xi, cls='mix1'):
    """the reduced pair program of the factored chart: kinds a2 -> zero, xi -> one, others -> var e (e = 0..3)."""
    import hotm_exact_v1 as HX
    import mp_charts_v1 as MC
    ch = MC.FChart(cls)
    rows = HX.SLP(ch.F, ch.pars + ch.unk)
    k, n = 3, 6
    kind, e = [], 0
    for j in range(n):
        if j == 0:
            kind.append('zero')
        elif j == xi:
            kind.append('one')
        else:
            kind.append(('var', e))
            e += 1
    tau_var = k + n + e
    pp, img = pair_prog(k, n, tau_var, kind, rows.ins)
    po = pair_out(img, rows.out)
    return rows, SLPLike(pp, po), kind, tau_var


def selftest():
    rnd = random.Random(5)
    ok = True
    for xi in (1, 2, 3, 4, 5):
        rows, ps, kind, tau_var = fact_pair_slp(xi)
        assert wfb(rows.ins), 'rows program not well formed'
        nu = len(ps.out)
        par = [complex(rnd.uniform(0.5, 2), 0), complex(rnd.uniform(0.5, 2), 0), complex(rnd.uniform(0.2, 0.9), 0)]
        c = [complex(rnd.uniform(-1, 1), rnd.uniform(-1, 1)) for _ in range(6)]
        eta = [complex(rnd.uniform(-1, 1), rnd.uniform(-1, 1)) for _ in range(4)]
        t = complex(rnd.uniform(-1, 1), rnd.uniform(-1, 1))
        tau = t * t
        u = c + eta + [tau]
        envN = lambda i: par[i] if i < 3 else (u[i - 3] if i < 3 + len(u) else 0)  # noqa: E731
        RN = ceval(envN, ps.ins)
        img_vals = None
        for sgn in (1, -1):
            eh = []
            for j in range(6):
                kd = kind[j]
                eh.append(0 if kd == 'zero' else (1 if kd == 'one' else eta[kd[1]]))
            z = [c[j] + sgn * t * eh[j] for j in range(6)]
            envO = lambda i: par[i] if i < 3 else (z[i - 3] if i < 9 else 0)  # noqa: E731
            RO = ceval(envO, rows.ins)
            # reconstruct A + sgn t B for each output from the pair outputs
            nA = len(rows.out)
            Bs = ps.out[nA:]
            bi = 0
            err = 0.0
            for o_i, o in enumerate(rows.out):
                A = RN[ps.out[o_i]]
                # B present iff the transform gave a B register; recompute via the image list
                _, img = pair_prog(3, 6, tau_var, kind, rows.ins)
                B = RN[img[o][1]] if img[o][1] is not None else 0
                err = max(err, abs(RO[o] - (A + sgn * t * B)) / (1 + abs(RO[o])))
            ok = ok and err < 1e-10
        print(f'xi {xi}: rows {len(rows.ins)} ins -> pair {len(ps.ins)} ins, outputs {nu} (nu = 6 + 4 + 1 = 11?), '
              f'counts {ps.counts()}, max rel err {err:.2e}')
        ok = ok and nu == 11
    print('SELFTEST pair transform mirror:', 'OK' if ok else 'FAIL')
    return ok


if __name__ == '__main__':
    selftest()
