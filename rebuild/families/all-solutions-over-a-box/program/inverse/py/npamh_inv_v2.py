import sys
import json
sys.dont_write_bytecode = True
sys.setrecursionlimit(1000000)
SC = 2 ** 80
ONE = ('cst', SC, 0)


def to_tuple(e):
    if e[0] in ('cst', 'var'):
        return tuple(e)
    return (e[0],) + tuple(to_tuple(x) for x in e[1:])


def to_list(e):
    if e[0] in ('cst', 'var'):
        return list(e)
    return [e[0]] + [to_list(x) for x in e[1:]]


class Clr:
    def __init__(self, slots, k=3):
        self.slots = list(slots)
        self.var = {k + j: i for i, j in enumerate(self.slots)}
        self.k = k
        self.m = len(self.slots)
        self.zero = (0,) * self.m
        self.memo = {}
        self.pmemo = {}

    def unit(self, i):
        return tuple(1 if a == i else 0 for a in range(self.m))

    def mono(self, d, c):
        pass
        key = (d, c)
        if key in self.pmemo:
            return self.pmemo[key]
        fac = []
        for i, j in enumerate(self.slots):
            v = ('var', self.k + j)
            fac += [v] * d[i]
            fac += [('conj', v)] * c[i]
        if not fac:
            r = None
        else:
            while len(fac) > 1:
                nxt = []
                for a in range(0, len(fac) - 1, 2):
                    nxt.append(('mul', fac[a], fac[a + 1]))
                if len(fac) % 2:
                    nxt.append(fac[-1])
                fac = nxt
            r = fac[0]
        self.pmemo[key] = r
        return r

    def mulz(self, n, d, c):
        m = self.mono(d, c)
        if m is None:
            return n
        if n == ONE:
            return m
        return ('mul', n, m)

    def clr(self, e):
        key = id(e)
        if key in self.memo:
            return self.memo[key][1]
        op = e[0]
        z = self.zero
        if op == 'cst':
            r = (e, z, z)
        elif op == 'var':
            if e[1] in self.var:
                r = (ONE, self.unit(self.var[e[1]]), z)
            else:
                r = (e, z, z)
        elif op in ('add', 'sub'):
            na, da, ca = self.clr(e[1])
            nb, db, cb = self.clr(e[2])
            d = tuple(max(a, b) for a, b in zip(da, db))
            c = tuple(max(a, b) for a, b in zip(ca, cb))
            A = self.mulz(na, tuple(x - y for x, y in zip(d, da)), tuple(x - y for x, y in zip(c, ca)))
            B = self.mulz(nb, tuple(x - y for x, y in zip(d, db)), tuple(x - y for x, y in zip(c, cb)))
            r = ((op, A, B), d, c)
        elif op == 'mul':
            na, da, ca = self.clr(e[1])
            nb, db, cb = self.clr(e[2])
            if na == ONE:
                n = nb
            elif nb == ONE:
                n = na
            else:
                n = ('mul', na, nb)
            r = (n, tuple(a + b for a, b in zip(da, db)), tuple(a + b for a, b in zip(ca, cb)))
        elif op == 'neg':
            na, da, ca = self.clr(e[1])
            r = (('neg', na), da, ca)
        elif op == 'conj':
            na, da, ca = self.clr(e[1])
            r = (('conj', na), ca, da)
        else:
            raise ValueError('op %s' % op)
        self.memo[key] = (e, r)
        return r

    def row(self, e):
        n, d, c = self.clr(e)
        assert all(x == 0 for x in c), 'row with conj denominators'
        return n, d

    def kill(self, e):
        pass
        n, d, c = self.clr(e)
        u = tuple(max(a, b) for a, b in zip(d, c))
        return self.mulz(n, tuple(x - y for x, y in zip(u, d)), tuple(x - y for x, y in zip(u, c))), d, c


def feval(e, env, memo):
    key = id(e)
    if key in memo:
        return memo[key][1]
    op = e[0]
    if op == 'cst':
        r = complex(e[1] / SC, e[2] / SC)
    elif op == 'var':
        r = env[e[1]]
    elif op == 'add':
        r = feval(e[1], env, memo) + feval(e[2], env, memo)
    elif op == 'sub':
        r = feval(e[1], env, memo) - feval(e[2], env, memo)
    elif op == 'mul':
        r = feval(e[1], env, memo) * feval(e[2], env, memo)
    elif op == 'neg':
        r = -feval(e[1], env, memo)
    elif op == 'conj':
        r = feval(e[1], env, memo).conjugate()
    else:
        raise ValueError(op)
    memo[key] = (e, r)
    return r


def fabs_eval(e, env, memo):
    pass
    key = id(e)
    if key in memo:
        return memo[key][1]
    op = e[0]
    if op == 'cst':
        r = abs(complex(e[1] / SC, e[2] / SC))
    elif op == 'var':
        r = abs(env[e[1]])
    elif op in ('add', 'sub', 'mul'):
        a, b = fabs_eval(e[1], env, memo), fabs_eval(e[2], env, memo)
        r = a * b if op == 'mul' else a + b
    else:
        r = fabs_eval(e[1], env, memo)
    memo[key] = (e, r)
    return r


def parse_slots(a, i):
    return [int(x) for x in a[i].split(',')] if len(a) > i else [2, 3, 6]


def mode_trees(a):
    tin, key, out = a[:3]
    slots = parse_slots(a, 3)
    TR = json.load(open(tin))
    k, n = int(TR['k']), int(TR['n'])
    spec = TR['kinds'][key]
    C = Clr(slots, k)
    rows, rdeg = [], []
    for r in spec['rows']:
        nr, d = C.row(to_tuple(r))
        rows.append(to_list(nr))
        rdeg.append(list(d))
    kills, kdeg = {}, {}
    for kid, e in spec['kills'].items():
        nk, d, c = C.kill(to_tuple(e))
        kills[kid] = to_list(nk)
        kdeg[kid] = [list(d), list(c)]
    ex = ['var', k + slots[0]]
    ey = ['var', k + slots[1]]
    nzx = [['var', k + j] for j in slots[2:]]
    kind = {'rows': rows, 'kills': kills, 'ex': ex, 'ey': ey, 'nzx': nzx, 'sg': spec.get('sg', []),
            'row_deg': rdeg, 'kill_deg': kdeg, 'slots': slots, 'orig_ex': spec.get('ex'), 'orig_ey': spec.get('ey')}
    with open(out, 'x') as fo:
        json.dump({'k': k, 'n': n, 'format': 'npamh_inv_v2 TEST trees (inverted chart Z_j = 1 / zeta_j, j in %s)' % slots,
                   'source': tin, 'kinds': {key: kind}}, fo)
    print('WROTE', out, 'key', key, 'slots', slots, 'row_deg', rdeg, 'kills', len(kills))
    for kid in kdeg:
        print('  kill', kid, 'den d', kdeg[kid][0], 'c', kdeg[kid][1])


def mode_seeds(a):
    sin, key, out = a[:3]
    slots = parse_slots(a, 3)
    S = json.load(open(sin))
    seeds = []
    for s in S['seeds']:
        if s.get('key') != key:
            continue
        z = [complex(float(x), float(y)) for x, y in s['zeta']]
        for j in slots:
            z[j] = 1 / z[j]
        t = dict(s)
        t['zeta'] = [[repr(c.real), repr(c.imag)] for c in z]
        seeds.append(t)
    S2 = dict(S)
    S2['seeds'] = seeds
    S2['inv_slots'] = slots
    with open(out, 'x') as fo:
        json.dump(S2, fo)
    print('WROTE', out, len(seeds), 'seeds', key, 'slots', slots)


def mode_check(a):
    tin, tinv, key, sin, W, Q, T = a[:7]
    TR = json.load(open(tin))
    TI = json.load(open(tinv))
    k = int(TR['k'])
    spec, ispec = TR['kinds'][key], TI['kinds'][key]
    slots = ispec['slots']
    S = json.load(open(sin))
    par = [complex(float(W)), complex(float(Q)), complex(float(T))]
    rows = [to_tuple(r) for r in spec['rows']]
    irows = [to_tuple(r) for r in ispec['rows']]
    kills = {kid: to_tuple(e) for kid, e in spec['kills'].items()}
    ikills = {kid: to_tuple(e) for kid, e in ispec['kills'].items()}
    worst_row, worst_kill, nsd, nskip = 0.0, 0.0, 0, 0
    for s in S['seeds']:
        if s.get('key') != key:
            continue
        nsd += 1
        z = [complex(float(x), float(y)) for x, y in s['zeta']]
        Z = list(z)
        for j in slots:
            Z[j] = 1 / z[j]
        env, ienv = par + z, par + Z
        m1, m2, m3, m4 = {}, {}, {}, {}
        for i, (r, ir) in enumerate(zip(rows, irows)):
            d = ispec['row_deg'][i]
            mult = 1
            for q, j in enumerate(slots):
                mult *= Z[j] ** d[q]
            v0 = feval(r, env, m1) * mult
            v1 = feval(ir, ienv, m2)
            sc = fabs_eval(ir, ienv, m3)
            worst_row = max(worst_row, abs(v1 - v0) / max(sc, 1e-300))
        for kid in kills:
            v0 = feval(kills[kid], env, m1)
            v1 = feval(ikills[kid], ienv, m2)
            d, c = ispec['kill_deg'][kid]
            try:
                mult = 1.0
                for q, j in enumerate(slots):
                    mult *= abs(Z[j]) ** (2 * max(d[q], c[q]))
                sc = fabs_eval(ikills[kid], ienv, m4)
                worst_kill = max(worst_kill, abs(v1 - v0 * mult) / max(sc, 1e-300))
            except OverflowError:
                nskip += 1
    print('CHECK seeds %d slots %s worst_row_rel %.3e worst_kill_rel %.3e (overflow skips %d)' % (nsd, slots, worst_row, worst_kill,
                                                                                                  nskip))


if __name__ == '__main__':
    {'trees': mode_trees, 'seeds': mode_seeds, 'check': mode_check}[sys.argv[1]](sys.argv[2:])
