"""same_twin_v1"""
import random
SC = 96
PR = (1 << 61) + 0

P0 = 2305843009213693921


def isp(n):
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True


p = P0
while not (p % 4 == 1 and isp(p)): p += 1
IU = next(pow(a, (p - 1) // 4, p) for a in range(2, 50) if pow(a, (p - 1) // 2, p) == p - 1)


def vals(P, f, q):
    i96 = pow(pow(2, SC, p), -1, p); r = []
    for nd in P:
        t = nd[0]; g = lambda x: r[len(r) - x]
        r.append((f[nd[1]] if t == 'fv' else q[nd[1]] if t == 'pv' else (nd[1] + nd[2] * IU) * i96 if t == 'cst' else g(nd[1]) + g(nd[2]) if t == 'add' else g(nd[1]) - g(nd[2]) if t == 'sub' else g(nd[1]) * g(nd[2]) if t == 'mul'
                  else -g(nd[1]) if t == 'neg' else g(nd[2]) * nd[1] if t == 'smul' else pow(g(nd[1]), -1, p) if t == 'rcp' else g(nd[1])) % p)
    return r


def pinonly(P):
    r = []
    for nd in P:
        t = nd[0]; g = lambda x: r[len(r) - x]
        r.append(False if t == 'fv' else nd[1] < 3 if t == 'pv' else True if t == 'cst' else g(nd[1]) and g(nd[2]) if t in ('add', 'sub', 'mul') else g(nd[2]) if t == 'smul' else g(nd[1]))
    return r


class PL:
    __slots__ = ('t', 'E', 'dg')
    def __init__(s, t, E=0, dg=0): s.t, s.E, s.dg = t, E, dg


OPS = [0]


def addP(a, b, k=1):
    E = max(a.E, b.E); fa, fb = 1 << (E - a.E), k << (E - b.E); d = {c: (x * fa, y * fa) for c, (x, y) in a.t.items()}
    for c, (x, y) in b.t.items():
        u, v = d.get(c, (0, 0)); u, v = u + x * fb, v + y * fb
        if u or v: d[c] = (u, v)
        else: d.pop(c, None)
    OPS[0] += len(a.t) + len(b.t); return PL(d, E, max(a.dg, b.dg))


def mulP(a, b):
    if len(a.t) > len(b.t): a, b = b, a
    d = {}
    for c1, (x, y) in a.t.items():
        for c2, (u, v) in b.t.items():
            c = c1 + c2; r = d.get(c, (0, 0)); d[c] = (r[0] + x * u - y * v, r[1] + x * v + y * u)
    OPS[0] += len(a.t) * len(b.t) * 2; assert a.dg + b.dg < 256; return PL({c: r for c, r in d.items() if r != (0, 0)}, a.E + b.E, a.dg + b.dg)


def eqP(a, b): return not addP(a, b, -1).t


def var(i): return PL({1 << (8 * i): (1, 0)}, 0, 1)


def cst(a, b):
    E = SC
    while E > 0 and a % 2 == 0 and b % 2 == 0: a, b, E = a // 2, b // 2, E - 1
    return PL({0: (a, b)}, E, 0)


def node(nd, regs, fo, N0):
    t = nd[0]; g = lambda x: regs[len(regs) - x] if x <= len(regs) else PL({})
    if t == 'fv': return var(fo + nd[1])
    if t == 'pv': return var(N0 + nd[1] if nd[1] < 3 else nd[1] - 3)
    if t == 'cst': return cst(nd[1], nd[2])
    if t == 'add': return addP(g(nd[1]), g(nd[2]))
    if t == 'sub': return addP(g(nd[1]), g(nd[2]), -1)
    if t == 'neg': return PL({c: (-x, -y) for c, (x, y) in g(nd[1]).t.items()}, g(nd[1]).E, g(nd[1]).dg)
    if t == 'smul': q = g(nd[2]); return PL({c: (x * nd[1], y * nd[1]) for c, (x, y) in q.t.items()}, q.E, q.dg)
    if t == 'mul': return mulP(g(nd[1]), g(nd[2]))
    raise ValueError(nd)


def plan(P1, fo1, nf1, O1, P2, fo2, nf2, O2, N0, MINT=3, MIND=1000):
    """plan1 again and again without the special nodes whose polynomials differ in the two programs"""
    bad = set()
    while True:
        r = plan1(P1, fo1, nf1, O1, P2, fo2, nf2, O2, N0, MINT, MIND, bad)
        if not r[2]['diff']: return r
        bad |= set(r[2]['diff'])


def plan1(P1, fo1, nf1, O1, P2, fo2, nf2, O2, N0, MINT, MIND, bad):
    rng = random.Random(7); z = [rng.randrange(1, p) for _ in range(N0)]; q = [rng.randrange(1, p) for _ in range(3)]
    v1 = vals(P1, z[fo1:fo1 + nf1], q + z[:fo1]); v2 = vals(P2, z[fo2:fo2 + nf2], q + z[:fo2]); b1, b2 = pinonly(P1), pinonly(P2)
    where2 = {}
    for m, v in enumerate(v2): where2.setdefault(v, m)
    OPS[0] = 0; regs, sp1, CT, val = [], [], [], []
    for m, nd in enumerate(P1):
        if nd[0] == 'rcp': CT.append((True, regs[m - nd[1]])); sp1.append(m); val.append(v1[m]); regs.append(var(N0 + 3 + len(CT) - 1)); continue
        P = node(nd, regs, fo1, N0)
        if b1[m] and m not in bad and (len(P.t) >= MINT or P.dg >= MIND) and v1[m] in where2 and b2[where2[v1[m]]] and v1[m] not in val:
            CT.append((False, P)); sp1.append(m); val.append(v1[m]); regs.append(var(N0 + 3 + len(CT) - 1))
        else: regs.append(P)
    r1, n1 = regs, OPS[0]; idx = {v: c for c, v in enumerate(val)}; OPS[0] = 0; regs, sp2, done = [], [], set(); ok = True; diff = []
    for m, nd in enumerate(P2):
        if nd[0] == 'rcp':
            c = idx.get(v2[m])
            if c is None or not CT[c][0]: raise ValueError('rcp node %d of program 2 has no partner' % m)
            ok = ok and eqP(regs[m - nd[1]], CT[c][1]); sp2.append((m, c)); regs.append(var(N0 + 3 + c)); continue
        P = node(nd, regs, fo2, N0); c = idx.get(v2[m])
        if c is not None and not CT[c][0] and b2[m] and c not in done and P.dg > 1:
            e = eqP(P, CT[c][1]); ok = ok and e; done.add(c); sp2.append((m, c)); regs.append(var(N0 + 3 + c))
            if not e: diff.append(sp1[c])
        else: regs.append(P)
    out = [eqP(r1[a], regs[b]) for a, b in zip(O1, O2)]
    return sp1, sp2, dict(diff=diff, ok=ok and all(out), outs=out, values=[v1[a] == v2[b] for a, b in zip(O1, O2)], terms=[len(r1[a].t) for a in O1], ops1=n1, ops2=OPS[0], atoms=len(CT), vars=N0 + 3 + len(CT), maxterms=max(len(x.t) for x in r1 + regs), maxdg=max(x.dg for x in r1 + regs))


if __name__ == '__main__':
    import sys
    import ln_ptm_v2_path
    import ln_ptm_v2 as LN, ln_ptm_ne_v1 as NE, ne_kill_v1 as NK, ntc_prog_v1 as NP
    LN.set_sc(96); FP, FO = NP.prog_rows(); KP, KO, DK = NP.prog_kill(); FU, OU = NE.prog_U_ne(); FF, OF = NE.prog_F_ne('NTep'); K0, K0O, _, _, _ = NK.kill_prog_full('NTep')
    for nm, a in (('U rows', (FP, 0, 8, FO[:2], FU, 0, 2, OU)), ('F rows', (FP, 0, 8, FO[2:], FF, 2, 6, OF)), ('kill', (KP, 0, 8, KO, K0, 2, 6, K0O))):
        sp1, sp2, st = plan(*a, 8); print(nm, st); print('   sp1', sp1); print('   sp2', sp2)
