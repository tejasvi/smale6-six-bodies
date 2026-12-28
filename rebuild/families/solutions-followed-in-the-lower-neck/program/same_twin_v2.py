"""same_twin_v2"""
import os, random, sys

import same_twin_v1 as S1
from same_twin_v1 import PL, OPS, addP, mulP, eqP, var, vals, pinonly, p


def node(nd, regs, fo, N0): return (regs[len(regs) - nd[1]] if nd[1] <= len(regs) else PL({})) if nd[0] == 'norm' else S1.node(nd, regs, fo, N0)


def refs(nd): return (nd[1], nd[2]) if nd[0] in ('add', 'sub', 'mul') else (nd[2],) if nd[0] == 'smul' else (nd[1],) if nd[0] in ('neg', 'conj', 'rcp', 'norm') else ()


def finals(P, O, single):
    """single-term pin nodes that are read by a node which is not one (or are outputs)"""
    r = set(k for k in O if single[k])
    for m, nd in enumerate(P):
        if not single[m]:
            for x in refs(nd):
                if single[m - x]: r.add(m - x)
    return r


def singles(P):
    """pin-only nodes that are products of pins (coefficient 1) : exponent dict or None"""
    r = []; one = 1 << S1.SC
    for m, nd in enumerate(P):
        t = nd[0]; g = lambda x: r[m - x]
        if t == 'pv' and nd[1] < 3: e = {nd[1]: 1}
        elif t == 'cst' and nd[1] == one and not nd[2]: e = {}
        elif t == 'mul' and g(nd[1]) is not None and g(nd[2]) is not None: e = dict(g(nd[1])); [e.__setitem__(k, e.get(k, 0) + v) for k, v in g(nd[2]).items()]
        elif t == 'norm': e = g(nd[1])
        else: e = None
        r.append(e)
    return r


def best(P1, fo1, nf1, O1, P2, fo2, nf2, O2, N0):
    """first plan that proves the equality: v1's plans (multi-term special nodes), then single monomials as special nodes: none, all of degree >= d, then every subset of the big common monomials (few first)"""
    import itertools
    args = (P1, fo1, nf1, O1, P2, fo2, nf2, O2, N0)
    def tr(*a, **k):
        try: r = plan(*args, *a, **k)
        except (AssertionError, ValueError): return None
        return r if r[2]['ok'] else None
    for a in ((3,), (6,), (12,), (40,), (1000,)) + tuple((M, 1000, d) for M in (3, 1000) for d in (150, 100, 70, 40, 20)):
        r = tr(*a)
        if r: return r
    s1, s2 = singles(P1), singles(P2); e = lambda S, P, O: {tuple(sorted(S[m].items())) for m in finals(P, O, [x is not None for x in S])}; common = sorted((x for x in e(s1, P1, O1) & e(s2, P2, O2) if sum(v for _, v in x) >= 12), key=lambda x: -sum(v for _, v in x))
    extra = {x for x in e(s1, P1, O1) | {tuple(sorted(d.items())) for m, d in enumerate(s1) if d is not None and m in finals(P1, [], [x is not None for x in s1])} if sum(v for _, v in x) >= 80} - set(common)
    for M in (3, 1000):
        for X in (set(), extra):
            for n in range(0, len(common) + 1):
                for S in itertools.combinations(common, n):
                    r = tr(M, 1000, 1, only=set(S) | X)
                    if r: return r
    raise SystemExit('programs differ or no plan')


def plan(P1, fo1, nf1, O1, P2, fo2, nf2, O2, N0, MINT=3, MIND=1000, MONO=0, only=None):
    bad = set()
    while True:
        r = plan1(P1, fo1, nf1, O1, P2, fo2, nf2, O2, N0, MINT, MIND, MONO, bad, only)
        if not r[2]['diff']: return r
        bad |= set(r[2]['diff'])


def plan1(P1, fo1, nf1, O1, P2, fo2, nf2, O2, N0, MINT, MIND, MONO, bad, only=None):
    rng = random.Random(7); z = [rng.randrange(1, p) for _ in range(N0)]; q = [rng.randrange(1, p) for _ in range(3)]
    v1 = vals(P1, z[fo1:fo1 + nf1], q + z[:fo1]); v2 = vals(P2, z[fo2:fo2 + nf2], q + z[:fo2]); b1, b2 = pinonly(P1), pinonly(P2); s1, s2 = singles(P1), singles(P2); f1, f2 = finals(P1, O1, [x is not None for x in s1]), finals(P2, O2, [x is not None for x in s2])
    where2, mono2 = {}, {}
    for m, v in enumerate(v2):
        where2.setdefault(v, m)
        if m in f2: mono2.setdefault(v, m)
    OPS[0] = 0; regs, sp1, CT, val = [], [], [], []; ismono = []
    for m, nd in enumerate(P1):
        if nd[0] == 'rcp': CT.append((True, regs[m - nd[1]])); sp1.append(m); val.append(v1[m]); ismono.append(False); regs.append(var(N0 + 3 + len(CT) - 1)); continue
        P = node(nd, regs, fo1, N0); mo = MONO and m in f1 and sum(s1[m].values()) >= MONO and (v1[m] in mono2 if only is None else tuple(sorted(s1[m].items())) in only)
        if s1[m] is not None: ok1 = mo
        else: ok1 = (len(P.t) >= MINT or P.dg >= MIND) and v1[m] in where2 and b2[where2[v1[m]]]
        if b1[m] and m not in bad and ok1 and v1[m] not in val:
            CT.append((False, P)); sp1.append(m); val.append(v1[m]); ismono.append(bool(mo)); regs.append(var(N0 + 3 + len(CT) - 1))
        else: regs.append(P)
    r1, n1 = regs, OPS[0]; idx = {v: c for c, v in enumerate(val)}; OPS[0] = 0; regs, sp2, done = [], [], set(); ok = True; diff = []; lost = []
    for m, nd in enumerate(P2):
        if nd[0] == 'rcp':
            c = idx.get(v2[m])
            if c is None or not CT[c][0]: raise ValueError('rcp node %d of program 2 has no partner' % m)
            ok = ok and eqP(regs[m - nd[1]], CT[c][1]); sp2.append((m, c)); regs.append(var(N0 + 3 + c)); continue
        P = node(nd, regs, fo2, N0); c = idx.get(v2[m])
        if c is not None and not CT[c][0] and b2[m] and P.dg > 1 and (c not in done or ismono[c]) and (not ismono[c] or m in f2):
            e = eqP(P, CT[c][1]); ok = ok and e; done.add(c); sp2.append((m, c)); regs.append(var(N0 + 3 + c))
            if not e: diff.append(sp1[c])
        else: regs.append(P)
    lost = [sp1[c] for c in range(len(CT)) if c not in done and not CT[c][0]]
    out = [eqP(r1[a], regs[b]) for a, b in zip(O1, O2)]
    return sp1, sp2, dict(diff=diff or (lost if not all(out) and only is None else []), ok=ok and all(out), outs=out, values=[v1[a] == v2[b] for a, b in zip(O1, O2)], terms=[len(r1[a].t) for a in O1], ops1=n1, ops2=OPS[0], atoms=len(CT), vars=N0 + 3 + len(CT), maxterms=max(len(x.t) for x in r1 + regs), maxdg=max(x.dg for x in r1 + regs))


if __name__ == '__main__':
    import time
    import charts_c5_v3 as CC
    N0 = 8
    for k in [int(x) for x in sys.argv[1:]]:
        for ch in ('Ls', 'Lb', 'K0', 'U'):
            c = CC.c5(ch, k); t = time.time()
            for nm, a in (('root', (c.FP, 0, N0, c.FO[:2], c.FU, 0, 2, c.OU, N0)), ('fibre', (c.FP, 0, N0, c.FO[2:], c.FF, 2, 6, c.OF, N0))):
                s1, s2, st = best(*a); print(k, ch, nm, {q: st[q] for q in ('ok', 'atoms', 'maxterms', 'maxdg', 'ops1', 'ops2')}, '%.1f s' % (time.time() - t))
