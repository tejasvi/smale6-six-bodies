import sys
import os
import re
import json
from fractions import Fraction as Fr

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
import kt43c_order_v6 as KO

T2, GA = KO.T2, KO.GA
SC = KO.SC
K = 3
PAIRS = KO.PAIRS

def unshift(x, n):
    if isinstance(x, tuple):
        if len(x) == 3 and x[0] == 'add' and x[1] == ('var', x[1][1]) and isinstance(x[2], tuple) and x[2][0] == 'qref':
            v, j = x[1][1], x[2][1]
            assert v == K + j, (v, j)
            return ('var', v)
        if x and x[0] == 'qref':
            raise ValueError('stray qref')
        return tuple(unshift(y, n) for y in x)
    return x

def parse_records(path):
    src = open(path).read()
    kills = {}
    for m in re.finditer(r'^namespace (\S+)\.K(\d+)\n(.*?)^end \1\.K\2', src, re.M | re.S):
        body = KO._def_body(m.group(3), 'KILL')
        if body is not None:
            kills[m.group(2)] = KO._parse_ce_list('[' + body + ']')[0]
    out = []
    for m in re.finditer(r'^namespace (\S+)\.R(\d+)\n(.*?)^end \1\.R\2', src, re.M | re.S):
        num, blk = m.group(2), m.group(3)
        g = lambda nm: KO._def_body(blk, nm)
        pc, hh = KO._ints(g('pcL')), KO._ints(g('hL'))
        cR, cI = KO._ints(g('cRL')), KO._ints(g('cIL'))
        n = len(cR)
        V = [KO._ints(r) for r in re.findall(r'\[([^\[\]]*)\]', g('VL'))]
        rR, rI = KO._ints(g('rRL')), KO._ints(g('rIL'))
        Y = [KO._ints(r) for r in re.findall(r'\[([^\[\]]*)\]', g('YL'))]
        y1rows = [KO._ints(r) for r in re.findall(r'\[([^\[\]]*)\]', g('Y1L'))]
        Y1 = [y1rows[t * 2 * n:(t + 1) * 2 * n] for t in range(K)]
        ell = KO._ints(g('ellL'))
        rect = [KO._ints(g(nm)) for nm in ('rlL', 'rhL', 'ilL', 'ihL')]
        Q = {}
        j = 0
        while g('Q%d' % j) is not None:
            Q[j] = KO._parse_ce_list('[' + g('Q%d' % j) + ']')[0]
            j += 1
        assert len(Q) == n, (num, len(Q), n)
        FLq = KO._parse_ce_list(g('FL'))
        F0 = [unshift(x, n) for x in FLq]

        def subq(x):
            if isinstance(x, tuple):
                if x and x[0] == 'qref':
                    return Q[x[1]]
                return tuple(subq(y) for y in x)
            return x
        Fs = [subq(x) for x in FLq]
        kill0 = unshift(kills[num], n) if num in kills else None
        kills_s = subq(kills[num]) if num in kills else None
        D = {'k': K, 'n': n, 'F': Fs, 'pc': pc, 'h': hh, 'cR': cR, 'cI': cI, 'V': [r[:K] for r in V], 'rR': rR, 'rI': rI,
             'Y': Y, 'Y1': Y1}
        out.append({'num': num, 'D': D, 'F0': F0, 'Q': Q, 'ell': ell, 'rect': rect, 'kill0': kill0, 'kill_s': kills_s})
    return out

def padd(a, b):
    r = dict(a)
    for m, (x, y) in b.items():
        u, v = r.get(m, (Fr(0), Fr(0)))
        r[m] = (u + x, v + y)
    return {m: c for m, c in r.items() if c[0] != 0 or c[1] != 0}

def pneg(a):
    return {m: (-x, -y) for m, (x, y) in a.items()}

def pmul(a, b):
    r = {}
    for m1, (x1, y1) in a.items():
        for m2, (x2, y2) in b.items():
            m = tuple(p + q for p, q in zip(m1, m2))
            u, v = r.get(m, (Fr(0), Fr(0)))
            r[m] = (u + x1 * x2 - y1 * y2, v + x1 * y2 + y1 * x2)
    return {m: c for m, c in r.items() if c[0] != 0 or c[1] != 0}

def peval(e, pc):
    op = e[0]
    if op == 'cst':
        return {(0, 0, 0): (Fr(e[1], SC), Fr(e[2], SC))} if (e[1] or e[2]) else {}
    if op == 'var':
        t = e[1]
        assert t < K, 'Q references an unknown'
        u = [0, 0, 0]
        u[t] = 1
        r = {tuple(u): (Fr(1), Fr(0))}
        if pc[t]:
            r[(0, 0, 0)] = (Fr(pc[t], SC), Fr(0))
        return r
    if op == 'add':
        return padd(peval(e[1], pc), peval(e[2], pc))
    if op == 'sub':
        return padd(peval(e[1], pc), pneg(peval(e[2], pc)))
    if op == 'mul':
        return pmul(peval(e[1], pc), peval(e[2], pc))
    if op == 'neg':
        return pneg(peval(e[1], pc))
    if op == 'conj':
        return {m: (x, -y) for m, (x, y) in peval(e[1], pc).items()}
    raise ValueError(op)

def sci(x):
    v = x * SC
    assert v.denominator == 1, x
    return int(v)

def to_W(rec):
    D = rec['D']
    n = D['n']
    pc = D['pc']
    cR, cI = list(D['cR']), list(D['cI'])
    V = [list(r) for r in D['V']]
    W = [{p: 0 for p in PAIRS} for _ in range(2 * n)]
    rR, rI = list(D['rR']), list(D['rI'])
    C3 = [dict() for _ in range(2 * n)]
    for j in range(n):
        P = peval(rec['Q'][j], pc)
        assert all(sum(m) <= 3 for m in P), ('degree > 3', rec['num'], j)
        for m, (x, y) in P.items():
            if sum(m) == 3:
                tri = tuple(sorted([t for t in range(K) for _ in range(m[t])]))
                C3[j][tri] = C3[j].get(tri, 0) + sci(x)
                C3[n + j][tri] = C3[n + j].get(tri, 0) + sci(y)
        A = P.get((0, 0, 0), (Fr(0), Fr(0)))
        cR[j] += sci(A[0])
        cI[j] += sci(A[1])
        for t in range(K):
            u = [0, 0, 0]
            u[t] = 1
            B = P.get(tuple(u), (Fr(0), Fr(0)))
            V[j][t] += sci(B[0])
            V[n + j][t] += sci(B[1])
        for (s, t) in PAIRS:
            u = [0, 0, 0]
            u[s] += 1
            u[t] += 1
            C = P.get(tuple(u), (Fr(0), Fr(0)))
            W[j][(s, t)] = sci(C[0])
            W[n + j][(s, t)] = sci(C[1])
    DW = dict(D)
    DW.update({'F': rec['F0'], 'cR': cR, 'cI': cI, 'V': V, 'W': W, 'rR': rR, 'rI': rI, 'C3': C3})
    DW['cbnd'] = [cbnd_of(C3[a], D['h']) for a in range(2 * n)]
    return DW

def cbnd_of(c3, h):
    tot = sum(abs(v) * h[u] * h[s] * h[t] for (u, s, t), v in c3.items())
    return -((-tot) // (SC ** 3))

def cpad(c3):
    return {k: (c3.get(k, 0) if k[0] <= k[1] else 0) for k in KO.CKEYS}

def envC4W(D, t):
    n = D['n']
    if t < K:
        return (KO.t4ofTM2(D['pc'][t], [SC if s == t else 0 for s in range(K)], KO.zQ(), 0), KO.t4const(0))
    if t < K + n:
        j = t - K
        zD = {k: 0 for k in KO.DKEYS}
        return (KO.T4(D['cR'][j], D['V'][j][:K], dict(D['W'][j]), cpad(D['C3'][j]), zD, 0),
                KO.T4(D['cI'][j], D['V'][n + j][:K], dict(D['W'][n + j]), cpad(D['C3'][n + j]), dict(zD), 0))
    return (KO.t4const(0), KO.t4const(0))

def envX4W(D, t):
    n = D['n']
    if t < K:
        return (KO.t4ofTM2(D['pc'][t], [SC if s == t else 0 for s in range(K)], KO.zQ(), 0), KO.t4const(0))
    if t < K + n:
        j = t - K
        return (KO.t4ofTM2(D['cR'][j], D['V'][j][:K], dict(D['W'][j]), D['rR'][j] + D['cbnd'][j]),
                KO.t4ofTM2(D['cI'][j], D['V'][n + j][:K], dict(D['W'][n + j]), D['rI'][j] + D['cbnd'][n + j]))
    return (KO.t4const(0), KO.t4const(0))

def mm_of_C(DC):
    n = DC['n']
    Ds = dict(DC)
    Ds['rR'] = [DC['rR'][j] + DC['cbnd'][j] for j in range(n)]
    Ds['rI'] = [DC['rI'][j] + DC['cbnd'][n + j] for j in range(n)]
    return mm_of(Ds)

def rowq_once(D, Mm, envf):
    n, h = D['n'], list(D['h'])
    memo = {}
    R = [KO.c4eval(f, lambda t: envf(D, t), h, memo, False) for f in D['F']]
    frv = [R[a][0] if a < n else R[a - n][1] for a in range(2 * n)]
    r = list(D['rR']) + list(D['rI'])
    out = []
    for a in range(2 * n):
        acc = KO.t4const(0)
        for c in range(2 * n):
            y = KO.t4ofTM2(D['Y'][a][c], [D['Y1'][t][a][c] for t in range(K)], KO.zQ(), 0)
            acc = KO.t4add(acc, KO.t4mul(y, frv[c], h))
        acc = KO.t4canon(acc)
        out.append(KO.t4mag(acc, h) * SC + sum(Mm[a][b] * r[b] for b in range(2 * n)))
    return out

def mm_of(D):
    n = D['n']
    slopes = [[GA.slope3(D['F'][i], K + j, K + n) for j in range(n)] for i in range(n)]
    return T2.parts(D, slopes)[1]

def killval(D, E, envf):
    h = list(D['h'])
    v = KO.c4eval(E, lambda t: envf(D, t), h, {}, False)[0]
    T = (v.c, v.l, {p: v.Q[p] for p in PAIRS}, v.e + KO.t4ca(v, h) + KO.t4da(v, h))
    dev = T2.linmag(T, h) + T2.quadmag(T, h) + T[3]
    return dev, v.c

def slots(DW, rect):
    n, h = DW['n'], list(DW['h'])
    rl, rh, il, ih = rect
    res = []
    for c in range(n):
        Tr = (DW['cR'][c], DW['V'][c][:K], DW['W'][c], DW['rR'][c] + DW['cbnd'][c])
        Ti = (DW['cI'][c], DW['V'][n + c][:K], DW['W'][n + c], DW['rI'][c] + DW['cbnd'][n + c])
        dr = T2.linmag(Tr, h) + T2.quadmag(Tr, h) + Tr[3]
        di = T2.linmag(Ti, h) + T2.quadmag(Ti, h) + Ti[3]
        res.append(rl[c] + dr < Tr[0] and Tr[0] + dr < rh[c] and il[c] + di < Ti[0] and Ti[0] + di < ih[c])
    return res

PROF = 'set_option profiler true in\nset_option profiler.threshold 0 in\n'
