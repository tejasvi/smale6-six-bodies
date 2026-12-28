#!/usr/bin/env python3
"""short_rows_v1.py:
ONE PTM program per chart with the base quantities computed ONCE (ln_ptm_v2.base_trace: S, C, Pv, Qv, G, m1, m2, m3, tau3, T, Fn, kTn, Tp, Tm; the codegen rows
take them as registers), unknowns fv0 .. fv7 = U2, V3, X, Y, C12, C13, C23, Wi, pins pv0 .. pv2 = e, s = q^4, v; rows Q', B' (U kind, ln_ptm_v2.u_parts) and the
6 chart rows: 'Ses' = fam_ses_v1.rows_Ses (chart S, weights e^2 q^4; classes Sb / So / Ss), 'W2' = fam_corner_v1.rows_W2 (chart W2, the Bxa classes Bx00 .. Bx11).
These are exactly the programs my records check (ln_ptm_ses_v1 / ln_ptm_w2e_v1 prog_U + prog_F), only joined, so the e powers are divided out as in the records
(divided fibre rows) and common factors stay factored. link(): node m = instruction m, constants EXACT (dyadic cst / cstD; the old rows_*_pk2_v1 replayed the
fixed-point constants as floats, so 1/3 was rounded), the one rcp (1/3) = a 9th unknown r with the row 3 r - 1 = 0.
  prog_rows(ch) -> (FP, FO);  body(ch) -> (BODY, OUTB, N);  kernel(ch, settings) -> pk2fast_v3.Kernel on the short body;  check(ch, n) -> exact comparison
  with the old separate programs at n random Gaussian-rational points (True per row).
Kit folders: env QHI_KITPY, PK2K."""
import os
import sys

for _p in (os.path.dirname(os.path.abspath(__file__)),):
    if _p not in sys.path:
        sys.path.insert(0, _p)
import ln_ptm_v2 as LN  # noqa: E402
LN.set_sc(96)
import fam_ses_v1 as FS  # noqa: E402
import fam_corner_v1 as FC  # noqa: E402
import ln_ptm_ses_v1 as LSES  # noqa: E402
import ln_ptm_w2e_v1 as LW2  # noqa: E402

SC = 96


def prune(nodes, outs):
    """drop the nodes not reachable from outs (back-offset format); returns (nodes2, remap)"""
    n = len(nodes)
    need = [False] * n
    stack = list(outs)
    while stack:
        i = stack.pop()
        if need[i]:
            continue
        need[i] = True
        nd = nodes[i]
        t = nd[0]
        if t in ('add', 'sub', 'mul'):
            stack += [i - nd[1], i - nd[2]]
        elif t in ('neg', 'norm', 'rcp'):
            stack.append(i - nd[1])
        elif t == 'smul':
            stack.append(i - nd[2])
        elif t not in ('fv', 'pv', 'bv', 'cst'):
            raise ValueError(nd)
    remap, out = {}, []
    for i in range(n):
        if not need[i]:
            continue
        nd = nodes[i]
        t = nd[0]
        j = len(out)
        if t in ('add', 'sub', 'mul'):
            nd2 = (t, j - remap[i - nd[1]], j - remap[i - nd[2]])
        elif t in ('neg', 'norm'):
            nd2 = (t, j - remap[i - nd[1]])
        elif t == 'smul':
            nd2 = (t, nd[1], j - remap[i - nd[2]])
        elif t == 'rcp':
            nd2 = (t, j - remap[i - nd[1]], nd[2])
        else:
            nd2 = nd
        remap[i] = j
        out.append(nd2)
    return out, remap


def prog_rows(ch):
    P = LN.Prog()
    Bq = LN.base_trace(P)
    Z = [LN.fv(P, j) for j in range(8)]
    U2, V3 = Z[0], Z[1]
    Q, w = LN.u_parts(Bq, U2)
    Brow = Bq['m3'] * Bq['Tp'] * V3 + Bq['Tp'] + U2 * w
    U3 = Bq['iu'] * U2 + Bq['G'] * V3
    if ch == 'Ses':
        V = dict(g=Bq['e'], s=Bq['s'], m2=Bq['m2'], m3=Bq['m3'], U2=U2, U3=U3, X=Z[2], Y=Z[3], C12=Z[4], C13=Z[5], C23=Z[6], Wi=Z[7])
        R = FS.rows_Ses(V)
    elif ch == 'W2':
        V = dict(g=Bq['e'], Q12=Bq['s2'] * Bq['s'], m2=Bq['m2'], m3=Bq['m3'], U2=U2, U3=U3, X=Z[2], Y=Z[3], C12=Z[4], C13=Z[5], C23=Z[6], Wi=Z[7])
        R = FC.rows_W2(V)
    else:
        raise ValueError(ch)
    R = [Q, Brow] + list(R)
    nodes, rm = prune(P.nodes, [r.i for r in R])
    return nodes, [rm[r.i] for r in R]


def link(FP, FO, N0):
    """the PK2 chart body of a PTM program; every rcp node = one extra unknown r with the row v r - 1 = 0 at the end"""
    nr = sum(1 for nd in FP if nd[0] == 'rcp')
    N = N0 + nr
    b0 = N + 3
    body, rc = [], []
    for m, nd in enumerate(FP):
        t = nd[0]

        def rg(x, m=m):
            return b0 + m - x
        if t == 'pv':
            assert nd[1] < 3
            body.append(('kmul', N + nd[1], 1, 0))
        elif t == 'fv':
            assert nd[1] < N0
            body.append(('kmul', nd[1], 1, 0))
        elif t == 'cst':
            a, b = nd[1], nd[2]
            k = SC
            while k > 0 and (a | b) % 2 ** k:
                k -= 1
            body.append(('cst', a >> SC, b >> SC) if k == SC else ('cstD', a >> k, b >> k, SC - k))
        elif t in ('add', 'sub', 'mul'):
            body.append((t, rg(nd[1]), rg(nd[2])))
        elif t == 'neg':
            body.append(('neg', rg(nd[1])))
        elif t == 'smul':
            body.append(('kmul', rg(nd[2]), nd[1], 0))
        elif t == 'rcp':
            body.append(('kmul', N0 + len(rc), 1, 0))
            rc.append(rg(nd[1]))
        else:
            raise ValueError(nd)
    outB = [b0 + k for k in FO]
    for j, r in enumerate(rc):
        i = b0 + len(body)
        body += [('mul', r, N0 + j), ('cst', 1, 0), ('sub', i, i + 1)]
        outB.append(i + 2)
    return body, outB, N


def body(ch):
    FP, FO = prog_rows(ch)
    return link(FP, FO, 8)


def kernel(ch, st):
    """the 8 unknowns and r = 1/3)"""
    import pk2fast_v3 as PF
    import pk2_gen_v7 as G
    BODY, OUTB, N = body(ch)

    class RM:
        NX = N
    old = (G.load_rows, G.chart_body)
    G.load_rows = lambda p: RM
    G.chart_body = lambda rm, n: (BODY, OUTB)
    try:
        K = PF.Kernel('short_%s' % ch, *st)
    finally:
        G.load_rows, G.chart_body = old
    return K


def ev(prog, fins, pins, one):
    """exact values of a PTM program (rcp = inverse) on ring elements with + - * and .inv()"""
    r = []
    for nd in prog:
        t = nd[0]

        def g(x):
            return r[len(r) - x]
        if t == 'fv':
            r.append(fins[nd[1]])
        elif t == 'pv':
            r.append(pins[nd[1]])
        elif t == 'cst':
            r.append(one(nd[1], nd[2]))
        elif t == 'add':
            r.append(g(nd[1]) + g(nd[2]))
        elif t == 'sub':
            r.append(g(nd[1]) - g(nd[2]))
        elif t == 'mul':
            r.append(g(nd[1]) * g(nd[2]))
        elif t == 'neg':
            r.append(-g(nd[1]))
        elif t == 'smul':
            r.append(g(nd[2]) * nd[1])
        else:
            r.append(g(nd[1]).inv())
    return r


def check(ch, n=4, seed=3):
    import random
    from fractions import Fraction as F

    class Zq:
        def __init__(s, r, i=0):
            s.r, s.i = F(r), F(i)

        def __add__(s, o):
            return Zq(s.r + o.r, s.i + o.i)

        def __sub__(s, o):
            return Zq(s.r - o.r, s.i - o.i)

        def __neg__(s):
            return Zq(-s.r, -s.i)

        def __mul__(s, o):
            return Zq(s.r * o, s.i * o) if isinstance(o, int) else Zq(s.r * o.r - s.i * o.i, s.r * o.i + s.i * o.r)

        def inv(s):
            m = s.r ** 2 + s.i ** 2
            return Zq(s.r / m, -s.i / m)

        def __eq__(s, o):
            return s.r == o.r and s.i == o.i

    def one(a, b):
        return Zq(F(a, 2 ** SC), F(b, 2 ** SC))
    rng = random.Random(seed)

    def q():
        return F(rng.randint(-30, 30), rng.randint(1, 20))
    FP, FO = prog_rows(ch)
    if ch == 'Ses':
        FU, OU = LSES.prog_U_ses()
        FF, OF = LSES.prog_F_ses('Ses')
    else:
        FU, OU = LW2.prog_U_w2e()
        FF, OF = LW2.prog_F_w2e('W2')
    res = []
    for _ in range(n):
        pins = [Zq(q()) for _ in range(3)]
        x = [Zq(q(), q()) for _ in range(8)]
        r = ev(FP, x, pins, one)
        A = [r[k] for k in FO]
        u = ev(FU, x[:2], pins, one)
        f = ev(FF, x[2:], pins + x[:2], one)
        B = [u[k] for k in OU] + [f[k] for k in OF]
        res.append([a == b for a, b in zip(A, B)])
    return res, len(FP), len(FU) + len(FF)


