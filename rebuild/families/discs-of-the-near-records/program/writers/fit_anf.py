# The sum with a running correction is the method of A. Neumaier (1974) in the order of steps of the function sum() of CPython:
# Copyright (c) 2001-2025 Python Software Foundation, PSF-2.0; the licence text stands in THIRD_PARTY of this release.






#!/usr/bin/env python3
"""As fit_an.py, with the faster forms of the three tests from NPGOWNH5.FastChkV1.
usage: fit_anf.py emit RECORD.json CONSTANTS CELLS.jsonl PAIRS OUTDIR MODULE K OPTION DEPTH
  RECORD     box, layout and the tube of the first unknown for each root        CONSTANTS  folder with the lines d_<cell>_g<group> (centre and radius of a group)
  CELLS      one line a cell with its region                                    PAIRS      root:cell, comma between them
  K, OPTION  power of the third parameter less 2; 0 = PM, 1 = MM or MP, 2 = MP with the groups exchanged        DEPTH  most splits
Every number is checked here by an exact copy of the test that Lean evaluates; floating point is only used to find the approximating polynomials."""
import sys
import os
import json
import math
from fractions import Fraction as Fr
from functools import lru_cache
from operator import mul

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import hsub_gen_v7L as G  # noqa: E402

sys.set_int_max_str_digits(0)
DEG = G.DEG


# ------------------------------------------------------------------ exact Taylor shift (mirror of NOW1.shiftN / shift3)
@lru_cache(maxsize=4096)
def binom_row(a, b, j):
    """coefficients (in u) of (a + b u)^j"""
    out = [1]
    for _ in range(j):
        out = G.convL(out, [a, b])
    return out


def shift_rows(a, b, d, n):
    """row i: the factors with which p_0 .. p_n enter the coefficient of u^i in sum_j p_j (a + b u)^j d^(n - j)"""
    return list(zip(*([c * d ** (n - j) for c in binom_row(a, b, j)] + [0] * (n - j) for j in range(n + 1))))


def shift3(S, sh, n=DEG):
    """the shift in all three variables; S has n + 1 entries in each direction"""
    M0, M1, M2 = (shift_rows(a, b, d, n) for a, b, d in sh)
    S = [[[sum(map(mul, m, l)) for m in M2] for l in L] for L in S]
    S = [[[sum(map(mul, m, q)) for q in zip(*L)] for m in M1] for L in S]
    S = [list(zip(*L)) for L in zip(*S)]
    return [[[sum(map(mul, m, q)) for q in L] for L in S] for m in M0]


def shp(rc, rh, cs, hs, i):
    g = math.gcd(math.gcd(abs(cs[i] - rc[i]), hs[i]), rh[i])
    return ((cs[i] - rc[i]) // g, hs[i] // g, rh[i] // g)


# ------------------------------------------------------------------ the sub-box check (mirror of grdBS / finBS)
def check_sub(rc, rh, cs, hs, Sr0, Si0, rad0, re, im, A, k, mm):
    qn, zr, zi, ps, pr, Qh = A
    c0, c1, c2 = cs
    h0, h1, h2 = hs
    sh = [shp(rc, rh, cs, hs, i) for i in range(3)]
    shok = all(d > 0 and rh[i] > 0 and d * (cs[i] - rc[i]) == a * rh[i] and d * hs[i] == b * rh[i] for i, (a, b, d) in enumerate(sh))
    DS = sh[0][2] ** DEG * sh[1][2] ** DEG * sh[2][2] ** DEG
    Sr = shift3(Sr0, sh)
    Si = shift3(Si0, sh)
    N = 60 * k + 184
    Y = G.add3(G.mulx0(G.emb1([2 * c1, 2 * h1]), pr), [[[-(1 << 120)]]])
    tl = G.powL([c2, h2], k + 2)

    def Cpoly(r, K0):
        return G.add3(G.add3(G.add3([[[K0 * (1 << (60 * k + 56))]]], G.smul3(G.gget(r, 1) * (1 << (60 * k + 60)), G.emb0(ps))),
                             G.smul3(G.gget(r, 2) * (1 << (60 * k)), Y)), G.smul3(G.gget(r, 3), G.emb2(tl)))
    Dr = G.add3(G.smul3(1 << (60 * k + 4), G.mulx1(G.add3(G.mulx2(Sr, zr), G.smul3(-1, G.mulx2(Si, zi))), qn)),
                G.smul3(-DS, Cpoly(re, G.K0r(re, im))))
    Di = G.add3(G.smul3(1 << (60 * k + 4), G.mulx1(G.add3(G.mulx2(Sr, zi), G.mulx2(Si, zr)), qn)),
                G.smul3(-DS, Cpoly(im, G.K0i(re, im))))
    RQ = G.addL([1 << 180], G.smulL(-1, G.convL([c1, h1], G.convL(qn, qn))))
    if mm:
        E = 1 << (60 * (k + 2))
        RZ1 = G.addL(G.addL(G.convL(zr, tl), G.smulL(-E, zi)), G.smulL(-(1 << 60), tl))
        RZ2 = G.addL(G.addL(G.smulL(E, zr), G.convL(zi, tl)), [(1 << 60) * E])
        eZ = 60 + 60 * (k + 2)
    else:
        RZ1, RZ2, eZ = G.addL(zr, [-(1 << 60)]), zi, 60
    Rs = G.addL(G.smulL(1 << 120, G.powL([c0, h0], 3)), G.smulL(-(1 << 180), G.convL(ps, ps)))
    Rr = G.addL([1 << 240], G.smulL(-1, G.convL(pr, G.addL([1 << 180], G.smulL(-1, G.powL([c0, h0], 3))))))
    grd = dict(sh=shok, h0=h0 > 0, h1=h1 > 0, h2=h2 > 0, c1=h1 < c1, om=(c0 + h0) ** 3 < (1 << 180),
               sg=G.lbL(ps) > 0, q=G.lbL(qn) >= 0, Qh=(1 << 180) <= Qh * Qh * (c1 - h1))
    sg = Fr(G.lbL(ps), 1 << 60)
    om = Fr((1 << 180) - (c0 + h0) ** 3, 1 << 180)
    rho = Fr(G.gget(re, 11), 1 << 64)
    if not (sg > 0 and om > 0 and shok):
        return False, dict(grd=grd, tot=None, rho=rho)
    LD = Fr(G.l13(Dr) + G.l13(Di), (1 << N) * DS)
    FH = Fr(G.l13(Sr) + G.l13(Si), (1 << 60) * DS)
    dQ = Fr(G.l1L(RQ), 1 << 180)
    Qhq = Fr(Qh, 1 << 60)
    dZ = Fr(G.l1L(RZ1) + G.l1L(RZ2), 1 << eZ)
    dS = Fr(G.l1L(Rs), 1 << 300)
    dR = Fr(G.l1L(Rr), 1 << 240)
    m2h = Fr(c1 + h1, 1 << 60)
    W1 = Fr(abs(G.gget(re, 1)) + abs(G.gget(im, 1)), 1 << 64)
    W2 = Fr(abs(G.gget(re, 2)) + abs(G.gget(im, 2)), 1 << 64)
    rU = Fr(rad0, 1 << 60)
    tot = LD + (FH * Qhq * (dZ + (1 + dZ) * dQ) + W1 * (dS / sg) + W2 * (2 * m2h) * (dR / om)) + rU * Qhq
    return all(grd.values()) and tot <= rho, dict(grd=grd, tot=tot, rho=rho)


# ------------------------------------------------------------------ misses (mirror of NOW1.missB)
def miss_ok(cell, k, code, c, h):
    cr0, cr1, cr2, hr0, hr1, hr2 = cell
    c0, c1, c2 = c
    h0, h1, h2 = h
    if code == 0:
        return 0 < cr0 - hr0 and (c0 + h0) ** 3 * 2 ** 128 < (cr0 - hr0) ** 2 * 2 ** 180
    if code == 1:
        return 0 <= c0 - h0 and (cr0 + hr0) ** 2 * 2 ** 180 < (c0 - h0) ** 3 * 2 ** 128
    if code == 2:
        return (0 <= c1 + h1 and (c0 + h0) ** 3 < 2 ** 180 and
                2 * (c1 + h1) * 2 ** 184 < (2 ** 64 + (cr1 - hr1)) * (2 ** 180 - (c0 + h0) ** 3))
    if code == 3:
        return (0 <= c1 - h1 and 0 <= c0 - h0 and (c0 + h0) ** 3 < 2 ** 180 and
                (2 ** 64 + (cr1 + hr1)) * (2 ** 180 - (c0 - h0) ** 3) < 2 * (c1 - h1) * 2 ** 184)
    if code == 4:
        return 0 <= c2 - h2 and (c2 + h2) ** (k + 2) * 2 ** 64 < (cr2 - hr2) * 2 ** (60 * (k + 2))
    if code == 5:
        return 0 <= c2 - h2 and (cr2 + hr2) * 2 ** (60 * (k + 2)) < (c2 - h2) ** (k + 2) * 2 ** 64
    return False


def img_ranges(c, h, k):
    two = float(1 << 60)
    tl, th = max((c[0] - h[0]) / two, 0.0), (c[0] + h[0]) / two
    ml, mh = (c[1] - h[1]) / two, (c[1] + h[1]) / two
    pl, ph = max((c[2] - h[2]) / two, 0.0), (c[2] + h[2]) / two
    return [(tl ** 1.5, th ** 1.5), (2 * ml / (1 - tl ** 3) - 1, 2 * mh / (1 - th ** 3) - 1), (pl ** (k + 2), ph ** (k + 2))]


def split_order(c, h, k, reg):
    """v2: coordinates by EXCESS of the image range over the cell, in cell widths (largest first); s -> tau (0), h -> m2 (1),
    T -> t (2). (v1 ranked by range / overlap, which kept halving m2 while the tau overhang stayed: NPK.MM.000015 K29 fails.)"""
    rg = img_ranges(c, h, k)
    sc = []
    for i in range(3):
        lo, hi = rg[i]
        a, b = float(reg[i][0]), float(reg[i][1])
        ov = max(min(hi, b) - max(lo, a), 0.0)
        sc.append((((hi - lo) - ov) / max(b - a, 1e-300), i))
    return [i for _, i in sorted(sc, reverse=True)]


def build_orig(ctx, c, h, depth, maxd, stats):
    for code in range(6):
        if miss_ok(ctx['cell'], ctx['k'], code, c, h):
            stats['miss'] += 1
            return ('miss', code)
    qn, zr, zi, ps, pr = G.approximants(c, h, ctx['k'], ctx['mm'])
    A = (qn, zr, zi, ps, pr, G.qh_of(c[1], h[1]))
    ok, info = check_sub(ctx['rc'], ctx['rh'], c, h, ctx['Sr'], ctx['Si'], ctx['rad0'], ctx['re'], ctx['im'], A, ctx['k'], ctx['mm'])
    if ok:
        stats['leaf'] += 1
        stats['worst'] = max(stats['worst'], float(info['tot'] / info['rho']))
        return ('leaf', A)
    if depth >= maxd:
        stats['fail'] += 1
        return None
    for i in split_order(c, h, ctx['k'], ctx['reg']):
        if h[i] % 2:
            continue
        m = h[i] // 2
        cl, cr_ = list(c), list(c)
        cl[i] -= m
        cr_[i] += m
        hh = list(h)
        hh[i] = m
        L = build_orig(ctx, cl, hh, depth + 1, maxd, stats)
        if L is None:
            return None
        R = build_orig(ctx, cr_, hh, depth + 1, maxd, stats)
        if R is None:
            return None
        return ('s%d' % i, L, R)
    stats['fail'] += 1
    return None


# ---- greedy split axis (the axis whose worst child ratio tot/rho is smallest); falls back to the original order.
# Only the choice of tree changes; every node is still checked by the same mirrors here and by NOW1.chkC in Lean.
def node_ev(ctx, c, h):
    for code in range(6):
        if miss_ok(ctx['cell'], ctx['k'], code, c, h):
            return 0.0, ('miss', code)
    qn, zr, zi, ps, pr = G.approximants(c, h, ctx['k'], ctx['mm'])
    A = (qn, zr, zi, ps, pr, G.qh_of(c[1], h[1]))
    ok, info = check_sub(ctx['rc'], ctx['rh'], c, h, ctx['Sr'], ctx['Si'], ctx['rad0'], ctx['re'], ctx['im'], A, ctx['k'], ctx['mm'])
    r = float(info['tot'] / info['rho'])
    if ok:
        return 0.0, ('leaf', A, r)
    return (r if r > 1e-6 else 1e9), None


def build_greedy(ctx, c, h, depth, maxd, stats, pre=None):
    q, t = pre if pre is not None else node_ev(ctx, c, h)
    if t is not None:
        if t[0] == 'miss':
            stats['miss'] += 1
            return t
        stats['leaf'] += 1
        stats['worst'] = max(stats['worst'], t[2])
        return ('leaf', t[1])
    if depth >= maxd:
        stats['fail'] += 1
        return None
    best = None
    for i in range(3):
        if h[i] % 2:
            continue
        m = h[i] // 2
        cl, cr_, hh = list(c), list(c), list(h)
        cl[i] -= m
        cr_[i] += m
        hh[i] = m
        x, y = node_ev(ctx, cl, hh), node_ev(ctx, cr_, hh)
        key = (max(x[0], y[0]), x[0] + y[0])
        if best is None or key < best[0]:
            best = (key, i, cl, cr_, hh, x, y)
    if best is None:
        stats['fail'] += 1
        return None
    _, i, cl, cr_, hh, x, y = best
    L = build_greedy(ctx, cl, hh, depth + 1, maxd, stats, x)
    if L is None:
        return None
    R = build_greedy(ctx, cr_, hh, depth + 1, maxd, stats, y)
    if R is None:
        return None
    return ('s%d' % i, L, R)


# ---- (greedy3): the greedy rule looks one split ahead and can starve an axis whose single split shows no gain (tau in the neck
# pairs). Try several rules under a node budget and keep the smallest tree: 'pre j' = split tau j times first, 'bal L' = an axis may be at most L splits
# ahead of the least split one. Only the choice of tree changes; every node is still checked by the same mirrors here and by NOW1.chkC in Lean.
import os
NODE_BUDGET = int(os.environ.get('NODE_BUDGET', '1500'))


class Over(Exception):
    pass


def build_rule(ctx, c, h, spl, maxd, stats, pre, bal, lim, evd=None):
    q, t = evd if evd is not None else node_ev(ctx, c, h)
    stats['n'] += 1
    if stats['n'] > lim or sum(spl) > maxd:
        raise Over()
    if t is not None:
        if t[0] == 'miss':
            stats['miss'] += 1
            return t
        stats['leaf'] += 1
        stats['worst'] = max(stats['worst'], t[2])
        return ('leaf', t[1])
    ax = [i for i in range(3) if h[i] % 2 == 0]
    if not ax:
        raise Over()
    if 0 in ax and spl[0] < pre:
        ax = [0]
    elif bal is not None:
        lo = min(spl[i] for i in ax)
        ax = [i for i in ax if spl[i] - lo < bal]
    best = None
    for i in ax:
        m = h[i] // 2
        cl, cr_, hh = list(c), list(c), list(h)
        cl[i] -= m
        cr_[i] += m
        hh[i] = m
        x, y = node_ev(ctx, cl, hh), node_ev(ctx, cr_, hh)
        key = (max(x[0], y[0]), x[0] + y[0])
        if best is None or key < best[0]:
            best = (key, i, cl, cr_, hh, x, y)
    _, i, cl, cr_, hh, x, y = best
    sp = list(spl)
    sp[i] += 1
    return ('s%d' % i, build_rule(ctx, cl, hh, sp, maxd, stats, pre, bal, lim, x), build_rule(ctx, cr_, hh, sp, maxd, stats, pre, bal, lim, y))


def build(ctx, c, h, depth, maxd, stats):
    top = node_ev(ctx, c, h)
    best, rule = None, '-'
    # greedy4: rising budgets, so a starved rule costs little; the first budget at which some rule succeeds decides (smallest tree among all rules)
    for lim0 in (60, 400, NODE_BUDGET):
        lim = lim0
        for pre, bal in ((1, None), (2, None), (3, None), (4, None), (0, 1), (0, 2), (0, 3), (0, 5), (5, None), (0, None)):
            st = dict(miss=0, leaf=0, fail=0, worst=0.0, n=0)
            try:
                t = build_rule(ctx, c, h, [0, 0, 0], maxd, st, pre, bal, lim, top)
            except Over:
                continue
            n = tree_size(t)
            if best is None or n < tree_size(best[0]):
                best, lim, rule = (t, st), n, 'pre%d/bal%s' % (pre, bal)
            if n <= 3:
                break
        if best is not None:
            break
    if best is None:
        stats['fail'] += 1
        return None
    st = best[1]
    stats.update({k: st[k] for k in ('miss', 'leaf', 'fail', 'worst')})
    print('RULE %s nodes %d' % (rule, tree_size(best[0])))
    return best[0]


# ---- the affine fit over the whole leaf box and its comparison with a record's disc
def _pval(S, b):
    s = 0.0
    p0 = 1.0
    for P in S:
        p1 = p0
        for L in P:
            p2 = p1
            for c in L:
                if c:
                    s += float(c) * p2
                p2 *= b[2]
            p1 *= b[1]
        p0 *= b[0]
    return s / float(1 << 60)


def _solve4(M):
    n = 4
    for i in range(n):
        p = max(range(i, n), key=lambda r: abs(M[r][i]))
        M[i], M[p] = M[p], M[i]
        for r in range(n):
            if r != i and M[r][i]:
                f = M[r][i] / M[i][i]
                M[r] = [a - f * b for a, b in zip(M[r], M[i])]
    return [M[i][n] / M[i][i] for i in range(n)]


def sum_real(v):
    """the sum of real numbers with one running correction, as sum() has done it since Python 3.12; written out so that every version gives these digits"""
    s = e = 0.0
    for x in v:
        t = s + x
        e += (s - t) + x if abs(s) >= abs(x) else (x - t) + s
        s = t
    return s + e


def sum_complex(v):
    """the sum of complex numbers one after the other, as sum() did it up to Python 3.13"""
    s = 0
    for x in v:
        s = s + x
    return s


def fit_leaf(rc, rh, Sr, Si, rad0, k, mm):
    """(re, im, A, radius) of the affine fit on the whole box, or None; the radius entry comes from the exact mirror check_sub"""
    c, h = [v / float(1 << 60) for v in rc], [v / float(1 << 60) for v in rh]
    x = lambda P: (max(P[0], 0.0) ** 1.5, 2 * P[1] / (1 - P[0] ** 3) - 1, P[2] ** (k + 2))
    pts, val = [], []
    nd = (-0.9, -0.45, 0.0, 0.45, 0.9)
    for a in nd:
        for b in nd:
            for d in nd:
                P = (c[0] + h[0] * a, c[1] + h[1] * b, c[2] + h[2] * d)
                u = complex(_pval(Sr, (a, b, d)), _pval(Si, (a, b, d)))
                if mm:
                    T = P[2] ** (k + 2)
                    u *= (T - 1j) / (T + 1j)
                pts.append(x(P))
                val.append(u / math.sqrt(P[1]))
    x0 = x(c)
    sc = [max(max(abs(p[i] - x0[i]) for p in pts), 1e-12) for i in range(3)]
    rows = [[1.0] + [(p[i] - x0[i]) / sc[i] for i in range(3)] for p in pts]
    M = [[complex(sum_real(r[i] * r[j] for r in rows)) for j in range(4)] + [sum_complex(r[i] * v for r, v in zip(rows, val))] for i in range(4)]
    w = _solve4(M)
    w = [w[0]] + [w[i + 1] / sc[i] for i in range(3)]
    I = lambda v: int(round(v * float(1 << 64)))
    re = [I(w[j].real) for j in range(4)] + [I(v) for v in x0] + [0, 0, 0, 0, 1 << 80]
    im = [I(w[j].imag) for j in range(4)] + [0] * 8
    A = tuple(G.approximants(rc, rh, k, mm)) + (G.qh_of(rc[1], rh[1]),)
    ok, info = check_sub(rc, rh, rc, rh, Sr, Si, rad0, re, im, A, k, mm)
    if not all(info['grd'].values()) or info['tot'] is None:
        return None
    re[11] = int(math.ceil(info['tot'] * (1 << 64)))
    ok, info = check_sub(rc, rh, rc, rh, Sr, Si, rad0, re, im, A, k, mm)
    return (re, im, A, float(info['tot'])) if ok else None


def aff_cmp(vr, vi, re, im, cell):
    """exact mirror of HSAFF.affB: (left side, right side) at 2^-128"""
    def comp(K, v, c):
        d = [G.gget(v, j) - G.gget(c, j) for j in (1, 2, 3)]
        return abs(K + sum(a * b for a, b in zip(d, cell[:3]))) + sum(abs(a) * b for a, b in zip(d, cell[3:]))
    return (comp(G.K0r(vr, vi) - G.K0r(re, im), vr, re) + comp(G.K0i(vr, vi) - G.K0i(re, im), vi, im),
            (G.gget(re, 11) - G.gget(vr, 11)) << 64)


def tree_lean(t, ind=''):
    if t[0] == 'miss':
        return '(.miss %d)' % t[1]
    if t[0] == 'leaf':
        qn, zr, zi, ps, pr, Qh = t[1]
        return '(.leaf ⟨%s, %s, %s, %s, %s, %d⟩)' % (G.lean_ints(qn), G.lean_ints(zr), G.lean_ints(zi), G.lean_ints(ps),
                                                    G.lean_ints(pr), Qh)
    return '(.%s\n%s  %s\n%s  %s)' % (t[0], ind, tree_lean(t[1], ind + '  '), ind, tree_lean(t[2], ind + '  '))


def tree_size(t):
    if t[0] in ('miss', 'leaf'):
        return 1
    return 1 + tree_size(t[1]) + tree_size(t[2])


def cell_regx(reg):
    c = [(a + b) / 2 * 2 ** 64 for a, b in reg]
    h = [(b - a) / 2 * 2 ** 64 for a, b in reg]
    assert all(v.denominator == 1 for v in c + h)
    return [int(v) for v in c] + [int(v) for v in h]


def main():
    mode = sys.argv[1]
    recp, leafdir, cellp, pairs = sys.argv[2:6]
    rest = sys.argv[6:]
    if mode == 'emit':
        outdir, modname = rest[:2]
        rest = rest[2:]
    k = int(rest[0]) if len(rest) > 0 else 1
    mm = int(rest[1]) if len(rest) > 1 else 1
    gswap = (mm == 2)
    if gswap:
        mm = 1
    maxd = int(rest[2]) if len(rest) > 2 else 6
    R = json.load(open(recp))
    G.restart_with_degree(R)
    rc = [int(v) for v in R['box']['cs']]
    rh = [int(v) for v in R['box']['hs']]
    lits = G.load_leaf_lits(leafdir)
    cells = {}
    cids = {}
    for line in open(cellp):
        r = json.loads(line)
        if r.get('kind') == 'S4':
            a_, b_, n_ = r['id'].split('.')
            u_ = r.get('uid') or '%s_%s_%s_%s_%s' % (a_, b_, a_, b_, n_)
            cells[u_] = [(Fr(a), Fr(b)) for a, b in r['reg']]
            cids[u_] = r['id']
    print('BOX cs %s hs %s' % (rc, rh))
    res = []
    fits = {}
    for pr_ in pairs.split(','):
        rk, uid = pr_.split(':')
        cid = cids[uid]
        ut = R['roots'][rk]['utube']
        cen = [(int(a, 16), int(b, 16)) for a, b in ut['cen']]
        rad = [int(v) for v in ut['rad']]
        g = (2 - int(rk)) if gswap else (int(rk) - 1)
        key = (uid, g)
        L = lits[key]
        ctx = dict(rc=rc, rh=rh, Sr=G.slices3(G.dec_comp(cen[0][0])), Si=G.slices3(G.dec_comp(cen[0][1])), rad0=rad[0],
                   re=L['c0re'], im=L['c0im'], k=k, mm=mm, cell=cell_regx(cells[uid]), reg=cells[uid])
        stats = dict(miss=0, leaf=0, fail=0, worst=0.0)
        if rk not in fits:
            fits[rk] = fit_leaf(rc, rh, ctx['Sr'], ctx['Si'], rad[0], k, mm)
            print('FIT root %s %s' % (rk, 'radius %.4e' % fits[rk][3] if fits[rk] else 'none'))
        if fits[rk]:
            le, ri = aff_cmp(fits[rk][0], fits[rk][1], L['c0re'], L['c0im'], ctx['cell'])
            if le <= ri:
                stats['worst'] = float(Fr(le + (G.gget(fits[rk][0], 11) << 64), G.gget(L['c0re'], 11) << 64))
                print('TREE root %s %s %s OK leaves 0 misses 0 fails 0 worst %.4f size aff' % (rk, cid, uid, stats['worst']))
                res.append(dict(root=rk, cid=cid, uid=uid, sh=G.ushort(uid), g=g, lit=L, cen=cen, rad=rad, tree=('aff',), cell=ctx['cell'], stats=stats))
                continue
        t = build(ctx, list(rc), list(rh), 0, maxd, stats)
        print('TREE root %s %s %s %s leaves %d misses %d fails %d worst %.4f size %s' % (
            rk, cid, uid, 'OK' if t else 'FAIL', stats['leaf'], stats['miss'], stats['fail'], stats['worst'], tree_size(t) if t else '-'))
        res.append(dict(root=rk, cid=cid, uid=uid, sh=G.ushort(uid), g=g, lit=L, cen=cen, rad=rad, tree=t, cell=ctx['cell'], stats=stats))
    if mode == 'emit':
        emit(outdir, modname, recp, rc, rh, res, k, mm, fits)


def emit(outdir, modname, recp, rc, rh, res, k, mm, fits={}):
    path = os.path.join(outdir, modname.split('.')[-1] + '.lean')
    if os.path.exists(path):
        sys.exit('refusing to overwrite ' + path)
    good = [c for c in res if c['tree']]
    LAY = 'PTMCore1.LAY_n3d%ds184' % DEG
    mmL = 'true' if mm else 'false'
    affr = sorted(set(c['root'] for c in good if c['tree'][0] == 'aff'))
    s = 'import NOW1.HsubSubV1\nimport PTMCore1.LayV1\n%simport NPGOWNH5.FastChkV1\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\n' % ('import HSAFF.AffV1\n' if affr else '')
    s += 'set_option maxHeartbeats 0\n\n'
    s += ('/-! # %s (nearOwn1 gen/hsubc_gen_v1.py): CELL-RESTRICTED hsub checks of the near record %s (box cs %s hs %s) against\n'
          'the NP-G router leaves %s (pmReplay2 S4Leaves literals), label %s, t-power %d. Per pair one split tree `T_R<r>_<cell>`,\n'
          'one `chkC` (decide +kernel) and one `hsubC` (NOW1.hsubC_sound; extra hypothesis: the tail point in the cell, `RegXL` =\n'
          'body of PMR2.S4R.RegX). -/\n\n') % (modname, os.path.basename(recp), rc, rh, ' '.join(sorted(set(c['uid'] for c in good))),
                                              'MM/MP' if mm else 'PM', k + 2)
    s += 'namespace %s\n\nopen NOW1\n\n' % modname
    s += 'theorem lay_ok : PTMCore1.LayOK %s := ⟨%s_ok, by decide, by decide⟩\n\n' % (LAY, LAY)
    s += 'noncomputable def BCS : List ℤ := %s\n\nnoncomputable def BHS : List ℕ := %s\n\n' % (G.lean_ints(rc), G.lean_ints(rh))
    done_roots = set()
    done_lits = set()
    for c in good:
        r = c['root']
        if r not in done_roots:
            done_roots.add(r)
            s += '/-- root %s u-tube centre streams / radius -/\nnoncomputable def cenR%s : List (ℕ × ℕ) := [%s]\n\nnoncomputable def radR%s : List ℕ := %s\n\n' % (
                r, r, ', '.join('(%d, %d)' % p for p in c['cen']), r, G.lean_ints(c['rad']))
            if r in affr:
                vr, vi, A, rv = fits[r]
                s += ('/-- affine fit of u / lam over the whole leaf box, radius %.3e (npgNearPM1 hsubc_gen_v5A) -/\nnoncomputable def reV%s : List ℤ := %s\n\n'
                      'noncomputable def imV%s : List ℤ := %s\n\nnoncomputable def AV%s : ApxD := ⟨%s, %s, %s, %s, %s, %d⟩\n\n') % (
                    rv, r, G.lean_ints(vr), r, G.lean_ints(vi), r, G.lean_ints(A[0]), G.lean_ints(A[1]), G.lean_ints(A[2]), G.lean_ints(A[3]),
                    G.lean_ints(A[4]), A[5])
                s += 'theorem chkW%s : hsubSB %s BCS BHS cenR%s radR%s BCS BHS reV%s imV%s AV%s %d %s = true := NPGOWNH5.FastSB.ok (by decide +kernel)\n\n' % (
                    r, LAY, r, r, r, r, r, k, mmL)
        L = c['lit']
        tag = '%s_g%d' % (c['sh'], c['g'])
        if tag not in done_lits:
            done_lits.add(tag)
            s += '/-- %s group %d = `%s.%s` (c0re / c0im) -/\nnoncomputable def re_%s : List ℤ := %s\n\nnoncomputable def im_%s : List ℤ := %s\n\n' % (
                c['uid'], c['g'], L['ns'], L['name'], tag, G.lean_ints(L['c0re']), tag, G.lean_ints(L['c0im']))
        nm = 'R%s_%s' % (r, c['sh'])
        c0, c1, c2, h0, h1, h2 = c['cell']
        cl = '%d (%d) %d %d %d %d' % (c0, c1, c2, h0, h1, h2) if c1 < 0 else '%d %d %d %d %d %d' % (c0, c1, c2, h0, h1, h2)
        cl = ' '.join(('(%d)' % v) if v < 0 else str(v) for v in (c0, c1, c2)) + ' %d %d %d' % (h0, h1, h2)
        aff = c['tree'][0] == 'aff'
        if aff:
            s += '/-- %s root %s: comparison with the affine fit, ratio %.4f -/\ntheorem chkA_%s : HSAFF.affB reV%s imV%s re_%s im_%s %s = true := NPGOWNH5.FastAff.ok (by decide +kernel)\n\n' % (
                c['uid'], r, c['stats']['worst'], nm, r, r, tag, tag, cl)
        else:
            s += '/-- split tree of %s root %s: %d sub-box checks, %d misses -/\nnoncomputable def T_%s : STree :=\n  %s\n\n' % (
                c['uid'], r, c['stats']['leaf'], c['stats']['miss'], nm, tree_lean(c['tree'], '  '))
            s += 'theorem chkC_%s : chkC %s BCS BHS cenR%s radR%s re_%s im_%s %d %s %s T_%s = true := NPGOWNH5.FastC.ok (by decide +kernel)\n\n' % (
                nm, LAY, r, r, tag, tag, k, mmL, cl, nm)
        s += ('theorem hsubC_%s (RU : PTMCore1.TubeC) (hcen : RU.cen = cenR%s) (hrad : RU.rad = radR%s) (P : ℕ → ℝ) (q : ℂ × ℂ)\n'
              '    (hP : SPSP1.D3PTM.InBoxN BCS BHS P) (hR : RegXL %s (xN0 P) (xN1 P) (xN2 %d P))\n'
              '    (hq : SPSP1.D3PTM.memUDN (fun P => SPSP1.D3PTM.cenAt BCS BHS (PTMCore1.cenOf %s (PTMCore1.decTube %s RU).cen) P 0)\n'
              '      (fun _ => SPSP1.D3PTM.radAt (PTMCore1.decTube %s RU).rad 0) P q) :\n'
              '    GSL re_%s im_%s (lamB %s (xN0 P) (xN1 P) (xN2 %d P)) (xN0 P) (xN1 P) (xN2 %d P) q :=\n'
              '  %s RU hcen hrad P q hP hR hq\n\n') % (
            nm, r, r, cl, k, LAY, LAY, LAY, tag, tag, mmL, k, k,
            'HSAFF.hsubA_sound lay_ok rfl rfl chkW%s chkA_%s' % (r, nm) if aff else 'hsubC_sound lay_ok rfl rfl chkC_%s' % nm)
    s += 'end %s\n\n' % modname
    for c in good:
        s += '#print axioms %s.hsubC_R%s_%s\n' % (modname, c['root'], c['sh'])
    with open(path, 'x') as f:
        f.write(s)
    for c in res:
        print('EMIT\t%s\t%s\t%s\t%s\t%s\t%s' % (modname, c['root'], c['cid'], c['uid'], 'OK' if c['tree'] else 'FAIL_NOT_EMITTED', path))


if __name__ == '__main__':
    main()
