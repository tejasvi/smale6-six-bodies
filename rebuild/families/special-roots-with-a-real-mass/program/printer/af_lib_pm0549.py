#!/usr/bin/env python3
"""af_lib.py (2026-12-24): reader of the certificates of the tilted search (hdn/eng, aff=3) -> Lean text of Q2AF.AT (module Q2AF.AffV1 / HeavyPV1 / RootAV1); all box inclusions exact, as Q2AF.incB.
tokens: <sw> NODE;  NODE = [ cs al be cd ga de ep lo0 hi0  then  F <part> <leaf> | K <part> <flags> n kap g g0 g1 w NODE | A NODE | C axis NODE NODE | O
<part> = P 72 x Y, 244 x cubics, |, 36 x M, t, 6 x radius;  <leaf> = p .. | m .. (as ruls_z) | d <flags> n ur ui | h n lo hi p ..
Needs ruls_z.py (hD/gen) on the path."""
import sys
import ruls_kt as RU
SC = 1 << 80
H = SC >> 1


class Bad(Exception):
    pass


def mn(k, l, h): return k * l if k >= 0 else k * h
def mx(k, l, h): return k * h if k >= 0 else k * l
def fdiv(a, b): return a // b
def cdiv(a, b): return -((-a) // b)


def inc(p, a, b, box, g=0, g0=0, g1=0, dl=None, dh=None):
    """least box of the coordinates b = a' that holds the box of the coordinates a (cut by the inequality); integers"""
    cs, al, be, cd, ga, de, ep = a
    cs_, al_, be_, cd_, ga_, de_, ep_ = b
    l0, h0, l1, h1, l2, h2 = box
    if dl is None: dl, dh = l2, h2
    if be_ < 1 or ep_ < 1: raise Bad('thin %d %d' % (be_, ep_))
    c, k0, k1 = SC * (cs - cs_), al - al_, be
    lo1 = fdiv(c + mn(k0, l0 - p, h0 - p) + mn(k1, l1, h1), be_)
    hi1 = cdiv(c + mx(k0, l0 - p, h0 - p) + mx(k1, l1, h1), be_)
    K = be_ * (SC * SC * (cd - cd_) + ep * SC * g) - de_ * (SC * SC * (cs - cs_))
    K0 = be_ * (SC * (ga - ga_) + ep * g0) - de_ * (SC * (al - al_))
    K1 = be_ * (SC * de + ep * g1) - de_ * (SC * be)
    K2 = be_ * ep * SC
    N = SC * be_ * ep_
    lo2 = fdiv(K + mn(K0, l0 - p, h0 - p) + mn(K1, l1, h1) + mn(K2, dl, dh), N)
    hi2 = cdiv(K + mx(K0, l0 - p, h0 - p) + mx(K1, l1, h1) + mx(K2, dl, dh), N)
    return (l0, h0, lo1, hi1, lo2, hi2)


def out_mult(p, a, box, Lo, Hi, sw):
    """multipliers ms, md of Q2AF.ouB"""
    cs, al, be, cd, ga, de, ep = a
    l0, h0, l1, h1, l2, h2 = box
    s, d = (2, 1) if sw else (1, 2)
    T = 1 << 24
    r = round(T * de / be) if abs(de) < (abs(be) << 30) else 0
    r2 = round(T * ga / al) if al and abs(ga) < (abs(al) << 30) else 0
    c = [(1, 0), (-1, 0), (0, 1), (0, -1), (-r, T), (r, -T), (-r2, T), (r2, -T)]
    for n in range(1, 64): c += [(-r * n // 64, T), (r * n // 64, -T), (-r2 * n // 64, T), (r2 * n // 64, -T)]
    for ms, md in c:
        if SC * (mx(ms, Lo[s], Hi[s]) + mx(md, Lo[d], Hi[d])) + 1 <= SC * (ms * cs + md * cd) + mn(ms * al + md * ga, l0 - p, h0 - p) + mn(ms * be + md * de, l1, h1) + mn(md * ep, l2, h2): return ms, md
    raise Bad('out')


def i_(x): return '(%d)' % x if x < 0 else '%d' % x
def af(sw, a): return '⟨%s, %s⟩' % ('true' if sw else 'false', ', '.join(i_(x) for x in a))


def ytxt(n):
    P = 0
    for i, x in enumerate(n):
        f = x * 65536 + (1 << 79)
        if not 0 <= f < 1 << 80: raise Bad('Y')
        P |= f << (80 * i)
    return '0x%x' % P


def part(z, i):
    """-> (Lean text of Y, of the tube data, of the radii), next"""
    if z[i] == 'W': return None, i + 1                                                # the leaf's own tube, no certificate
    if z[i] != 'P': raise Bad('part %s' % z[i])
    Y = [int(x) for x in z[i + 1:i + 73]]; i += 73
    a = [int(x) for x in z[i:i + 244]]; i += 244
    if z[i] != '|': raise Bad('part |')
    b = [int(x) for x in z[i + 1:i + 37]]; i += 37
    if z[i] != 't': raise Bad('part t')
    X = [int(x) for x in z[i + 1:i + 7]]; i += 7
    if max(b) >= 2 ** 44 or min(b) < 0 or max(abs(x) for x in a[4:]) >= 2 ** 47 or not all(0 <= x < 2 ** 48 for x in X): raise Bad('tube data')
    P = sum((n + 2 ** 47) << (48 * k) for k, n in enumerate(a[4:]))
    return (ytxt(Y), '⟨0x%x, %d, %d, %d, %d, 0x%x⟩' % (P, *a[:4], sum(n << (44 * k) for k, n in enumerate(b))), '0x%x' % sum(n << (48 * k) for k, n in enumerate(X))), i


def fl(tok):
    return RU.fl(tok + '.000')


def leaf(z, i, box, eU, cnt):
    """end test of a box -> Lean text of Q2AF.RA, next"""
    l0, h0 = box[0], box[1]
    if z[i] == 'd':
        cnt['d'] += 1
        return '(.inr (.inl ((%s, %d), (%s, %s))))' % (fl(z[i + 1]), int(z[i + 2]), i_(int(z[i + 3])), i_(int(z[i + 4]))), i + 5
    if z[i] == 'h':
        cnt['h'] += 1
        k, lo, hi = int(z[i + 1]), int(z[i + 2]), int(z[i + 3])
        if z[i + 4] != 'p': raise Bad('h %s' % z[i + 4])
        n, R, j = RU.run(z, i + 5, RU.rng([l0, lo, 0], [h0, hi, 0], eU))
        return '(.inr (.inr ⟨%s, %d, .n, %s, %s⟩))' % (fl(z[i + 5].split('.')[0]), k, n, R), j
    sv = RU.rng
    RU.rng = lambda lo, hi, e: sv([lo[0], SC, lo[2]], [hi[0], SC, hi[2]], e)
    e = i
    while e < len(z) and z[e] != '[': e += 1                                         # the tokens of this box only
    try: k, t, j = RU.leaf(z[i:e], 0, [l0, SC, 0], [h0, SC, 0], eU, cnt)
    finally: RU.rng = sv
    j += i
    if k != 'S': raise Bad('kind %s' % k)
    for q in ('pair', 'face', 'cross', 'crossF'): t = t.replace('(.%s .p ' % q, '(.%s .n ' % q)
    return '(.inl %s)' % t, j


PRC = {'F': .4 + .23 + .8, 'd': .4 + .23 + .08, 'K': .4 + .23 + .08}


def tree(z, rec, eU, cnt):
    """tokens -> nested tuples: ('fin', part, leaf) | ('cut', ax, c, L, R) | ('re', a, box, S) | ('con', part, leaf, g, g0, g1, w, a, box, S) | ('out', ms, md); the last entry of each is its price (units K);
    rec = record numbers (pc, h, ..) of the leaf"""
    pc, h = rec[0:3], rec[3:6]
    p = pc[0]
    sw = z[0] == '1'
    Lo, Hi = [pc[t] - h[t] for t in range(3)], [pc[t] + h[t] for t in range(3)]
    s, d = (2, 1) if sw else (1, 2)
    a0 = (0, 0, SC, 0, 0, 0, SC)
    b0 = (Lo[0], Hi[0], Lo[s], Hi[s], Lo[d], Hi[d])

    def reg(i):
        if z[i] != '[': raise Bad('region %s' % z[i])
        v = [int(x) for x in z[i + 1:i + 10]]
        return tuple(v[:7]), (v[7], v[8]), i + 10

    def ok(b):
        if max(abs(b[2]), abs(b[3]), abs(b[4]), abs(b[5])) > H + (H >> 18): raise Bad('box %s' % (max(abs(x) for x in b[2:]) / H))

    def go(i, a, box):
        b, x0, i = reg(i)
        if b != a:
            bx = inc(p, a, b, box); ok(bx)
            t, j = body(i, b, bx)
            return ('re', b, bx, t, t[-1]), j
        return body(i, a, box)

    def body(i, a, box):
        k = z[i]
        if k == 'O':
            cnt['out'] += 1
            return ('out',) + out_mult(p, a, box, Lo, Hi, sw) + (.01,), i + 1
        if k == 'A': return go(i + 1, a, box)
        if k == 'C':
            ax = int(z[i + 1])
            if ax == 0:
                x = reg(i + 2)[1]
                c = x[1]
                if not box[0] < c < box[1]: raise Bad('cut 0')
            else: c = 0
            q = list(box); q[2 * ax + 1] = c; q2 = list(box); q2[2 * ax] = c
            l, j = go(i + 2, a, tuple(q)); r, j = go(j, a, tuple(q2))
            return ('cut', ax, c, l, r, l[-1] + r[-1]), j
        if k == 'F':
            P, j = part(z, i + 1); n = z[j]; t, j = leaf(z, j, box, eU, cnt); cnt['F'] += 1
            return ('fin', P, t, PRC['d' if n in 'dm' else 'F'] - (.63 if P is None else 0)), j
        if k == 'K':
            P, j = part(z, i + 1); cnt['K'] += 1
            f, n = z[j], int(z[j + 1]); kap, g, g0, g1, w = [int(x) for x in z[j + 2:j + 7]]; j += 7
            b, x0, j2 = reg(j)
            bx = inc(p, a, b, box, g, g0, g1, -w, w); ok(bx)
            t, j = body(j2, b, bx)
            return ('con', P, '((%s, %d), %s)' % (fl(f), n, i_(kap)), g, g0, g1, w, b, bx, t, t[-1] + PRC['K']), j
        raise Bad('node %s' % k)
    t, j = go(1, a0, b0)
    if j != len(z): raise Bad('tokens left')
    return sw, t


def pt(P, leaf_): return '(.own (.fin %s))' % leaf_ if P is None else '(.prt %s %s (.tub %s (.fin %s)))' % (P[0], P[1], P[2], leaf_)


def text(sw, t):
    """Lean text of the whole tree"""
    k = t[0]
    if k == 'fin': return '(.fin %s)' % pt(t[1], t[2])
    if k == 'cut': return '(.cut %d %s %s %s)' % (t[1], i_(t[2]), text(sw, t[3]), text(sw, t[4]))
    if k == 're': return '(.re %s %s %s)' % (af(sw, t[1]), ' '.join(i_(x) for x in t[2]), text(sw, t[3]))
    if k == 'con': return '(.con %s %s %s %s %s %s %s %s)' % (pt(t[1], t[2]), i_(t[3]), i_(t[4]), i_(t[5]), i_(t[6]), af(sw, t[7]), ' '.join(i_(x) for x in t[8]), text(sw, t[9]))
    if k == 'out': return '(.out %s %s)' % (i_(t[1]), i_(t[2]))
    raise Bad(k)


# ---------- one side in several kernel checks (Q2AF.SplitAV1), in the style of gen_nz.split_side: definitions and theorems go to `out`
def split(sw, t, nm, D, ch, p, sg, out, cmax=12.0):
    """nm: prefix of the names (R0.D3), D: name of the record (constant), ch: text of the chart data (g4 .. / g6 ..), p: two | three, sg: true | false; returns (Lean text of the tree, proof of its Bool);
    use: ⟨k, .., sg, sw, TREE⟩ with  naT_of PROOF : naT arZ pt5 ptM ch .p ff ⟨..⟩ = true"""
    n = [0]
    RT = 'RA AZ PFl BRec3'
    hd = 'atB %s (%s).eU (raT arZ pt5 ptM %s %s (clsP .%s)) (zmV %s %s) zmK (rLo %s) (rHi %s)' % (D, ch, ch, sg, p, ch, sg, D, D)

    def new(x): n[0] += 1; return '%s.%s%d' % (nm, x, n[0])
    def bx(b): return '(i3 %s %s %s)' % tuple(i_(b[k]) for k in (0, 2, 4)), '(i3 %s %s %s)' % tuple(i_(b[k]) for k in (1, 3, 5))
    def six(b): return ' '.join(i_(x) for x in b)

    def go(t, a, L, H):
        k = t[0]
        if t[-1] <= cmax or k in ('fin', 'out'):
            u = new('u')
            out.append('noncomputable def %s : AT (%s) (Fl × Nat) := %s' % (u, RT, text(sw, t)))
            out.append('theorem %sb : %s %s %s %s %s = true := by decide +kernel' % (u, hd, u, a, L, H))
            return u, u + 'b'
        if k == 'cut':
            l, x = go(t[3], a, L, '(stI %s %d %s)' % (H, t[1], i_(t[2]))); r, y = go(t[4], a, '(stI %s %d %s)' % (L, t[1], i_(t[2])), H)
            return '(.cut %d %s %s %s)' % (t[1], i_(t[2]), l, r), '(atCut %s %s)' % (x, y)
        if k == 're':
            b, (l, h) = af(sw, t[1]), bx(t[2]); i = new('ix')
            out.append('theorem %s : incB (%s.pc 0) %s %s %s %s %s %s 0 0 0 (%s 2) (%s 2) = true := by decide +kernel' % (i, D, a, b, L, H, l, h, L, H))
            s, x = go(t[3], b, l, h)
            return '(.re %s %s %s)' % (b, six(t[2]), s), '(atRe %s %s)' % (i, x)
        if k == 'con':
            b, (l, h) = af(sw, t[7]), bx(t[8]); q, c = new('q'), new('c'); g = ' '.join(i_(x) for x in t[3:7])
            out.append('noncomputable def %s : PT ((Fl × Nat) × Int) := %s' % (q, pt(t[1], t[2])))
            out.append('theorem %s : cnB %s (%s).eU (zmV %s %s) zmK %s %s %s %s %s %s %s = true := by decide +kernel' % (c, D, ch, ch, sg, q, g, a, b, six(t[8]), L, H))
            s, x = go(t[9], b, l, h)
            return '(.con %s %s %s %s %s)' % (q, g, b, six(t[8]), s), '(atCon %s %s)' % (c, x)
        raise Bad(k)
    w = 'true' if sw else 'false'
    return go(t, '(idA %s)' % w, '(prL %s (rLo %s))' % (w, D), '(prL %s (rHi %s))' % (w, D))
