#!/usr/bin/env python3
"""kt_libG8.py = kt_libG7.py + the kinds cross and crossF on boxes with the factor r2 taken out (REL = 2: leaves E1L2KT.R0.RMZ of E1L2R0.H); kt_libG7.py = kt_libG5.py + boxes with r = r2 as exact weight, leaves E1L2KT.R0.RMY (E1L2R0.G) when a certificate has one (REL): "r <lo> <hi>" before p / y / h: the weight u in [lo, hi] at 2^-80 (lo = 0: the box holds r = 0); "R <lo> <hi> <mass 0 formula, 1 m1/m5, 2 m5/m1> <formula> <lo> <hi> p ..": the factor r2 taken out (E1L2R0.F); kt_libG5.py : leaves U0AK.G5.RM5 (U0AK.LgtV5): a plain box with a mirror run in a certificate with v = pc2 - h2 < 0 (tau may pass 1, K.V1BAD) becomes .inr <rule> = mirror run at 1 / tau; kt_libG3.py : kt_libG.py + boxes with the letter q: arithmetic .q of U0AK.SQ.arS in the place of .n of arZ (K.ARI); all four kinds (U0AK.LgtV4: leaves U0AK.G1.RM = RS | light | heavy; y / h <formula> <lo> <hi> p .. [M ..] [b | r ..]); kt_libL.py = the kt_lib.py for the end test U0AK.tstL (U0AK.LgtV2, leaves U0AK.RL AZ PFl BRec3 = E1L2KT.RS | light box): y <formula> <lo> <hi> p <flags> .. -> .inr <F, k, .n, .o PFl | .g <PFl, t, s>, R>. kt_lib.py : certificates of the tilted search on certificate charts (kt/eng, aff=3) -> Lean text of E1L2KT.KP (modules E1L2KT.TubP, CertP); after the af_lib.py , box inclusions exact as Q2AF.incB.
tokens: <sw> NODE; NODE = [ cs al be cd ga de ep lo0 hi0 then F <record> <part> <leaf> | K <record> <part> <flags> n kap g g0 g1 w NODE | A NODE | C axis NODE NODE | O
<record> = Q 66 numbers (centre 3, half width 3, 12 centres, 12 radii, 36 slopes; coordinates y); <part> = P 72 x Y, 244 x cubics, |, 36 x M, t, 6 x radius; <leaf> = p .. | m .. | d <flags> n ur ui | h n lo hi p .. ; the certificate's box is [-1, 1]^3, reference point 0"""
import os, sys, collections
os.environ.setdefault('NDIR', '384')
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ruls_kt as RU
import af_lib_pm0549 as AF
AF.RU = RU
Bad, i_, af, inc, out_mult, ytxt = AF.Bad, AF.i_, AF.af, AF.inc, AF.out_mult, AF.ytxt
SC = 1 << 80
H = SC >> 1
_rng0 = RU.rng
_R1 = _rng0([SC, SC, 0], [SC, SC, 0], 1)


def rec(z, i):
    if z[i] != 'Q': raise Bad('record %s' % z[i])
    Q = [int(x) for x in z[i + 1:i + 67]]
    W = max(abs(x).bit_length() for x in Q) + 2
    return '%d 0x%x' % (W, sum((x + (1 << (W - 1))) << (W * k) for k, x in enumerate(Q))), i + 67


def ytxt48(n):      # the fold_v8: the matrix of the tube in units 2^-48 (token V)
    P = 0
    for i, x in enumerate(n):
        f = x + (1 << 79)
        if not 0 <= f < 1 << 80: raise Bad('Y')
        P |= f << (80 * i)
    return '0x%x' % P


def part(z, i):
    """-> (Lean text of W P Y d, radii), next"""
    r, i = rec(z, i)
    if z[i] == 'W': return (r, None, None), i + 1
    if z[i] not in 'PV': raise Bad('part %s' % z[i])
    fine = z[i] == 'V'; Y = [int(x) for x in z[i + 1:i + 73]]; i += 73
    a = [int(x) for x in z[i:i + 244]]; i += 244
    if z[i] != '|': raise Bad('part |')
    b = [int(x) for x in z[i + 1:i + 37]]; i += 37
    if z[i] != 't': raise Bad('part t')
    X = [int(x) for x in z[i + 1:i + 7]]; i += 7
    if max(b) >= 2 ** 44 or min(b) < 0 or max(abs(x) for x in a[4:]) >= 2 ** 47 or not all(0 <= x < 2 ** 48 for x in X): raise Bad('tube data')
    P = sum((n + 2 ** 47) << (48 * k) for k, n in enumerate(a[4:]))
    return (r, '%s ⟨0x%x, %d, %d, %d, %d, 0x%x⟩' % (ytxt48(Y) if fine else ytxt(Y), P, *a[:4], sum(n << (44 * k) for k, n in enumerate(b))), '0x%x' % sum(n << (48 * k) for k, n in enumerate(X))), i


def fl(tok): return RU.fl(tok + '.000')


def pflL(tok):
    g = tok.split('.')
    if g[-1][:1] == 'G':
        t, s = int(g[-1][1]), int(g[-1][2])
        if len(g[-1]) != 3 or t not in (1, 2, 3) or s > 1 or g[4] != '0,0': raise Bad('flags %s' % tok)
        return '(.g ⟨%s, %d, %s⟩)' % (_pfl0('.'.join(g[:-1])), t, 'true' if s else 'false')
    return '(.o %s)' % _pfl0(tok)


_pfl0 = RU.pfl


ARI = ['AZ', 'arZ']


V1BAD = [False]


REL = [False]


class NeedZ(Bad):
    """a certificate that needs the leaves RMZ"""


def leaf(z, i, cnt):
    """leaf of E1L2KT.R0.RMZ (REL = 2), E1L2KT.R0.RMY (REL = 1) or U0AK.G5.RM5"""
    t, j, zc = leafR(z, i, cnt)
    if zc: return '(.inr %s)' % t, j
    return ('(.inl %s)' % t if REL[0] == 2 else t), j


def leafR(z, i, cnt):
    """leaf of E1L2KT.R0.RMY (REL) or U0AK.G5.RM5;  third entry: a box of kind cross or crossF with r2 taken out (E1L2KT.R0.XwC)"""
    if z[i] not in ('r', 'R'):
        t, j = leaf5(z, i, cnt)
        return ('(.inl %s)' % t if REL[0] else t), j, False
    if not REL[0]: raise Bad('weight box')
    ul, uh = int(z[i + 1]), int(z[i + 2]); k = i + 3
    if z[i] == 'R':
        m, n, lo, hi = [int(x) for x in z[k:k + 4]]; k += 4
        if m not in (0, 1, 2) or z[k] != 'p': raise Bad('R %s' % z[i:i + 9])
        g = _rng0([ul, SC if m == 0 else lo, 0], [uh, SC if m == 0 else hi, 0], 1)
        t, j, q = rule(z, k, g, _pfl0)
        cnt['R%d%s' % (m, q)] += 1; y = '⟨%d, %s, %d, %s⟩' % (m, fl(z[k + 1].split('.')[0]), n, t.replace('(.%s .p ' % q, '(.%s ' % q, 1))
        if q in ('cross', 'crossF'):
            if REL[0] != 2: raise NeedZ('R %s' % q)
            return y, j, True
        return '(.inr (.inr %s))' % y, j, False
    if z[k] == 'p':
        t, j, q = rule(z, k, _rng0([ul, SC, 0], [uh, SC, 0], 1), _pfl0); cnt['r' + q] += 1
        return '(.inr (.inl (.inl %s)))' % t.replace('(.%s .p ' % q, '(.%s .n ' % q, 1), j, False
    if z[k] not in ('y', 'h') or z[k + 4] != 'p': raise Bad('r %s' % z[k:k + 5])
    n, lo, hi = int(z[k + 1]), int(z[k + 2]), int(z[k + 3])
    t, j, q = rule(z, k + 4, _rng0([ul, lo, 0], [uh, hi, 0], 1), pflL); cnt['r' + z[k] + q] += 1
    return '(.inr (.inl (.inr (.%s ⟨%s, %d, %s⟩))))' % ('inl' if z[k] == 'y' else 'inr', fl(z[k + 5].split('.')[0]), n, t.replace('(.%s .p ' % q, '(.%s .n ' % q, 1)), j, False


def rule(z, i, g, pf):
    """a program rule with the range record g -> text, next, kind"""
    RU.pfl, RU.rng = pf, lambda a_, b_, e_: g; c = collections.Counter()
    try: kd, t, j = RU.leaf(z, i, [SC, SC, 0], [SC, SC, 0], 1, c)
    finally: RU.pfl, RU.rng = _pfl0, _rng0
    if kd != 'S': raise Bad('kind %s' % kd)
    return t, j, [x for x in ('pair', 'face', 'cross', 'crossF') if t.startswith('(.%s .p ' % x)][0]


def leaf5(z, i, cnt):
    """leaf of U0AK.G5.RM5;  a box with the letter q: tested with U0AK.SQ.arQ (sharper segments, relation D, cone rule)"""
    k = i + 4 if z[i] in ('y', 'h') else i
    q = z[k] == 'q'
    if q: z[k] = 'p'
    if V1BAD[0] and k == i and z[i] == 'p':          # plain box: with a mirror run the general form
        t, j = leafP(z, i, cnt)
    else:
        t, j = leaf1(z, i, cnt); t = '(.inl %s)' % t
    if q:
        n = t.count(' .n ') + t.count(' .n,')
        if n != 1: raise Bad('q %d' % n)
        cnt['sharp'] += 1; ARI[0], ARI[1] = 'U0AK.SQ.AQ', 'U0AK.SQ.arS'; t = t.replace(' .n ', ' .q ').replace(' .n,', ' .q,')
    return t, j


def leafP(z, i, cnt):
    RU.rng = lambda lo, hi, e: _R1; c = collections.Counter()
    try: k, t, j = RU.leaf(z, i, [SC, SC, 0], [SC, SC, 0], 1, c)
    finally: RU.rng = _rng0
    if k != 'S': raise Bad('kind %s' % k)
    kd = [x for x in ('pair', 'face', 'cross', 'crossF') if t.startswith('(.%s .p ' % x)][0]
    t = t.replace('(.%s .p ' % kd, '(.%s .n ' % kd, 1)
    if kd in ('face', 'crossF'):
        cnt['P' + kd] += 1
        return '(.inr %s)' % t, j
    cnt['S' + kd] += 1
    return '(.inl (.inl (.inl (.inl (.o (.inl (.inl %s)))))))' % t, j


def leaf1(z, i, cnt):
    """end test of a box -> Lean text of U0AK.RL AZ PFl BRec3, next"""
    if z[i] in ('y', 'h'):
        k, lo, hi = int(z[i + 1]), int(z[i + 2]), int(z[i + 3]); lt = z[i] == 'y'
        if z[i + 4] != 'p': raise Bad('%s %s' % (z[i], z[i + 4]))
        g = _rng0([SC, lo, 0], [SC, hi, 0], 1); RU.pfl, RU.rng = pflL, lambda a_, b_, e_: g; c = collections.Counter()
        try: kd, t, j = RU.leaf(z, i + 4, [SC, SC, 0], [SC, SC, 0], 1, c)
        finally: RU.pfl, RU.rng = _pfl0, _rng0
        if kd != 'S': raise Bad('kind %s' % kd)
        q = [x for x in ('pair', 'face', 'cross', 'crossF') if t.startswith('(.%s .p ' % x)][0]
        if lt or q != 'pair':
            cnt[z[i] + q] += 1
            return '(.inr (.%s ⟨%s, %d, %s⟩))' % ('inl' if lt else 'inr', fl(z[i + 5].split('.')[0]), k, t.replace('(.%s .p ' % q, '(.%s .n ' % q, 1)), j
    t, j = leafS(z, i, cnt)
    return '(.inl %s)' % t, j


def leafS(z, i, cnt):
    """end test of a box -> Lean text of E1L2KT.RS AZ PFl BRec3, next"""
    if z[i] == 'Z':
        k = int(z[i + 3]); cnt['Z%d' % k] += 1
        if not 0 <= k <= 3: raise Bad('size kind')
        return '(.inr ⟨%s, %d, %d⟩)' % (fl(z[i + 1]), int(z[i + 2]), k), i + 4
    t, j = leaf0(z, i, cnt)
    return '(.inl %s)' % t, j


def leaf0(z, i, cnt):
    """end test of a box -> Lean text of E1L2KT.RT AZ PFl BRec3, next"""
    if z[i] == 'd':
        cnt['d'] += 1
        return '(.inr (.inl ((%s, %d), (%s, %s))))' % (fl(z[i + 1]), int(z[i + 2]), i_(int(z[i + 3])), i_(int(z[i + 4]))), i + 5
    if z[i] == 'h':
        cnt['h'] += 1
        k, lo, hi = int(z[i + 1]), int(z[i + 2]), int(z[i + 3])
        if z[i + 4] != 'p': raise Bad('h %s' % z[i + 4])
        n, R, j = RU.run(z, i + 5, _rng0([SC, lo, 0], [SC, hi, 0], 1))
        return '(.inr (.inr ⟨%s, %d, .n, %s, %s⟩))' % (fl(z[i + 5].split('.')[0]), k, n, R), j
    if z[i] == 'z' and int(os.environ.get('NDIR', '48')) > 64:      # a direction above 64, not a size box
        z[i] = 'm'; z[i + 2] = str(int(z[i + 2]) + 64)
    if z[i] == 'z':
        cnt['z' + z[i + 2]] += 1
        k = int(z[i + 2])
        if k in (0, 1): return '(.inl (.o (.inl (.inr ⟨%s, %s⟩))))' % (RU.fl(z[i + 1]), 'true' if k else 'false'), i + 3
        raise Bad('size kind')
    RU.rng = lambda lo, hi, e: _R1
    try: k, t, j = RU.leaf(z, i, [SC, SC, 0], [SC, SC, 0], 1, cnt)
    finally: RU.rng = _rng0
    if k != 'S': raise Bad('kind %s' % k)
    for q in ('pair', 'face', 'cross', 'crossF'): t = t.replace('(.%s .p ' % q, '(.%s .n ' % q)
    return '(.inl (.o (.inl (.inl %s))))' % t, j


PRC = {'z': .5 + .23 + .15, 'F': .5 + .23 + .8, 'd': .5 + .23 + .08, 'K': .5 + .23 + .08}


def tree(z, cnt):
    """tokens -> (sw, nested tuples): ('fin', part, leaf) | ('cut', ax, c, L, R) | ('re', a, box, S) | ('con', part, leaf, g, g0, g1, w, a, box, S) | ('out', ms, md); the last entry of each is its price"""
    p = 0
    sw = z[0] == '1'
    Lo, Hi = [-SC] * 3, [SC] * 3
    a0 = (0, 0, SC, 0, 0, 0, SC)
    b0 = (-SC, SC, -SC, SC, -SC, SC)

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
            P, j = part(z, i + 1); n = z[j]; t, j = leaf(z, j, cnt); cnt['F'] += 1
            return ('fin', P, t, PRC['d' if n in 'dm' else 'z' if n in 'zZ' else 'F'] - (.6 if P[1] is None else 0)), j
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


def pt(P, leaf_): return '%s (.own (.fin %s))' % (P[0], leaf_) if P[1] is None else '%s (.prt %s (.tub %s (.fin %s)))' % (P[0], P[1], P[2], leaf_)
def text(sw, t):
    k = t[0]
    if k == 'fin': return '(.fin %s)' % pt(t[1], t[2])
    if k == 'cut': return '(.cut %d %s %s %s)' % (t[1], i_(t[2]), text(sw, t[3]), text(sw, t[4]))
    if k == 're': return '(.re %s %s %s)' % (af(sw, t[1]), ' '.join(i_(x) for x in t[2]), text(sw, t[3]))
    if k == 'con': return '(.con %s %s %s %s %s %s %s %s)' % (pt(t[1], t[2]), i_(t[3]), i_(t[4]), i_(t[5]), i_(t[6]), af(sw, t[7]), ' '.join(i_(x) for x in t[8]), text(sw, t[9]))
    if k == 'out': return '(.out %s %s)' % (i_(t[1]), i_(t[2]))
    raise Bad(k)


def split(sw, t, nm, F, p, T, Z, out, cmax=12.0):
    """nm: prefix of the names, F: rows, p: list of polynomials, T: end test, Z: number for the contraction; definitions and theorems go to `out`; -> (Lean text of the tree, proof of its Bool)"""
    n = [0]
    TY = 'KP E1L2KT.R0.RM%s (Fl × Nat)' % ('Z' if REL[0] == 2 else 'Y') if REL[0] else 'KP (U0AK.G5.RM5 %s PFl BRec3) (Fl × Nat)' % ARI[0]
    hd = 'kpB %s %s (%s) (%s) loA hiA' % (F, p, T, Z)

    def new(x): n[0] += 1; return '%s%s%d' % (nm, x, n[0])
    def bx(b): return '(i3 %s %s %s)' % tuple(i_(b[k]) for k in (0, 2, 4)), '(i3 %s %s %s)' % tuple(i_(b[k]) for k in (1, 3, 5))
    def six(b): return ' '.join(i_(x) for x in b)

    def go(t, a, L, H):
        k = t[0]
        if t[-1] <= cmax or k in ('fin', 'out'):
            u = new('u')
            out.append('noncomputable def %s : %s := %s' % (u, TY, text(sw, t)))
            out.append('theorem %sb : %s %s %s %s %s = true := by decide +kernel' % (u, hd, u, a, L, H))
            return u, u + 'b'
        if k == 'cut':
            l, x = go(t[3], a, L, '(stI %s %d %s)' % (H, t[1], i_(t[2]))); r, y = go(t[4], a, '(stI %s %d %s)' % (L, t[1], i_(t[2])), H)
            return '(.cut %d %s %s %s)' % (t[1], i_(t[2]), l, r), '(kpB_cut %s %s)' % (x, y)
        if k == 're':
            b, (l, h) = af(sw, t[1]), bx(t[2]); i = new('ix')
            out.append('theorem %s : incB 0 %s %s %s %s %s %s 0 0 0 (%s 2) (%s 2) = true := by decide +kernel' % (i, a, b, L, H, l, h, L, H))
            s, x = go(t[3], b, l, h)
            return '(.re %s %s %s)' % (b, six(t[2]), s), '(kpB_re %s %s)' % (i, x)
        if k == 'con':
            b, (l, h) = af(sw, t[7]), bx(t[8]); c, i = new('c'), new('iy'); g = ' '.join(i_(x) for x in t[3:7]); W, P, q0 = pt(t[1], t[2]).split(' ', 2)
            out.append('noncomputable def %st : PT ((Fl × Nat) × Int) := %s' % (c, q0))
            q = '%s %s %st' % (W, P, c)
            out.append('theorem %s : coB %s %s (%s) %s %s %s %s %s = true := by decide +kernel' % (c, F, p, Z, q, g, a, L, H))
            out.append('theorem %s : incB 0 %s %s %s %s %s %s %s %s %s (Int.neg %s) %s = true := by decide +kernel' % (i, a, b, L, H, l, h, i_(t[3]), i_(t[4]), i_(t[5]), i_(t[6]), i_(t[6])))
            s, x = go(t[9], b, l, h)
            return '(.con %s %s %s %s %s)' % (q, g, b, six(t[8]), s), '(kpB_con %s %s %s)' % (c, i, x)
        raise Bad(k)
    return go(t, '(idA %s)' % ('true' if sw else 'false'), 'loA', 'hiA')
