#!/usr/bin/env python3
"""ruls_c4.py = its own copy of ruls_v2.py for U0AK.AllV1: programs .o (with la) / .l (without, group L + 7 digits), phase rule as UkA (letters u, v, y); wrap kinds S, U as before. ruls_v2.py : READER of the certificate trees of hD's production engine (the chain up to prod9, verb=2) -> LEAN TEXT for the rules RulS ArK PFl BRec3 of U0AN.AriV3 (U0AN.SideS3; with q boxes U0AN.SideF1).
NEW against v1: letter q = a program box in the floating arithmetic (constructor argument .f in place of .p; its runs M, r too); inside it a certificate may begin with f sw sp sq n (variable x, w = 2^sw x).
As a library (no other file needed):
   tree(tokens, lo, hi, eU, tub=False, wrap=None) -> (Lean text of NT / NT2, Counter of the rules used); lo, hi = the leaf's box (3 integers at 2^80), eU of the chart
   td(text) -> Lean text of C14HD.TD from the column "s0 s1 s2 s3 n0 .. n239 | M00 .. M55"
   wrap: format for every kind of rule: {'S': '%s'} (default: only RulS), e.g. {'S': '(.inl %s)', 'U': '(.inr %s)'} for a sum with the phase rule (kind U: UkR), 'E': the rule read on the block with bodies 1 and 3 exchanged.
   Unread is raised for a token without a Lean text (open box x, ?k, .L, a kind that wrap does not name): the side must be left out.
Leaf texts: m <flags> <dir> | u <t0 .. t5> <reg> | [e 1] p|q <flags> c k cr ci <six> [M <flags> c k cr ci <six>] [b <sr'> | r <sr'> <flags> c k cr ci <six>] twice; t <X0 .. X5> TREE | c <axis> <cut> TREE TREE
Command line: ruls_v2.py RESULT.tsv SIDES CHARTS WL NAME N [KINDS] : a test module over the root modules (own tube), only sides whose roots lie in WL/src and WL/out; KINDS = letters that a side must contain (p M r ..), comma list, '-' for all"""
import collections
import math
from fractions import Fraction
import os
import re
import sys


class Unread(Exception):
    pass


def B(c):
    return 'true' if c else 'false'


def grp(s, n):
    g = [int(x) for x in s.split(',')] if ',' in s else [int(x) for x in s]
    if len(g) != n:
        raise Unread('flags %s' % s)
    return g


def _cs(t):
    return math.cos(2 * math.pi * t / 48), math.sin(2 * math.pi * t / 48)


def d_cover(t):
    x, y = _cs(t)
    return '⟨%s, %s, %d, %d⟩' % (B(x > -1e-9), B(y >= -1e-9), round(abs(x) * 1000), round(abs(y) * 1000))


def d_mass(t):
    x, y = _cs(t)
    return '⟨%s, %s, %d, %d⟩' % (B(x >= 1e-9), B(y >= 0), round(abs(x) * 1000), round(abs(y) * 1000))


def d_W(t):
    """rule W: +-i with a = 0, else sr = false"""
    x, y = _cs(t)
    return '⟨false, %s, %d, %d⟩' % (B(y >= -1e-9), 0 if abs(x) < 1e-9 else round(abs(x) * 1000), round(abs(y) * 1000))


def iroot_up(n, k):
    """smallest m with m^k >= n"""
    if n <= 0:
        return 0
    m = 1 << -(-n.bit_length() // k)
    while True:
        q = ((k - 1) * m + n // m ** (k - 1)) // k
        if q >= m:
            break
        m = q
    while m ** k < n:
        m += 1
    return m


_LG = {}


def lg(m, up):
    k = (m, up)
    if k not in _LG:
        n = m ** 4096
        b = n.bit_length()
        p = n == 1 << (b - 1)
        _LG[k] = ((b - 1 if p else b) if up else b - 1) - 80 * 4096
    return _LG[k]


def rngH(lo, hi, eU):
    """U0AN.G.Rng of a box of a chart with half powers (eU = 6, LN5.HalfV1): the box runs over s = sigma^3 with s^2 = u; the hints must hold for Lean's enclosure of s: root by one quadratic polynomial with remainder, sizes added up; box near 0 (half width above .4 of the centre): lower end 0"""
    lo, hi = [x - 16 if x > 0 else x for x in lo], [x + 16 for x in hi]
    K, S = 1 << 30, 1 << 80
    a, b = Fraction(lo[0] + hi[0], 2), Fraction(hi[0] - lo[0], 2)
    rho = b / a if a > 0 else Fraction(9)
    w = math.isqrt(int(max(a, 0)) << 80)
    f = 1 + rho / 2 + rho ** 2 / 8 + 2 * rho ** 3 + Fraction(1, 1 << 48)       # Lean's remainder was .83 rho^3 in a box with rho = .0036
    if lo[0] > 0 and rho < Fraction(2, 5):
        up, dn = int(w * f) + 4, int(w * (2 - f)) - 4
    else:
        up, dn = max(int(w * f) + 4 if rho < 1 else 0, math.isqrt((hi[0] + (hi[0] >> 60) + 4) << 80) + 8), 0
    zs = dn <= 0
    m1 = iroot_up(up << 160, 3)
    s1 = lg(m1, True)
    m0 = s0 = 0
    if not zs:
        m0 = iroot_up(dn << 160, 3) - 1
        s0 = lg(m0, False)
    n0 = max(lo[1], 0)
    r0 = lg(n0, False) if n0 > 0 else 0
    return '⟨⟨%d, %d, %d, %d, %s, %s⟩, %d, %d, %d, %d⟩' % (s0 + K, s1 + K, r0 + K, lg(hi[1], True) + K, B(zs), B(lo[1] <= 0), m1, m0, hi[1], n0)


def rng(lo, hi, eU):
    """U0AN.G.Rng of the box (packed box rounded outward by a few units), the hints_v2"""
    if eU < 0:
        return rngH(lo, hi, -eU)
    lo, hi = [x - 16 if x > 0 else x for x in lo], [x + 16 for x in hi]
    m1 = iroot_up(hi[0] << (80 * (eU - 1)), eU)
    s1 = lg(m1, True)
    K = 1 << 30
    if lo[0] > 0:
        m0 = iroot_up(lo[0] << (80 * (eU - 1)), eU) - 1
        s0 = lg(m0, False)
    else:
        m0 = s0 = 0
    n0 = max(lo[1], 0)
    r0 = lg(n0, False) if n0 > 0 else 0
    return '⟨⟨%d, %d, %d, %d, %s, %s⟩, %d, %d, %d, %d⟩' % (s0 + K, s1 + K, r0 + K, lg(hi[1], True) + K, B(lo[0] <= 0), B(lo[1] <= 0), m1, m0, hi[1], n0)


G0 = '⟨⟨0, 0, 0, 0, false, false⟩, 0, 0, 0, 0⟩'
F0 = '⟨false, false, false, false, false, 0, 0, 0, 0, false⟩'


def fl(tok):
    """flags of a mass box: <u2 w3 u3 xx yy>.<mu la y1>[.<net uU>]"""
    g = tok.split('.')
    a, m = grp(g[0], 5), grp(g[1], 3)
    return '⟨%s, %d, %d, %d, 0, false⟩' % (', '.join(B(x) for x in a), *m)


def pfl(tok):
    """flags of a program box -> U0AN.G.PFl: <u2 w3 u3 xx yy>.<mu la y1>.<t1 t2 t3 t5>.<tp ef>.<fc,fm>.<fU fl>.<fe ft>[.<fq k2 k3>]"""
    g = tok.split('.')
    if g[-1] == 'L':
        raise Unread('network without la')
    if not 7 <= len(g) <= 8:
        raise Unread('flags %s' % tok)
    a, m, t, p, f, u, e = grp(g[0], 5), grp(g[1], 3), grp(g[2], 4), grp(g[3], 2), grp(g[4], 2), grp(g[5], 2), grp(g[6], 2)
    q = grp(g[7], 3) if len(g) == 8 else [0, 0, 0]
    if not (m[0] <= 4 and m[1] <= 2 and m[2] <= 5 and max(t) <= 3 and p[0] <= 5 and p[1] <= 3 and f[0] <= 12 and f[1] <= 9 and u[0] <= 2 and e[0] <= 2):
        raise Unread('flags %s' % tok)
    return '⟨%s, ⟨%d, %d, %d, %d, %d, %d⟩, %s, %d, %d, %d, %s, %s, %d, %s, %d, %s⟩' % (fl(tok), *t, *p, B(any(q)), f[0], f[1], q[0], B(q[1]), B(q[2]), u[0], B(u[1]), e[0], B(e[1]))


_pfl = pfl


def pfl(tok):
    """program of a run -> U0AK.PFlA"""
    g = tok.split('.')
    if g[-1][:1] == 'G' and len(g[-1]) == 3 and g[-1][1:].isdigit():
        t, s = int(g[-1][1]), int(g[-1][2])
        if t not in (1, 2, 3) or s > 1:
            raise Unread('flags %s' % tok)
        if g[4] not in ('0,0', '00'):
            raise Unread('G with a grouped form')
        return '(.g ⟨%s, %d, %s⟩)' % (_pfl('.'.join(g[:-1])), t, B(s))
    if g[-1][:1] == 'L' and len(g[-1]) == 8 and g[-1][1:].isdigit():
        d = [int(x) for x in g[-1][1:]]
        if d[0] > 5 or max(d[1:]) > 2:
            raise Unread('flags %s' % tok)
        return '(.l ⟨%s, ⟨%s⟩⟩)' % (_pfl('.'.join(g[:-1])), ', '.join(map(str, d)))
    return '(.o %s)' % _pfl(tok)


def certs(z, i, flt=False):
    L = []
    for _ in range(6):
        if z[i] == 'w':
            L.append('⟨true, %s, 0, 0, []⟩' % d_W(int(z[i + 1])))
            i += 2
            continue
        a = 0
        if z[i] == 'f' and flt:
            a = int(z[i + 1]) + 1048576
            if a < 0:
                raise Unread('exponent')
            i += 1
        elif z[i] != 's':
            raise Unread('label %s' % z[i])
        sp, sq, n = int(z[i + 1]), int(z[i + 2]), int(z[i + 3])
        i += 4
        q = []
        for _ in range(n):
            k, j, d, e = int(z[i]), int(z[i + 1]), int(z[i + 2]), int(z[i + 3])
            i += 4
            q.append('⟨%d, %d, %s, %d⟩' % (k, j, d_cover(d), e))
        L.append('⟨false, ⟨false, false, %d, 0⟩, %d, %d, [%s]⟩' % (a, sp, sq, ', '.join(q)))
    return ', '.join(L), i


def run(z, i, g, flt=False):
    """<flags> c k cr ci <six certificates> -> (PFl, BRec3, next)"""
    n = pfl(z[i])
    c, k, cr, ci = [int(x) for x in z[i + 1:i + 5]]
    s, i = certs(z, i + 5, flt)
    return n, '⟨%s, false, false, %d, %d, %d, %d, %d, %s, %s⟩' % (F0, c, k, cr, ci, math.isqrt(cr * cr + ci * ci) + 1, g, s), i


def leaf(z, i, lo, hi, eU, cnt):
    """one box -> (kind, text, next); kind S (RulS), U (phase rule), E (RulS on the exchanged block)"""
    K = 'S'
    if z[i] == 'e':
        if z[i + 1] not in ('1', '2'):
            raise Unread('unit %s' % z[i + 1])
        K = 'E' if z[i + 1] == '1' else 'F'
        i += 2
    x = z[i]
    if x == 'm':
        cnt[K + 'm'] += 1
        return K, '(.mass %s %s)' % (fl(z[i + 1]), d_mass(int(z[i + 2]))), i + 3
    if x == 'h':
        cnt[K + 'h'] += 1
        if K != 'S':
            raise Unread('energy test on an exchanged block')
        return 'H', fl(z[i + 1]), i + 2
    if x == 'u':
        cnt['u'] += 1
        return 'U', '(.c1 ⟨%s, %s⟩)' % (', '.join(str(int(v)) for v in z[i + 1:i + 7]), B(int(z[i + 7]))), i + 8
    if x == 'v':
        cnt['v'] += 1
        return 'U', '(.c2 ⟨⟨%s, false⟩, true, %d, %s⟩)' % (', '.join(str(int(v)) for v in z[i + 1:i + 7]), int(z[i + 7]), B(int(z[i + 8]))), i + 9
    if x == 'y':
        cnt['y'] += 1
        return 'U', '(.c2 ⟨⟨%s, false⟩, false, 0, false⟩)' % ', '.join(str(int(v)) for v in z[i + 1:i + 7]), i + 7
    if x not in ('p', 'q'):
        raise Unread('box %s' % x)
    flt = x == 'q'
    n, R, i = run(z, i + 1, rng(lo, hi, eU), flt)
    mir, oth = None, []
    if i < len(z) and z[i] == 'M':
        m, M, i = run(z, i + 1, G0, flt)
        mir = (m, M)
    while i < len(z) and z[i] in ('b', 'r'):
        if z[i] == 'b':
            oth.append('(.big %s)' % B(int(z[i + 1])))
            i += 2
        else:
            s = B(int(z[i + 1]))
            m, M, i = run(z, i + 2, G0, flt)
            oth.append('(.run %s %s %s)' % (s, m, M))
    if len(oth) not in (0, 2) or (i < len(z) and z[i] not in ('c', 't', 'm', 'h', 'u', 'v', 'y', 'e', 'p', 'q', 'x', 'o', 'P')):
        raise Unread('further choices %d, next %s' % (len(oth), z[i] if i < len(z) else '-'))
    w = ('crossF' if oth else 'face') if mir else ('cross' if oth else 'pair')
    cnt[K + w + ('.f' if flt else '')] += 1
    return K, '(.%s .%s %s%s %s%s%s)' % (w, 'f' if flt else 'p', n, ' ' + mir[0] if mir else '', R, ' ' + mir[1] if mir else '', ''.join(' ' + o for o in oth)), i


def tree(z, lo, hi, eU, tub=False, wrap=None):
    wrap = wrap or {'S': '%s'}
    cnt = collections.Counter()

    def go(i, lo, hi):
        if z[i] == 't':
            if not tub:
                raise Unread('tube in a tree over the own tube')
            cnt['t'] += 1
            P = 0
            for a in range(6):
                n = int(z[i + 1 + a])
                if not 0 <= n < 2 ** 48:
                    raise Unread('radius')
                P |= n << (48 * a)
            t, j = go(i + 7, lo, hi)
            return '(.tub 0x%x %s)' % (P, t), j
        if z[i] == 'c':
            a, c = int(z[i + 1]), int(z[i + 2])
            h1, l2 = list(hi), list(lo)
            h1[a] = c
            l2[a] = c
            s, j = go(i + 3, lo, h1)
            t, j = go(j, l2, hi)
            return '(.cut %d (%d) %s %s)' % (a, c, s, t), j
        k, t, j = leaf(z, i, lo, hi, eU, cnt)
        if k not in wrap:
            raise Unread('kind %s' % k)
        return '(.fin %s)' % (wrap[k] % t), j

    s, j = go(0, list(lo), list(hi))
    if j != len(z):
        raise Unread('tokens left')
    return s, cnt


def ptree(z, lo, hi, eU, tds=(), wrap=None, rb=48):
    wrap = wrap or {'S': '%s'}
    cnt = collections.Counter()

    np = [0]

    def top(i, lo, hi):
        """tree above the parts (F2NG.PT): cut | own | prt"""
        if z[i] == 'c':
            a, c = int(z[i + 1]), int(z[i + 2])
            h1, l2 = list(hi), list(lo)
            h1[a] = c
            l2[a] = c
            s, j = top(i + 3, lo, h1)
            t, j = top(j, l2, hi)
            return '(.cut %d (%d) %s %s)' % (a, c, s, t), j
        if z[i] == 'o':
            cnt['o'] += 1
            tub[0] = False
            t, j = go(i + 1, lo, hi)
            return '(.own %s)' % t, j
        if z[i] == 'P':
            if int(z[i + 1]) != np[0] or np[0] >= len(tds):
                raise Unread('part number')
            cnt['P'] += 1
            np[0] += 1
            tub[0] = True
            y, d = tds[np[0] - 1]
            t, j = go(i + 2, lo, hi)
            return '(.prt 0x%x %s %s)' % (y, d, t), j
        raise Unread('part %s' % z[i])

    tub = [False]

    def go(i, lo, hi):
        if z[i] == 't':
            if not tub[0]:
                raise Unread('tube in a tree over the own tube')
            cnt['t'] += 1
            P = 0
            for a in range(6):
                n = int(z[i + 1 + a])
                if not 0 <= n < 2 ** rb:
                    raise Unread('radius')
                P |= n << (rb * a)
            t, j = go(i + 7, lo, hi)
            return '(.tub 0x%x %s)' % (P, t), j
        if z[i] == 'c':
            a, c = int(z[i + 1]), int(z[i + 2])
            h1, l2 = list(hi), list(lo)
            h1[a] = c
            l2[a] = c
            s, j = go(i + 3, lo, h1)
            t, j = go(j, l2, hi)
            return '(.cut %d (%d) %s %s)' % (a, c, s, t), j
        k, t, j = leaf(z, i, lo, hi, eU, cnt)
        if k not in wrap:
            raise Unread('kind %s' % k)
        return '(.fin %s)' % (wrap[k] % t), j

    s, j = top(0, list(lo), list(hi))
    if j != len(z):
        raise Unread('tokens left')
    if np[0] != len(tds):
        raise Unread('parts left')
    return s, cnt


def tdp(s):
    """td column of a side in parts: entries separated by ; 72 integers of Y | 4 shifts 240 integers | 36 integers -> [(Y, TD text)]"""
    o = []
    for e in s.split(';'):
        e = e.strip()
        if e.startswith('W'):
            raise Unread('wide part')
        y, r = e.split('|', 1)
        y = [int(x) for x in y.split()]
        if len(y) != 72 or max(abs(x) for x in y) >= 2 ** 79:
            raise Unread('matrix of a part')
        o.append((sum((n + 2 ** 79) << (80 * i) for i, n in enumerate(y)), td(r)))
    return o


def wide(s):
    """a td column with at least one wide part"""
    return any(e.strip().startswith('W') for e in s.split(';'))


def tdw(s):
    """as tdp, for LN5.WideV1: every part in wide fields (a narrow part between wide ones is written wide too): matrix 128 bits (offset 2^127, units 2^-48), cubics 96 bits (offset 2^95), slope table 84 bits in units 2^-40"""
    o = []
    for e in s.split(';'):
        e = e.strip()
        w = e.startswith('W')
        y, a, b = (e[1:] if w else e).split('|')
        y, a, b = [int(x) for x in y.split()], [int(x) for x in a.split()], [int(x) for x in b.split()]
        if not w:
            b = [x << 20 for x in b]
        if len(y) != 72 or max(abs(x) for x in y) >= 2 ** 127:
            raise Unread('matrix of a wide part')
        if len(a) != 244 or len(b) != 36 or max(b) >= 2 ** 84 or min(b) < 0 or max(abs(x) for x in a[4:]) >= 2 ** 95 or not 0 <= min(a[:4]) <= max(a[:4]) <= 400:
            raise Unread('wide tube data')
        S = [a[0]] + [a[1]] * 3 + [a[2]] * 6 + [a[3]] * 10
        if any(abs(x) << S[i % 20] > 2 ** 117 for i, x in enumerate(a[4:])):
            raise Unread('coefficient above 2^117')
        P = sum((n + 2 ** 95) << (96 * i) for i, n in enumerate(a[4:]))
        o.append((sum((n + 2 ** 127) << (128 * i) for i, n in enumerate(y)), '⟨0x%x, %d, %d, %d, %d, 0x%x⟩' % (P, *a[:4], sum(n << (84 * i) for i, n in enumerate(b)))))
    return o


def td(s):
    a, b = s.split('|')
    a, b = [int(x) for x in a.split()], [int(x) for x in b.split()]
    if len(a) != 244 or len(b) != 36 or max(b) >= 2 ** 44 or min(b) < 0 or max(abs(x) for x in a[4:]) >= 2 ** 47:
        raise Unread('tube data')
    P = sum((n + 2 ** 47) << (48 * i) for i, n in enumerate(a[4:]))
    return '⟨0x%x, %d, %d, %d, %d, 0x%x⟩' % (P, *a[:4], sum(n << (44 * i) for i, n in enumerate(b)))


def boxes(fn):
    """engine sides: (family, chart, side, leaf) -> (lo, hi)"""
    D = {}
    for ln in open(fn):
        w = ln.split()
        if len(w) > 10:
            D[(w[0], w[1], w[2], w[3])] = ([int(x) for x in w[-6:-3]], [int(x) for x in w[-3:]])
    return D


def charts(fn):
    """chart -> eU; -eU for a chart with half powers (an exponent z with 3 z not a multiple of eU: G8A G8B G9A G9B)"""
    D = {}
    for ln in open(fn):
        if ln.startswith('CHART'):
            w = ln.split()
            e = int(w[3])
            D[w[1]] = -e if any((3 * int(w[i])) % e for i in (4, 8, 10, 13, 14, 15)) else e
    return D


def root(wl, rt):
    s = open('%s/src/WDL1/F/Rt/%s.lean' % (wl, rt)).read()
    return re.search(r'theorem T : TreeOKD2 (\S+) (\S+) cf cb (\(.*?\)) t (\S+) :=', s).groups()


def main():
    res, sides, chs, wl, name, N = sys.argv[1:7]
    kinds = [k for k in (sys.argv[7] if len(sys.argv) > 7 else '-').split(',') if k != '-']
    bx, eu, out, tot, bad = boxes(sides), charts(chs), [], collections.Counter(), collections.Counter()
    for ln in open(res):
        w = ln.rstrip('\n').split('\t')
        if int(w[4]) <= 0:
            continue
        rt = w[0].rsplit('_', 1)[0]
        z = w[-1].split()
        if any(k not in z for k in kinds) or not (os.path.exists('%s/src/WDL1/F/Rt/%s.lean' % (wl, rt)) and os.path.exists('%s/out/WDL1/F/Rt/%s.olean' % (wl, rt))):
            continue
        lo, hi = bx[(w[0], w[1], w[2], w[3])]
        try:
            t, c = tree(z, lo, hi, eu[w[1]])
        except Unread as e:
            bad[str(e)] += 1
            continue
        out.append((rt, w[1], w[2], int(w[3]), t, c))
        tot += c
        if len(out) >= int(N):
            break
    print('-- sides', len(out), dict(tot), 'left out', dict(bad), file=sys.stderr)
    print('import U0AN.SideF1\n' + '\n'.join('import ' + m for m in sorted({'WDL1.F.Rt.' + o[0] for o in out} | {'U0ANC.' + o[1] for o in out})))
    print('\nset_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option Elab.async false\nset_option profiler true\nset_option profiler.threshold 100\n\nnamespace U0AT.%s\n\nopen WDL1 C14HD U0AN.G\n' % name)
    for i, (rt, ch, sd, k, t, c) in enumerate(out):
        ci, R, dr, C = root(wl, rt)
        cm, inst = ci.split('.')[-2:]
        r = 'WDL1.F.Rt.' + rt
        q = 'Z' if re.search(r'_(GZ|MZ)\d?_', ch) else ''
        st = 'leafImgD2 %s (%s.cf %d) (%s.cb %d)' % (ci, r, k, r, k)
        print('/-- %s leaf %d side %s, %s: %s -/' % (r, k, sd, ch, ' '.join('%s %d' % x for x in sorted(c.items()))))
        print('theorem s%d : %s ⊆ DeadSet %s.cls :=\n  ownF_%s%s U0ANC.%s.lnk_%s (leafOK_tree %s.t %s %s.T %d (by decide +kernel)) rfl (t := %s) (by decide +kernel)' % (i, st if sd == 'S' else 'K03HG.Cover.negSet (%s)' % st, ci, sd, q, cm, inst, r, C, r, k, t))
    print('\nend U0AT.%s\n' % name)
    for i in range(len(out)):
        print('#print axioms U0AT.%s.s%d' % (name, i))


if __name__ == '__main__':
    main()
