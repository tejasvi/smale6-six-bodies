#!/usr/bin/env python3
"""ruls_v1.py (2026-12-23): READER of the certificate trees of hD's production engine (the earlier patch_box_v1 / v2, verb=2) -> LEAN TEXT for U0AN.SideS3 (rules RulS ArK PFl BRec3 of U0AN.AriV3).
As a library (no other file needed):
   tree(tokens, lo, hi, eU, tub=False, wrap=None)  -> (Lean text of NT / NT2, Counter of the rules used);  lo, hi = the leaf's box (3 integers at 2^80), eU of the chart
   td(text)                                         -> Lean text of C14HD.TD from the column "s0 s1 s2 s3 n0 .. n239 | M00 .. M55"
   wrap: format for every kind of rule: {'S': '%s'} (default: only RulS), e.g. {'S': '(.inl %s)', 'U': '(.inr %s)'} for a sum with the earlier phase rule (kind U: UkR), 'E': the rule read on the block with bodies 1 and 3 exchanged.
   Unread is raised for a token without a Lean text (open box x, ?k, .L, a kind that wrap does not name): the side must be left out.
Leaf texts:  m <flags> <dir> | u <t0 .. t5> <reg> | [e 1] p <flags> c k cr ci <six> [M <flags> c k cr ci <six>] [b <sr'> | r <sr'> <flags> c k cr ci <six>] twice;  t <X0 .. X5> TREE | c <axis> <cut> TREE TREE
Command line:  ruls_v1.py RESULT.tsv SIDES CHARTS WL NAME N [KINDS] : a test module over the root modules (own tube), only sides whose roots lie in WL/src and WL/out; KINDS = letters that a side must contain (p M r ..), comma list, '-' for all"""
import collections
import math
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


NDIR = int(os.environ.get('NDIR', '48'))      # number of directions of the engine that wrote the text (numbers 0 .. NDIR - 1)


def _cs(t):
    if NDIR != 48 and t < 1000:
        assert 0 <= t < NDIR, t
        a = 2 * math.pi * t / NDIR
        return math.cos(a), math.sin(a)
    if t >= 1000:                                                                    # engine r6pd: number + 1000 of 384 directions, 4 digits
        a = 2 * math.pi * (t - 1000) / 384
        return math.cos(a), math.sin(a)
    return math.cos(2 * math.pi * t / 48), math.sin(2 * math.pi * t / 48)


def _dg(t):
    return 10000 if t >= 1000 or NDIR != 48 else 1000


def d_cover(t):
    x, y = _cs(t)
    return '⟨%s, %s, %d, %d⟩' % (B(x > -1e-9), B(y >= -1e-9), round(abs(x) * _dg(t)), round(abs(y) * _dg(t)))


def d_mass(t):
    x, y = _cs(t)
    return '⟨%s, %s, %d, %d⟩' % (B(x >= 1e-9), B(y >= 0), round(abs(x) * _dg(t)), round(abs(y) * _dg(t)))


def d_W(t):
    """rule W: +-i with a = 0, else sr = false"""
    x, y = _cs(t)
    return '⟨false, %s, %d, %d⟩' % (B(y >= -1e-9), 0 if abs(x) < 1e-9 else round(abs(x) * _dg(t)), round(abs(y) * _dg(t)))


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


def rng(lo, hi, eU):
    """U0AN.G.Rng of the box (packed box rounded outward by a few units), the earlier hints_v2"""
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
SWPOS0 = os.environ.get('SWPOS0', '0') == '1'
F0 = '⟨false, false, false, false, false, 0, 0, 0, 0, false⟩'


def fl(tok):
    """flags of a mass box: <u2 w3 u3 xx yy>.<mu la y1>[.<net uU>]"""
    g = tok.split('.')
    a, m = grp(g[0], 5), grp(g[1], 3)
    return '⟨%s, %d, %d, %d, 0, false⟩' % (', '.join(B(x) for x in a), *m)


def pfl(tok):
    """flags of a program box -> U0AN.G.PFl:  <u2 w3 u3 xx yy>.<mu la y1>.<t1 t2 t3 t5>.<tp ef>.<fc,fm>.<fU fl>.<fe ft>[.<fq k2 k3>]"""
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


def certs(z, i):
    """six label certificates.  2026-12-24: the floating arithmetic (DHFL.arN) tests the polynomials in w = 2^sw w' (field d.a = sw + 2^20, DHFL.daS); without the shift coefficients 10^30 apart lose
    all digits and the kernel refuses.  sw, one for the six labels of a run: the middle between the first and the last end of the segments of relations 0 and 1 (an end of relation 2 alone may lie 30 bits further out);
    a run without such an end takes the shift of the run before.  Below 6 bits: none.  The ends move along."""
    C, E, F = [], [], []
    for _ in range(6):
        if z[i] == 'w':
            C.append(('w', int(z[i + 1])))
            i += 2
            continue
        own = None                                  # 'S sw sp sq n ..' = the engine's own shift of this label (0 = none)
        if z[i] == 'S':
            own = int(z[i + 1])
            if own > 0 and SWPOS0: own = 0          # 2026-12-24: a positive shift costs the sign of a coefficient in the kernel; printed without shift all its 274 test boxes pass
            i += 1
        elif z[i] != 's':
            raise Unread('label %s' % z[i])
        sp, sq, n = int(z[i + 1]), int(z[i + 2]), int(z[i + 3])
        i += 4
        q = []
        for _ in range(n):
            k, j, d, e = int(z[i]), int(z[i + 1]), int(z[i + 2]), int(z[i + 3])
            i += 4
            q.append((k, j, d, e))
            if e and own is None:
                (E if k in (0, 1) else F).append((e - 1073741824) / 4096)
        C.append(('s', sp, sq, q, own))
    if E:
        certs.sw = round((min(E) + max(E)) / 2)
        certs.set = True
    elif F and not certs.set:
        certs.sw = round(min(F))
    sw0 = certs.sw if abs(certs.sw) >= 6 else 0
    L = []
    for c in C:
        sw = sw0 if len(c) < 5 or c[4] is None else c[4]
        if c[0] == 'w':
            L.append('⟨true, %s, 0, 0, []⟩' % d_W(c[1]))
            continue
        q = []
        for k, j, d, e in c[3]:
            if e:
                e -= 4096 * sw
                if e < 0:
                    raise Unread('segment end')
            q.append('⟨%d, %d, %s, %d⟩' % (k, j, d_cover(d), e))
        L.append('⟨false, ⟨false, false, %d, 0⟩, %d, %d, [%s]⟩' % (sw + 1048576 if sw else 0, c[1], c[2], ', '.join(q)))
    return ', '.join(L), i


certs.sw, certs.set = 0, False


def run(z, i, g):
    """<flags> c k cr ci <six certificates> -> (PFl, BRec3, next)"""
    n = pfl(z[i])
    c, k, cr, ci = [int(x) for x in z[i + 1:i + 5]]
    s, i = certs(z, i + 5)
    return n, '⟨%s, false, false, %d, %d, %d, %d, %d, %s, %s⟩' % (F0, c, k, cr, ci, math.isqrt(cr * cr + ci * ci) + 1, g, s), i


def leaf(z, i, lo, hi, eU, cnt):
    """one box -> (kind, text, next);  kind S (RulS), U (phase rule), E (RulS on the exchanged block)"""
    K = 'S'
    if z[i] == 'e':
        if z[i + 1] != '1':
            raise Unread('unit %s' % z[i + 1])
        K = 'E'
        i += 2
    x = z[i]
    if x == 'm':
        cnt[K + 'm'] += 1
        return K, '(.mass %s %s)' % (fl(z[i + 1]), d_mass(int(z[i + 2]))), i + 3
    if x == 'u':
        cnt['u'] += 1
        return 'U', '⟨%s⟩' % ', '.join(str(int(v)) for v in z[i + 1:i + 8]), i + 8
    if x != 'p':
        raise Unread('box %s' % x)
    n, R, i = run(z, i + 1, rng(lo, hi, eU))
    mir, oth = None, []
    if i < len(z) and z[i] == 'M':
        m, M, i = run(z, i + 1, G0)
        mir = (m, M)
    while i < len(z) and z[i] in ('b', 'r'):
        if z[i] == 'b':
            oth.append('(.big %s)' % B(int(z[i + 1])))
            i += 2
        else:
            s = B(int(z[i + 1]))
            m, M, i = run(z, i + 2, G0)
            oth.append('(.run %s %s %s)' % (s, m, M))
    if len(oth) not in (0, 2) or (i < len(z) and z[i] not in ('c', 't', 'm', 'u', 'e', 'p', 'x', 'z', '[')):
        raise Unread('further choices %d, next %s' % (len(oth), z[i] if i < len(z) else '-'))
    w = ('crossF' if oth else 'face') if mir else ('cross' if oth else 'pair')
    cnt[K + w] += 1
    return K, '(.%s .p %s%s %s%s%s)' % (w, n, ' ' + mir[0] if mir else '', R, ' ' + mir[1] if mir else '', ''.join(' ' + o for o in oth)), i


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
    return {w[1]: int(w[3]) for w in (ln.split() for ln in open(fn) if ln.startswith('CHART'))}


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
    print('import U0AN.SideS3\n' + '\n'.join('import ' + m for m in sorted({'WDL1.F.Rt.' + o[0] for o in out} | {'U0ANC.' + o[1] for o in out})))
    print('\nset_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option Elab.async false\nset_option profiler true\nset_option profiler.threshold 100\n\nnamespace U0AT.%s\n\nopen WDL1 C14HD U0AN.G\n' % name)
    for i, (rt, ch, sd, k, t, c) in enumerate(out):
        ci, R, dr, C = root(wl, rt)
        cm, inst = ci.split('.')[-2:]
        r = 'WDL1.F.Rt.' + rt
        q = 'Z' if re.search(r'_(GZ|MZ)\d?_', ch) else ''
        st = 'leafImgD2 %s (%s.cf %d) (%s.cb %d)' % (ci, r, k, r, k)
        print('/-- %s leaf %d side %s, %s: %s -/' % (r, k, sd, ch, ' '.join('%s %d' % x for x in sorted(c.items()))))
        print('theorem s%d : %s ⊆ DeadSet %s.cls :=\n  ownS_%s%s U0ANC.%s.lnk_%s (leafOK_tree %s.t %s %s.T %d (by decide +kernel)) rfl (t := %s) (by decide +kernel)' % (i, st if sd == 'S' else 'K03HG.Cover.negSet (%s)' % st, ci, sd, q, cm, inst, r, C, r, k, t))
    print('\nend U0AT.%s\n' % name)
    for i in range(len(out)):
        print('#print axioms U0AT.%s.s%d' % (name, i))


if __name__ == '__main__':
    main()
