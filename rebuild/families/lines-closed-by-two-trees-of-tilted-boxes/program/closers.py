"""closers.py: from the two rows that the search finds for a line to the Lean text of the module that closes the line.

A row is a tree in words.  It covers a box of three parameters; every node carries the box in tilted coordinates, seven whole numbers (cs al be cd ga de ep) and the range of the first coordinate:

  row   = tree | Z letter 0|1 h row row    the start tube of the line cut in two: the real or imaginary part of a letter
  tree  = 0|1 NODE                        1: the second and third parameter are exchanged
  NODE  = [ cs al be cd ga de ep lo hi    then one of
            O                             the box lies outside of the line's box
            C axis NODE NODE              cut in two halves
            A NODE                        the same box in other coordinates
            K part flags n kap g g0 g1 w NODE     the part and formula n give a smaller box
            F part leaf                   end of a branch: the part and one rule
  part  = W | P 72 numbers, 244 numbers | 36 numbers t 6 numbers       (the tube of the box: approximate inverse, cubic centre, bounds, radii; W: the tube of the whole line)
  leaf  = the rule that excludes the box, see leaf() below

Everything here is whole-number arithmetic; the only floating-point numbers are the prices that decide where a long tree is written as several theorems, and the cosines of 384 directions, rounded to four digits."""
import math

ONE = 1 << 80
HALF = ONE >> 1


class Bad(Exception):
    pass


def num(x): return '(%d)' % x if x < 0 else '%d' % x
def boo(c): return 'true' if c else 'false'


# ---------------------------------------------------------------- the rules at the ends of the branches

def digits(s, n):
    g = [int(x) for x in s.split(',')] if ',' in s else [int(x) for x in s]
    if len(g) != n:
        raise Bad('flags ' + s)
    return g


def flags(tok):
    """which formulas for the masses and edges: five switches, then three numbers"""
    g = (tok + '.000').split('.')
    a, m = digits(g[0], 5), digits(g[1], 3)
    return '⟨%s, %d, %d, %d, 0, false⟩' % (', '.join(boo(x) for x in a), *m)


def long_flags(tok):
    """the same for a box with six labels: also the formulas of the labels"""
    g = tok.split('.')
    if g[-1] == 'L' or not 7 <= len(g) <= 8:
        raise Bad('flags ' + tok)
    t, p, f, u, e = (digits(g[i], n) for i, n in ((2, 4), (3, 2), (4, 2), (5, 2), (6, 2)))
    q = digits(g[7], 3) if len(g) == 8 else [0, 0, 0]
    return '⟨%s, ⟨%d, %d, %d, %d, %d, %d⟩, %s, %d, %d, %d, %s, %s, %d, %s, %d, %s⟩' % (flags(tok), *t, *p, boo(any(q)), f[0], f[1], q[0], boo(q[1]), boo(q[2]), u[0], boo(u[1]), e[0], boo(e[1]))


def direction(t):
    """direction number t: 48 directions, or 1000 + number of 384 directions; (cosine, sine, scale)"""
    a = 2 * math.pi * (t - 1000) / 384 if t >= 1000 else 2 * math.pi * t / 48
    return math.cos(a), math.sin(a), 10000 if t >= 1000 else 1000


def dir_label(t):
    x, y, d = direction(t)
    return '⟨%s, %s, %d, %d⟩' % (boo(x > -1e-9), boo(y >= -1e-9), round(abs(x) * d), round(abs(y) * d))


def dir_mass(t):
    x, y, d = direction(t)
    return '⟨%s, %s, %d, %d⟩' % (boo(x >= 1e-9), boo(y >= 0), round(abs(x) * d), round(abs(y) * d))


def dir_weight(t):
    x, y, d = direction(t)
    return '⟨false, %s, %d, %d⟩' % (boo(y >= -1e-9), 0 if abs(x) < 1e-9 else round(abs(x) * d), round(abs(y) * d))


def root_up(n, k):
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


LOG = {}


def log2_4096(m, up):
    """4096 log2 (m / 2^80), rounded up or down"""
    if (m, up) not in LOG:
        n = m ** 4096
        b = n.bit_length()
        exact = n == 1 << (b - 1)
        LOG[m, up] = ((b - 1 if exact else b) if up else b - 1) - 80 * 4096
    return LOG[m, up]


def ranges(lo0, hi0, lo1, hi1, power):
    """the ranges of sigma and of the weight, as numbers and as logarithms"""
    lo0, lo1 = (x - 16 if x > 0 else x for x in (lo0, lo1))
    hi0, hi1 = hi0 + 16, hi1 + 16
    m1 = root_up(hi0 << (80 * (power - 1)), power)
    s1, big = log2_4096(m1, True), 1 << 30
    m0 = s0 = 0
    if lo0 > 0:
        m0 = root_up(lo0 << (80 * (power - 1)), power) - 1
        s0 = log2_4096(m0, False)
    n0 = max(lo1, 0)
    r0 = log2_4096(n0, False) if n0 > 0 else 0
    return '⟨⟨%d, %d, %d, %d, %s, %s⟩, %d, %d, %d, %d⟩' % (s0 + big, s1 + big, r0 + big, log2_4096(hi1, True) + big, boo(lo0 <= 0), boo(lo1 <= 0), m1, m0, hi1, n0)


NO_RANGE = '⟨⟨0, 0, 0, 0, false, false⟩, 0, 0, 0, 0⟩'
NO_FLAGS = '⟨false, false, false, false, false, 0, 0, 0, 0, false⟩'


def labels(z, i):
    """six labels: w direction | s first second n pieces | S shift first second n pieces"""
    L = []
    for _ in range(6):
        if z[i] == 'w':
            L.append('⟨true, %s, 0, 0, []⟩' % dir_weight(int(z[i + 1])))
            i += 2
            continue
        shift = 0
        if z[i] == 'S':
            shift = int(z[i + 1])
            i += 1
        elif z[i] != 's':
            raise Bad('label ' + z[i])
        first, second, n = int(z[i + 1]), int(z[i + 2]), int(z[i + 3])
        i += 4
        q = []
        for _ in range(n):
            k, j, d, e = (int(x) for x in z[i:i + 4])
            i += 4
            q.append('⟨%d, %d, %s, %d⟩' % (k, j, dir_label(d), e - 4096 * shift if e else 0))
        L.append('⟨false, ⟨false, false, %d, 0⟩, %d, %d, [%s]⟩' % (shift + (1 << 20) if shift else 0, first, second, ', '.join(q)))
    return ', '.join(L), i


def six_labels(z, i, r):
    """flags c k cr ci and six labels -> (flags, record, next)"""
    n = long_flags(z[i])
    c, k, cr, ci = (int(x) for x in z[i + 1:i + 5])
    s, i = labels(z, i + 5)
    return n, '⟨%s, false, false, %d, %d, %d, %d, %d, %s, %s⟩' % (NO_FLAGS, c, k, cr, ci, math.isqrt(cr * cr + ci * ci) + 1, r, s), i


def rule(z, r, arith):
    """a box excluded by a direction of the mass (m) or by six labels (p; q: with relation D), for one run or with the mirrored run M and further choices of signs b, r; r = ranges() of the box; -> (Lean text, number of words)"""
    if z[0] == 'm':
        return '(.mass %s %s)' % (flags(z[1]), dir_mass(int(z[2]))), 3
    if z[0] != 'p':
        raise Bad('rule ' + z[0])
    n, R, i = six_labels(z, 1, r)
    mirror, other = None, []
    if i < len(z) and z[i] == 'M':
        m, M, i = six_labels(z, i + 1, NO_RANGE)
        mirror = (m, M)
    while i < len(z) and z[i] in ('b', 'r'):
        if z[i] == 'b':
            other.append('(.big %s)' % boo(int(z[i + 1])))
            i += 2
        else:
            s = boo(int(z[i + 1]))
            m, M, i = six_labels(z, i + 2, NO_RANGE)
            other.append('(.run %s %s %s)' % (s, m, M))
    if len(other) not in (0, 2):
        raise Bad('further choices')
    w = ('crossF' if other else 'face') if mirror else ('cross' if other else 'pair')
    return '(.%s .%s %s%s %s%s%s)' % (w, arith, n, ' ' + mirror[0] if mirror else '', R, ' ' + mirror[1] if mirror else '', ''.join(' ' + o for o in other)), i


def leaf(z, i, box, form, copy_s, seen):
    """the rule at the end of a branch -> (Lean text, next)"""
    e = i
    while e < len(z) and z[e] not in ('[',):
        e += 1
    k, f = z[i], (lambda tok: flags(tok.split('.')[0]))
    if form == 'B':                                                        # one kind more: six labels with the coefficient b3 written with its cancellation first
        if k != 'B':
            t, e = leaf(z, i, box, 'U', copy_s, seen)
            return '(.inl %s)' % t, e
        zz = z[i + 2:e]
        t, n = rule(zz, ranges(box[0], box[1], ONE, ONE, 4), 'n')
        return '(.inr (.inr ⟨%s, %d, %s⟩))' % (f(zz[1]), int(z[i + 1]), t), i + 2 + n

    def rng(lo, hi): return ranges(box[0], box[1], lo, hi, 4)

    # the size rule, and the rule with the exact mass ratio: their place in the type depends on the form of the module
    two = form in ('U', 'W')
    if k == 'z':
        if z[i + 2] != '0':
            raise Bad('size rule')
        g = '.'.join(z[i + 1].split('.')[:2])
        return ('(.inr (.inr ()))' if two and copy_s else '(.inl (.inr %s))' % flags(g) if two else '(.inr %s)' % flags(g)), i + 3
    if two and k == 'd' and z[i + 2] == '5':
        if not copy_s:
            raise Bad('formula 5')
        return '(.inr (.inl (%s, %s)))' % (num(int(z[i + 3])), num(int(z[i + 4]))), i + 5
    if k in ('k', 'K'):                                                    # the relation K, for the mass or for the weight 1 / mass
        m, n, lo, hi = (int(x) for x in z[i + 1:i + 5]) if k == 'K' else (0, int(z[i + 1]), ONE, ONE)
        a = i + (5 if k == 'K' else 2)
        zz = z[a:e]
        t, w = rule(zz, rng(lo, hi), 'n')
        g, e = f(zz[1]), a + w
        t = '(.inr (.inl ⟨%s, %d, %s, %s⟩))' % (g, n, boo(m), t) if k == 'K' else '(.inr (.inr ⟨%s, %d, %s⟩))' % (g, n, t)
    elif k == 'y':                                                         # the relation N, for the mass
        zz = z[i + 3:e]
        t, w = rule(zz, rng(ONE, ONE), 'n')
        t, e = '(.inl (.inr ⟨%s, %d, %s, %s⟩))' % (f(zz[1]), int(z[i + 1]), boo(int(z[i + 2])), t), i + 3 + w
    elif k == 'v':                                                         # the relation N, for a weight in a range
        g, m, n, lo, hi = (int(x) for x in z[i + 1:i + 6])
        zz = z[i + 6:e]
        t, w = rule(zz, rng(lo, hi), 'n')
        t, e = '(.inl (.inl (.inr ⟨%s, %d, %s, %s, %s⟩)))' % (f(zz[1]), n, boo(m), boo(g), t), i + 6 + w
    elif k == 'l' or (k == 'h' and any(x in ('M', 'b', 'r') for x in z[i + 1:e])):     # the mass as a weight in a range
        zz, a = z[i + 4:e], 'n'
        if zz[0] == 'q':
            zz, a = ['p'] + zz[1:], 'd'
            seen.add('D')
        t, w = rule(zz, rng(int(z[i + 2]), int(z[i + 3])), a)
        t, e = '(.inl (.inl (.inl (.inr ⟨%s, %d, %s, %s⟩))))' % (f(zz[1]), int(z[i + 1]), boo(k == 'h'), t), i + 4 + w
    elif k == 'd':                                                         # no real mass
        t, e = '(.inl (.inl (.inl (.inl (.inr (.inl ((%s, %d), (%s, %s))))))))' % (flags(z[i + 1]), int(z[i + 2]), num(int(z[i + 3])), num(int(z[i + 4]))), i + 5
    elif k == 'h':                                                         # the mass as a weight, one run
        a = 'd' if z[i + 4] == 'q' else 'n'
        if a == 'd':
            seen.add('D')
        n, R, e = six_labels(z, i + 5, rng(int(z[i + 2]), int(z[i + 3])))
        t = '(.inl (.inl (.inl (.inl (.inr (.inr ⟨%s, %d, .%s, %s, %s⟩))))))' % (f(z[i + 5]), int(z[i + 1]), a, n, R)
    else:
        zz, a = z[i:e], 'n'
        if zz[0] == 'q':
            zz, a = ['p'] + zz[1:], 'd'
            seen.add('D')
        t, w = rule(zz, rng(ONE, ONE), a)
        t, e = '(.inl (.inl (.inl (.inl (.inl %s)))))' % t, i + w
    return ('(.inl (.inl %s))' if two else '(.inl %s)') % t, e


# ---------------------------------------------------------------- the boxes

def least(k, l, h): return k * l if k >= 0 else k * h
def most(k, l, h): return k * h if k >= 0 else k * l
def up(a, b): return -((-a) // b)


def image(p, a, b, box, g=0, g0=0, g1=0, dl=None, dh=None):
    """the least box in the coordinates b that holds the box in the coordinates a (cut by the inequality with g, g0, g1)"""
    cs, al, be, cd, ga, de, ep = a
    cs_, al_, be_, cd_, ga_, de_, ep_ = b
    l0, h0, l1, h1, l2, h2 = box
    if dl is None:
        dl, dh = l2, h2
    if be_ < 1 or ep_ < 1:
        raise Bad('thin')
    c, k0, k1 = ONE * (cs - cs_), al - al_, be
    lo1 = (c + least(k0, l0 - p, h0 - p) + least(k1, l1, h1)) // be_
    hi1 = up(c + most(k0, l0 - p, h0 - p) + most(k1, l1, h1), be_)
    K = be_ * (ONE * ONE * (cd - cd_) + ep * ONE * g) - de_ * (ONE * ONE * (cs - cs_))
    K0 = be_ * (ONE * (ga - ga_) + ep * g0) - de_ * (ONE * (al - al_))
    K1 = be_ * (ONE * de + ep * g1) - de_ * (ONE * be)
    K2, N = be_ * ep * ONE, ONE * be_ * ep_
    lo2 = (K + least(K0, l0 - p, h0 - p) + least(K1, l1, h1) + least(K2, dl, dh)) // N
    hi2 = up(K + most(K0, l0 - p, h0 - p) + most(K1, l1, h1) + most(K2, dl, dh), N)
    b = (l0, h0, lo1, hi1, lo2, hi2)
    if max(abs(x) for x in b[2:]) > HALF + (HALF >> 18):
        raise Bad('box')
    return b


def outside(p, a, box, lo, hi, sw):
    """two multipliers that separate the box from the line's box"""
    cs, al, be, cd, ga, de, ep = a
    l0, h0, l1, h1, l2, h2 = box
    s, d = (2, 1) if sw else (1, 2)
    T = 1 << 24
    r = round(T * de / be) if abs(de) < (abs(be) << 30) else 0
    r2 = round(T * ga / al) if al and abs(ga) < (abs(al) << 30) else 0
    c = [(1, 0), (-1, 0), (0, 1), (0, -1), (-r, T), (r, -T), (-r2, T), (r2, -T)]
    for n in range(1, 64):
        c += [(-r * n // 64, T), (r * n // 64, -T), (-r2 * n // 64, T), (r2 * n // 64, -T)]
    for ms, md in c:
        if ONE * (most(ms, lo[s], hi[s]) + most(md, lo[d], hi[d])) + 1 <= ONE * (ms * cs + md * cd) + least(ms * al + md * ga, l0 - p, h0 - p) + least(ms * be + md * de, l1, h1) + least(md * ep, l2, h2):
            return ms, md
    raise Bad('outside')


def tube(z, i):
    """a part -> (three Lean numbers | None, next): every group of numbers is one long number with fields of 80, 48, 44 and 48 binary digits"""
    if z[i] == 'W':
        return None, i + 1
    if z[i] != 'P':
        raise Bad('part')
    y, a, b, x = ([int(t) for t in z[i + 1 + s:i + 1 + e]] for s, e in ((0, 72), (72, 316), (317, 353), (354, 360)))
    if z[i + 317] != '|' or z[i + 354] != 't':
        raise Bad('part')
    if max(b) >= 1 << 44 or min(b) < 0 or max(abs(t) for t in a[4:]) >= 1 << 47 or not all(0 <= t < 1 << 48 for t in x):
        raise Bad('tube data')
    Y = 0
    for k, t in enumerate(y):
        t = t * 65536 + (1 << 79)
        if not 0 <= t < 1 << 80:
            raise Bad('inverse')
        Y |= t << (80 * k)
    A = sum((t + (1 << 47)) << (48 * k) for k, t in enumerate(a[4:]))
    return ('0x%x' % Y, '⟨0x%x, %d, %d, %d, %d, 0x%x⟩' % (A, *a[:4], sum(t << (44 * k) for k, t in enumerate(b))), '0x%x' % sum(t << (48 * k) for k, t in enumerate(x))), i + 361


SHORT, LONG = .4 + .23 + .08, .4 + .23 + .8                                # prices of a node; .63 of it is the tube


def tree(z, first, centre, half, form, copy_s, seen):
    """the words from place `first` on -> (exchanged?, nested tuples, next place); the last entry of every tuple is its price"""
    p, sw = centre[0], z[first] == '1'
    lo, hi = [centre[t] - half[t] for t in range(3)], [centre[t] + half[t] for t in range(3)]
    s, d = (2, 1) if sw else (1, 2)

    def region(i):
        if z[i] != '[':
            raise Bad('region')
        v = [int(x) for x in z[i + 1:i + 10]]
        return tuple(v[:7]), v[8], i + 10

    def go(i, a, box):
        b, _, i = region(i)
        if b == a:
            return body(i, a, box)
        bx = image(p, a, b, box)
        t, i = body(i, b, bx)
        return ('re', b, bx, t, t[-1]), i

    def body(i, a, box):
        k = z[i]
        if k == 'O':
            return ('out',) + outside(p, a, box, lo, hi, sw) + (.01,), i + 1
        if k == 'A':
            return go(i + 1, a, box)
        if k == 'C':
            ax, c = int(z[i + 1]), 0
            if ax == 0:
                c = region(i + 2)[1]
                if not box[0] < c < box[1]:
                    raise Bad('cut')
            l, r = list(box), list(box)
            l[2 * ax + 1] = r[2 * ax] = c
            l, i = go(i + 2, a, tuple(l))
            r, i = go(i, a, tuple(r))
            return ('cut', ax, c, l, r, l[-1] + r[-1]), i
        P, j = tube(z, i + 1)
        if k == 'F':
            n = z[j]
            t, j = leaf(z, j, box, form, copy_s, seen)
            return ('fin', P, t, (SHORT if n in 'dmz' else LONG) - (.63 if P is None else 0)), j
        if k == 'K':
            f, n, (kap, g, g0, g1, w) = z[j], int(z[j + 1]), (int(x) for x in z[j + 2:j + 7])
            b, _, i = region(j + 7)
            bx = image(p, a, b, box, g, g0, g1, -w, w)
            t, i = body(i, b, bx)
            return ('con', P, '((%s, %d), %s)' % (flags(f), n, num(kap)), g, g0, g1, w, b, bx, t, t[-1] + SHORT), i
        raise Bad('node ' + k)
    t, i = go(first + 1, (0, 0, ONE, 0, 0, 0, ONE), (lo[0], hi[0], lo[s], hi[s], lo[d], hi[d]))
    return sw, t, i


def forest(z, tube, seen):
    """rows in which the start tube of the line is cut: Z letter im h FOREST FOREST: the real (im = 0) or imaginary part of a letter in two ranges of half width h; tube = the first 30 numbers of side() -> nested tuples"""
    def go(i, r):
        if z[i] != 'Z':
            sw, t, i = tree(z, i, r[:3], r[3:6], 'J', True, seen)
            return ('tree', sw, t), i
        j, im, h = int(z[i + 1]), int(z[i + 2]), int(z[i + 3])
        a, b = (12 if im else 6) + j, (24 if im else 18) + j
        c, w = r[a], r[b]
        h, m = min(w, h), (w + 1) // 2 + 4
        if h < m:                                                         # the search takes halves larger by one part in 10^9
            if m - h > h // 10 ** 10 + 8:
                raise Bad('half width')
            h = m
        q = [list(r), list(r)]
        q[0][a], q[1][a], q[0][b], q[1][b] = c - w + h, c + w - h, h, h
        x, i = go(i + 4, q[0])
        y, i = go(i, q[1])
        return ('cut', j, im, c - w + h, h, c + w - h, h, x, y), i
    t, i = go(0, list(tube))
    if i != len(z):
        raise Bad('words left')
    return t


# ---------------------------------------------------------------- the Lean text of a tree

def coordinates(sw, a): return '⟨%s, %s⟩' % (boo(sw), ', '.join(num(x) for x in a))
def six(b): return ' '.join(num(x) for x in b)
def with_tube(P, t): return '(.own (.fin %s))' % t if P is None else '(.prt %s %s (.tub %s (.fin %s)))' % (*P, t)


def text(sw, t):
    k = t[0]
    if k == 'fin': return '(.fin %s)' % with_tube(t[1], t[2])
    if k == 'cut': return '(.cut %d %s %s %s)' % (t[1], num(t[2]), text(sw, t[3]), text(sw, t[4]))
    if k == 're': return '(.re %s %s %s)' % (coordinates(sw, t[1]), six(t[2]), text(sw, t[3]))
    if k == 'con': return '(.con %s %s %s %s %s)' % (with_tube(t[1], t[2]), six(t[3:7]), coordinates(sw, t[7]), six(t[8]), text(sw, t[9]))
    return '(.out %s %s)' % (num(t[1]), num(t[2]))


# the eight forms of a closing module: (module below, type of the rules, their test, test of a side, tube of the line, map of the letters, inclusion of boxes, closing theorem, program named in the head)
FORM = {
    'H': ('CloseV2', 'RH', 'raH %s pt5 (smlG cl) %s (clsP .%s)', 'naH', 'Dof', 'zmV (smlG cl)', 'incB', 'inKW_H', 'sml_txt.py'),
    'J': ('CloseV3', 'RJ', 'raJ %s pt5 (smlG cl) %s (clsP .%s)', 'naJ', 'Dof', 'zmV (smlG cl)', 'incB', 'inKW_J', 'smj_txt.py'),
    'T': ('CloseT1', 'RJ', 'raT %s pt5 (smlG cl) %s (clsP .%s)', 'naT', 'DofT', 'zmVT (smlG cl)', 'incB', 'inKW_T', 'smt_txt.py'),
    'U': ('CloseT2', 'RU', 'raU %s pt5 cl %s (clsP .%s)', 'naU', 'DofT', 'zmVU cl', 'incB', 'inKW_U', 'smu_txt.py'),
    'B': ('CloseB1', 'RB', 'raB %s pt5 cl %s (clsP .%s)', 'naB', 'DofT', 'zmVU cl', 'incB', 'inKW_B', 'smb_txt.py'),
    'Z': ('CloseZ1', 'RJ', 'raJ %s pt5 (smlG cl) %s (clsP .%s)', 'naZ', 'Dof', 'zmV (smlG cl)', 'Q2AF.incB', 'inKW_Z', 'smz_txt.py'),
    'F': ('FreeV1', 'RJ', 'raJ %s pt5 (smlG cl) %s (clsP .%s)', 'FR.naZ', 'Dof', 'zmV (smlG cl)', 'Q2AF.incB', 'FR.inKW_Z', 'smf_txt.py'),
    'W': ('IncV2', 'RW', 'raW %s pt5 cl %s (clsP .%s)', 'naW', 'DofV', 'zmVW cl', 'Q2AF.incB', 'inKW_W', 'smw_txt.py')}


def theorems(sw, t, name, copy_s, p, form, arith, out, tube=None):
    """a tree as definitions and theorems, one for every branch of price at most 12; returns the text of the tree and the proof of its test"""
    _, types, test, _, D, zm, inc, _, _ = FORM[form]
    sg, count, w = boo(copy_s), [0], boo(sw)
    fr = 'FR.' if form == 'F' else ''
    D = '(%s cl L)' % D
    C = tube or D
    head = '%satB %s 4 (%s) (%s %s) zmK (rLo %s) (rHi %s)' % (fr, C, test % (arith[1], sg, p), zm, sg, D, D)

    def new(x):
        count[0] += 1
        return '%s.%s%d' % (name, x, count[0])

    def corners(b): return tuple('(i3 %s %s %s)' % tuple(num(b[k + e]) for k in (0, 2, 4)) for e in (0, 1))

    def go(t, a, L, H):
        k = t[0]
        if t[-1] <= 12.0 or k in ('fin', 'out'):
            u = new('u')
            out.append('def %s : AT (%s %s) (Fl × Nat) := %s' % (u, types, arith[0], text(sw, t)))
            out.append('theorem %sb : %s %s %s %s %s = true := by decide +kernel' % (u, head, u, a, L, H))
            return u, u + 'b'
        if k == 'cut':
            c = num(t[2])
            l, x = go(t[3], a, L, '(stI %s %d %s)' % (H, t[1], c))
            r, y = go(t[4], a, '(stI %s %d %s)' % (L, t[1], c), H)
            return '(.cut %d %s %s %s)' % (t[1], c, l, r), '(%satCut %s %s)' % (fr, x, y)
        if k == 're':
            b, (l, h), i = coordinates(sw, t[1]), corners(t[2]), new('ix')
            out.append('theorem %s : %s (%s.pc 0) %s %s %s %s %s %s 0 0 0 (%s 2) (%s 2) = true := by decide +kernel' % (i, inc, '(%s)' % tube if tube else D, a, b, L, H, l, h, L, H))
            s, x = go(t[3], b, l, h)
            return '(.re %s %s %s)' % (b, six(t[2]), s), '(%satRe %s %s)' % (fr, i, x)
        b, (l, h), q, c, g = coordinates(sw, t[7]), corners(t[8]), new('q'), new('c'), six(t[3:7])
        out.append('def %s : PT ((Fl × Nat) × Int) := %s' % (q, with_tube(t[1], t[2])))
        out.append('theorem %s : %scnB %s 4 (%s %s) zmK %s %s %s %s %s %s %s = true := by decide +kernel' % (c, fr, C, zm, sg, q, g, a, b, six(t[8]), L, H))
        s, x = go(t[9], b, l, h)
        return '(.con %s %s %s %s %s)' % (q, g, b, six(t[8]), s), '(%satCon %s %s)' % (fr, c, x)
    return go(t, '(idA %s)' % w, '(prL %s (rLo %s))' % (w, D), '(prL %s (rHi %s))' % (w, D))


def cuts(t, name, copy_s, p, form, arith, out, tube, count):
    """a forest: the cuts of the start tube with their checks, and the trees over the pieces; returns the Lean text and the proof of its test"""
    fr = 'FR.' if form == 'F' else ''
    count[0] += 1
    k = count[0]
    if t[0] == 'tree':
        tx, proof = theorems(t[1], t[2], '%s.t%d' % (name, k), copy_s, p, form, arith, out, tube)
        return '(.tr %s %s)' % (boo(t[1]), tx), '(%sztTr %s)' % (fr, proof)
    _, j, im, c1, r1, c2, r2, x, y = t
    six_ = (j, boo(im), num(c1), num(r1), num(c2), num(r2))
    out.append('theorem %s.z%d : ccB %s %d %s %s %s %s %s = true := by decide +kernel' % (name, k, tube, *six_))
    names = ['%s.D%d_%d' % (name, k, q) for q in (0, 1)]
    for n, c, r in zip(names, (c1, c2), (r1, r2)):
        out.append('abbrev %s : KDataT := zcut %s %d %s %s %s' % (n, tube, j, boo(im), num(c), num(r)))
    a, u = cuts(x, name, copy_s, p, form, arith, out, names[0], count)
    b, v = cuts(y, name, copy_s, p, form, arith, out, names[1], count)
    return '(.zc %d %s %s %s %s %s %s %s)' % (*six_, a, b), '(%sztZc %s.z%d %s %s)' % (fr, name, k, u, v)


OPTIONS = '''set_option autoImplicit false
set_option exponentiation.threshold 5000
set_option linter.all false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
'''
OPEN = 'open U0AN U0AN.G C14HD PHCR KGP1.PB RKOMX HA1.GK HA1.GK.TM2 L8B.F1.Iv RK1.F3 RT0A.P384 WDL1 C143L1 GBQ1E1C VCHD DHFL WT1L GPH1 WKL1 F2HD RCLOC.EdgeW WCC1 F2NG GPH1.D35Bridge Q2AF Q2SM'


def closer(line, cls, centre, half, form, row_s, row_n, inclusion=None):
    """the module that closes a line; cls = 1 or 2 (class of the line), centre and half = the box of the line times 2^80, rows as strings; inclusion (form W): the texts of the second chart, see inclusion() below; for the forms Z and F it holds the numbers of a wider line with the same functions, whose start tube is cut"""
    below, _, _, side, _, _, _, final, prog = FORM[form]
    data, own, sets = ('DT', 'CT', 'GSetT') if form in 'TUB' else ('D', 'C', 'GSet')
    data, own, p, o, res, rel_d = 'Q2SM.%s.%s' % (data, line), 'Q2SM.%s.%s' % (own, line), 'two' if cls == 1 else 'three', [], [], False
    for name, copy_s, row in (('S', True, row_s), ('N', False, row_n)):
        seen, z = set(), row.split()
        if form in 'ZF':
            t = forest(z, inclusion['tube'], seen)
        else:
            sw, t, i = tree(z, 0, centre, half, form, copy_s, seen)
            if i != len(z):
                raise Bad('words left')
        arith = ('AD', 'arD') if 'D' in seen else ('AZ', 'arZ')
        rel_d = rel_d or 'D' in seen
        if form in 'ZF':
            tx, proof = cuts(t, name, copy_s, p, form, arith, o, '(Dof cl L)', [0])
        else:
            tx, proof = theorems(sw, t, name, copy_s, p, form, arith, o)
            tx = boo(sw) + ' ' + tx
        o.append('theorem %ss : %s %s pt5 cl .%s L %s %s = true := %s' % (name, side, arith[1], p, boo(copy_s), tx, proof))
    T = ['import Q2SM.' + below, 'import Q2AF.SplitAV1', 'import ' + data] + ['import Q2AF.RelDV1'] * rel_d
    T += ['', OPTIONS, '/-! # the set of the line %s%s closed: every end of the class with r_K in [1/20, 1] is excluded at its blocks and at their sign partners (pmQ2cells1 %s, 2026-12-24; INPUT 3, hD, chart sml from sigma = 0). Standard axioms only. -/'
          % (data, ' (letters with the cube root of d25 / sigma)' if form in 'TUB' else '', prog), '', 'namespace ' + own, '', OPEN, '', 'noncomputable section', '', 'abbrev cl : Bool := ' + boo(cls == 2)]
    if form == 'W':
        T += ['/-- the line in the letters with the cube root of d35 / d25 -/', 'def L : Ln := %s' % inclusion['L'], 'theorem eL : L = newV %s.L %s := rfl' % (data, inclusion['new']),
              'theorem inc : incV2 %s.L (newV %s.L %s) %s = true := by decide +kernel' % (data, data, inclusion['new'], inclusion['proof'])]
    elif form in 'ZF':
        T += ['/-- a wider line with the same functions -/', 'def L : Ln := %s' % inclusion['L'], 'theorem inc : incS %s.L L = true := by decide +kernel' % data]
    else:
        T += ['abbrev L : Ln := %s.L' % data]
    T += ['theorem okl : okL L = true := by decide +kernel'] + o + ['', '/-- **the set is closed** -/']
    n = '%s (cl := cl) (p := .%s) hEq rfl okl Ss Ns' % (final, p)
    T += ['theorem kw (hEq : GBRest.EdgeClosed GBRest.EqCubesReg) : RTHD1.InKW .%s (%s %d %s) := %s' % (p, sets, cls, data + '.L' if form in 'WZF' else 'L', 'inKW_ofV2 inc (eL ▸ %s)' % n if form == 'W' else 'inKW_ofS inc (%s)' % n if form in 'ZF' else n),
          '', 'end', '', 'end ' + own, '', '#print axioms %s.kw' % own]
    return '\n'.join(T) + '\n'


def parts(module, whole, size=1., mark=''):
    """a long closing module as a head, parts of about `size` million letters and the module itself, which imports them: {name: text}; mark: a letter behind the name of the line in the names of its parts"""
    L, line = whole.split('\n'), module.split('.')[-1] + mark
    a, b, e, nc = (next(i for i, l in enumerate(L) if l.startswith(s)) for s in ('namespace ', 'theorem okl ', '/-- **the set is closed** -/', 'noncomputable section'))
    imports, opt, doc, ns = [l for l in L[:a] if l.startswith('import ')], [l for l in L[:a] if l.startswith('set_option ')], next(l for l in L[:a] if l.startswith('/-!')), L[a]
    items = [l for l in L[b + 1:e] if l]
    top = [l for l in items if l.startswith(('theorem Ss ', 'theorem Ns '))]
    tubes = [l for l in items if l.startswith(('abbrev S.D', 'abbrev N.D', 'theorem S.z', 'theorem N.z'))]      # the pieces of a cut start tube stand in the head
    groups, n = [[]], 0
    for l in items:
        if l in top or l in tubes:
            continue
        if n > size * 1e6 and (l.startswith('def ') or '.ix' in l.split(' ', 2)[1]):
            groups.append([])
            n = 0
        groups[-1].append(l)
        n += len(l)

    def module_text(imp, body, note): return '\n'.join(imp + [''] + opt + ['', doc.replace('-/', note + ' -/'), '', ns, '', OPEN, '', 'noncomputable section', ''] + body + ['', 'end', '', 'end ' + ns.split(' ')[1], ''])
    q = 'Q2SM.PT.%s.' % line
    R = {q + 'h': module_text(imports, [l for l in L[nc + 1:b + 1] if l] + tubes, '(head)')}
    for i, g in enumerate(groups):
        R[q + 'p%d' % (i + 1)] = module_text(['import %sh' % q], g, '(part %d of %d)' % (i + 1, len(groups)))
    R[module] = '\n'.join(['import %sp%d' % (q, i + 1) for i in range(len(groups))] + [''] + opt + ['', doc, '', ns, '', OPEN, '', 'noncomputable section', ''] + top + [''] + L[e:])
    return R


# ---------------------------------------------------------------- the line itself

def side(v):
    """the 66 numbers of a line (box and six letters, times 2^64) -> the 72 numbers that the search reads (times 2^80, slopes divided by the half widths, radii a little larger)"""
    p, h, l = v[0:3], v[3:6], [v[6 + 10 * j:16 + 10 * j] for j in range(6)]
    o = [x << 16 for x in p + h] + [x[0] << 16 for x in l] + [x[4] << 16 for x in l] + [x[8] * 65536 + 8 for x in l] + [x[9] * 65536 + 8 for x in l]
    o += [x[k + t] * ONE // h[t] for k in (1, 5) for x in l for t in range(3)]
    return o + [(a - b) << 16 for a, b in zip(p, h)] + [(a + b) << 16 for a, b in zip(p, h)]


def wider(v):
    """what closer() needs of a wider line, given by its 66 numbers"""
    return dict(numbers=v, L=record(v), tube=side(v)[:30])


def record(v): return '⟨%s, %s⟩' % (', '.join(num(x) for x in v[:6]), ', '.join('⟨%s⟩' % ', '.join(num(x) for x in v[6 + 10 * j:16 + 10 * j]) for j in range(6)))


def data_module(line, kind, cls, v):
    """the module that holds the numbers of a line (kind D, or DT: letters with the cube root)"""
    note = ('one line of the finer set, chart sml from sigma = 0, class %d (pmQ2cells1 sml_txt.py; INPUT 3, hD)' if kind == 'D' else
            'one line of the finer set in the letters with the cube root of d25 / sigma (Q2SM.GSetT), chart sml from sigma = 0, class %d (pmQ2cells1 mk_DT.py, 2026-12-24; INPUT 3, hD)') % cls
    n = 'Q2SM.%s.%s' % (kind, line)
    return 'import Q2SM.SetD\n\nset_option autoImplicit false\n\n/-! # %s -/\n\nnamespace %s\n\ndef L : Q2SM.Ln := %s\n\nend %s\n' % (note, n, record(v), n)


# ---------------------------------------------------------------- form W: the same line in the letters with another cube root

def times(a, b): return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]
def plus(*a): return sum(x[0] for x in a), sum(x[1] for x in a)
def scaled(k, a): return k * a[0], k * a[1]
def size_down(a): return math.isqrt(a[0] ** 2 + a[1] ** 2)


def size_up(a):
    n = a[0] ** 2 + a[1] ** 2
    r = math.isqrt(n)
    return r if r * r == n else r + 1


def inclusion(v, new):
    """v = the 66 numbers of the line; new = [U, Q, K, W as 8 numbers each, three radii, three surpluses, three numbers of cells]: the texts of the new line and of the check that it holds the old one, over a grid of cells"""
    letter = [[(v[6 + 10 * j + t], v[10 + 10 * j + t]) for t in range(4)] for j in range(6)]
    rr, ri = [v[14 + 10 * j] for j in range(6)], [v[15 + 10 * j] for j in range(6)]
    U, Q, K, W = ([(new[8 * k + t], new[8 * k + 4 + t]) for t in range(4)] for k in range(4))
    radii, more, grid = new[32:35], new[35:38], new[38:41]
    D = max(grid)
    N = (1 << 64) * D

    def cell(l, c, h): return [tuple(D * l[0][e] + sum(l[i + 1][e] * c[i] for i in range(3)) for e in (0, 1))] + [tuple(l[i + 1][e] * h[i] for e in (0, 1)) for i in range(3)]

    def cube(F, U, r):
        m0, u, uu = size_down(U[0]), [size_up(x) for x in U], times(U[0], U[0])
        n0 = size_up(plus(scaled(2, times(uu, U[0])), scaled(3, times(U[0], plus(*(times(x, x) for x in U[1:])))), scaled(-2 * N * N, F[0])))
        n = [size_up(plus(scaled(3, times(uu, U[i])), scaled(-N * N, F[i]))) for i in (1, 2, 3)]
        S = u[1] + u[2] + u[3]
        d = up(n0 + 2 * sum(n) + 3 * u[0] * (u[1] ** 2 + u[2] ** 2 + u[3] ** 2) + 12 * u[0] * (u[1] * u[2] + u[1] * u[3] + u[2] * u[3]) + 2 * S ** 3 + 2 * N * N * r, 2)
        m = m0 - S
        e0 = up(2 * d, 5 * m * m)
        return [m0] + u + [n0] + n + [d, e0], up(d, 3 * m * m - 3 * e0 * m - e0 * e0)

    def quotient(X, F, q, rx, rf):
        m0, f, s = size_down(F[0]), [size_up(x) for x in F[1:]], [size_up(x) for x in q]
        n = [size_up(plus(scaled(N, X[0]), scaled(-1, times(q[0], F[0]))))] + [size_up(plus(scaled(N, X[i]), scaled(-1, plus(times(q[0], F[i]), times(q[i], F[0]))))) for i in (1, 2, 3)]
        return [m0] + f + s + n, up(N * rx + sum(n) + sum(s[1:]) * sum(f) + sum(s) * rf, m0 - sum(f) - rf)
    r = [size_up((rr[j], ri[j])) for j in (2, 4, 5)]
    cells = []
    for i in range(grid[0]):
        for j in range(grid[1]):
            for k in range(grid[2]):
                h = [D // g for g in grid]
                c = [h[t] * (2 * x + 1 - grid[t]) for t, x in enumerate((i, j, k))]
                F, U_, W_ = cell(letter[2], c, h), cell(U, c, h), cell(W, c, h)
                a, e = cube(F, U_, D * r[0])
                b, e4 = quotient(cell(letter[4], c, h), F, cell(Q, c, h), D * r[1], D * r[0])
                w, ew = quotient(cell(letter[5], c, h), U_, W_, D * r[2], e)
                x, e5 = quotient(W_, U_, cell(K, c, h), ew, e)
                cells.append('⟨%d, [%s], %d, [%s], %d, [%s], %d, [%s]⟩' % (e, ', '.join(map(str, a)), e4, ', '.join(map(str, b)), ew, ', '.join(map(str, w)), e5, ', '.join(map(str, x))))

    def flat(l, a, b): return [x[0] for x in l] + [x[1] for x in l] + [a, b]
    def show(l, a): return '⟨%s⟩' % ', '.join(num(x) for x in flat(l, a, a))
    line = v[:6] + flat(letter[0], rr[0] + more[0], ri[0] + more[0]) + flat(letter[1], rr[1] + more[1], ri[1] + more[1]) + flat(U, radii[0], radii[0]) + flat(letter[3], rr[3] + more[2], ri[3] + more[2]) + flat(Q, radii[1], radii[1]) + flat(K, radii[2], radii[2])
    return dict(numbers=line, L=record(line), new='%s %s %s %d %d %d' % (show(U, radii[0]), show(Q, radii[1]), show(K, radii[2]), *more),
                proof='%s %d %d %d %d %d %d %d [%s]' % (show(W, 0), *r, D, *grid, ',\n  '.join(cells)))
