"""Writes the Lean texts of the cover trees on rectangles, fourth part (the older test, whole numbers in units of 2^-36).

    python3 -I -B write_text.py MODULE OUT               -> OUT/<path of the module>.lean
    python3 -I -B write_text.py all OUT [PART PARTS]     -> every text, or one of PARTS equal shares (PART from 0 to PARTS - 1)
    python3 -I -B write_text.py --sums PART PARTS        -> nothing is written; module TAB SHA-256 of the texts of that share
    python3 -I -B write_text.py --list                   -> the names of all modules

A file holds the certificate of one box in (x2, x3): ten trees, for the four cones dp7, t8b, t8a, e5 trees of cuts alone, for e1 and e2 trees with three roots
of a cubic at every leaf, for the cone e3 four trees (two signs) with five roots of a quintic at every leaf.  A root is given as a linear function of the
two parameters: its value in the middle of the box and its two slopes times the half widths, rounded to multiples of 2^-36.  data/boxes.tsv.xz has the boxes,
the shapes of the trees (L a leaf, X and T a cut in the middle of x2 or x3) and the few places where the published number was rounded the other way.
Every text is held against the first 8 digits of its SHA-256; if one differs, a line says so and the exit code is 3."""
import hashlib
import json
import lzma
import math
import os
import re
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import plain_numbers as P  # noqa: E402

DATA = os.path.join(os.path.dirname(HERE), 'data')
ONE = 1 << 36
FLAT = ['dp7', 't8b', 't8a', 'e5']            # trees without numbers, at most 16 leaves in one definition
CUBIC = ['e1', 'e2']                          # at most 8
QUINTIC = ['pp', 'pm', 'mp', 'mm']            # at most 10; the two signs
SIGN = dict(p=1, m=-1)
ORDER = FLAT + CUBIC + QUINTIC
TEST = dict(dp7='checkDP7Tree', t8b='checkT8BTree', t8a='checkT8ATree', e5='checkE5Tree', e1='checkE1Tree', e2='checkE2Tree')


# ---------------------------------------------------------------- linear functions with an error, in whole numbers: value, slopes, error
def up(a, b):
    return -(-a // b)


def root_up(n):
    s = math.isqrt(n)
    return s if s * s == n else s + 1


def size_up(r, i):
    return root_up(r * r + i * i)


def spread(a):
    return size_up(a[2], a[3]) + size_up(a[4], a[5]) + a[6]


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x - y for x, y in zip(a[:6], b[:6])) + (a[6] + b[6],)


def neg(a):
    return tuple(-x for x in a[:6]) + (a[6],)


def double(a):
    return tuple(2 * x for x in a)


def times_i(a):
    return -a[1], a[0], -a[3], a[2], -a[5], a[4], a[6]


def mul(a, b):
    ar, ai, axr, axi, ayr, ayi, ae = a
    br, bi, bxr, bxi, byr, byi, be = b
    return ((ar * br - ai * bi) // ONE, (ar * bi + ai * br) // ONE,
            (ar * bxr - ai * bxi + axr * br - axi * bi) // ONE, (ar * bxi + ai * bxr + axr * bi + axi * br) // ONE,
            (ar * byr - ai * byi + ayr * br - ayi * bi) // ONE, (ar * byi + ai * byr + ayr * bi + ayi * br) // ONE,
            up(spread(a) * spread(b) + size_up(ar, ai) * be + size_up(br, bi) * ae, ONE) + 6)


def inverse(a):
    ar, ai, axr, axi, ayr, ayi, ae = a
    r, n = spread(a), ar * ar + ai * ai
    low, q, sr, si, m = math.isqrt(n), ONE * ONE, ar * ar - ai * ai, 2 * ar * ai, n * n
    assert r < low
    return (ar * q // n, -ai * q // n, -(axr * sr + axi * si) * q // m, -(axi * sr - axr * si) * q // m, -(ayr * sr + ayi * si) * q // m,
            -(ayi * sr - ayr * si) * q // m, up(ae * q, n) + up(r * r * q, n * (low - r)) + 6)


def square_root(a):
    ar, ai, axr, axi, ayr, ayi, ae = a
    r, low = spread(a), math.isqrt(ar * ar + ai * ai)
    if ar >= 0:
        wr = math.isqrt((low + ar) * ONE // 2)
        wi = (2 * ai * ONE + 2 * wr) // (4 * wr)
    else:
        h = math.isqrt((low - ar) * ONE // 2)
        wi = h if ai >= 0 else -h
        wr = (2 * abs(ai) * ONE + 2 * h) // (4 * h)
    dr, di = wr * wr - wi * wi - ar * ONE, 2 * wr * wi - ai * ONE
    d, n = up(root_up(dr * dr + di * di), ONE), wr * wr + wi * wi
    m = math.isqrt(n)
    rho = m - math.isqrt(m * m - (r + d) * ONE) + 1
    return (wr, wi, (axr * wr + axi * wi) * ONE // (2 * n), (axi * wr - axr * wi) * ONE // (2 * n), (ayr * wr + ayi * wi) * ONE // (2 * n),
            (ayi * wr - ayr * wi) * ONE // (2 * n), up((ae + d + up(rho * rho, ONE)) * ONE, 2 * m) + 4)


def quintic(x2l, x2h, x3l, x3h, s2, s3):
    """the coefficients of z^5, z^3, z^2 and 1, as linear functions of the parameters"""
    one, i = (ONE, 0, 0, 0, 0, 0, 0), (0, ONE, 0, 0, 0, 0, 0)
    c2, c3 = (x2l + x2h) // 2, (x3l + x3h) // 2
    x2, x3 = (c2, 0, x2h - c2, 0, 0, 0, 0), (c3, 0, 0, 0, x3h - c3, 0, 0)
    r2, r3 = (square_root(mul(sub(x, i), inverse(add(x, i)))) for x in (x2, x3))
    r2, r3 = r2 if s2 > 0 else neg(r2), r3 if s3 > 0 else neg(r3)
    k2, k3 = mul(mul(r2, r2), r2), mul(mul(r3, r3), r3)
    return (mul(mul(sub(x3, i), sub(x3, i)), add(one, r3)),
            add(sub(sub(one, k3), mul(mul(x2, x2), add(one, k3))), double(times_i(x2))),
            add(sub(sub(one, k2), mul(mul(x3, x3), add(one, k2))), double(times_i(x3))),
            mul(mul(sub(x2, i), sub(x2, i)), add(one, r2)))


# ---------------------------------------------------------------- the roots at a leaf, in double precision, then rounded
def rounded(z, zx, zy):
    return [round(v * ONE) for w in (z, zx, zy) for v in (w.real, w.imag)] + [0]


def cubic_root(c, a, b):
    """the root of w^3 + 3 c w^2 - 3 w - c between a and b as a double: halving, then Newton, in whole numbers of 2^-90"""
    u = 1 << 90
    c = int(Fr(c) * u)

    def value(w):
        return ((w * w // u) * w + 3 * (c * w // u) * w) // u - 3 * w - c
    a, b = a * u, b * u
    down = value(a) > 0
    for _ in range(60):
        m = (a + b) // 2
        if (value(m) > 0) == down:
            a = m
        else:
            b = m
    w = (a + b) // 2
    for _ in range(4):
        w -= value(w) * u // (3 * w * w // u + 6 * (c * w // u) - 3 * u)
    return float(Fr(w, u))


def three_roots(low, high, second):
    """second: the parameter is x2 (cone e2), else x3 (cone e1); the root of largest size first"""
    m = (low + high) // 2
    c, r, out = m / ONE, (high - m) / ONE, []
    bound = 4 + 3 * math.ceil(c)
    for w in sorted((cubic_root(c, -bound, -1), cubic_root(c, -1, 0), cubic_root(c, 0, 2)), key=lambda w: -abs(w)):
        d = -(3 * (w * w) - 1.0) / (3 * (w * w) + 6 * c * w - 3.0) * r
        out.append(rounded(complex(w), complex(d) if second else 0j, 0j if second else complex(d)))
    return out


def power(z, n):
    r, p = 1 + 0j, z
    if n == 2:
        return z * z
    if n == 3:
        return z * (z * z)
    while True:
        if n & 1:
            r = r * p
        n >>= 1
        if not n:
            return r
        p = p * p


def five_roots(x2l, x2h, x3l, x3h, s2, s3):
    c = [[complex(a[2 * k] / ONE, a[2 * k + 1] / ONE) for k in range(3)] for a in quintic(x2l, x2h, x3l, x3h, s2, s3)]
    p5, p3, p2, p0 = c
    out = []
    for z in P.roots([p5[0], 0j, p3[0], p2[0], 0j, p0[0]]):
        z2, z3, z4, z5 = (power(z, n) for n in (2, 3, 4, 5))
        d = 5 * p5[0] * z4 + 3 * p3[0] * z2 + 2 * p2[0] * z
        s = [-(p5[k] * z5 + p3[k] * z3 + p2[k] * z2 + p0[k]) for k in (1, 2)]
        out.append(rounded(z, P.over(s[0], d), P.over(s[1], d)))
    return out


# ---------------------------------------------------------------- the text of a certificate
def num(v):
    return '(%d)' % v if v < 0 else '%d' % v


def rat(v):
    return '(%d : Rat)' % v if v.denominator == 1 else '((%d : Rat) / %d)' % (v.numerator, v.denominator)


def tree_of(shape):
    """nested: L, or (cut, left, right, number of leaves)"""
    s = iter(shape)

    def rec():
        k = next(s)
        if k == 'L':
            return ('L', None, None, 1)
        a, b = rec(), rec()
        return k, a, b, a[3] + b[3]
    return rec()


def certificate(tag, box, shapes, radii, mended, parts):
    """box: four fractions; radii: of the four quintics, in halves; mended: number of the root (in the order of the text), which of its six numbers, +1 or -1;
    parts: every tree in definitions of its own with a theorem each, or all of them in one definition"""
    x = [v.numerator * ONE // v.denominator if k % 2 == 0 else up(v.numerator * ONE, v.denominator) for k, v in enumerate(box)]
    circle = [up((3 * v.numerator + 3 * v.denominator) * ONE, v.denominator) for v in (box[3], box[1])]
    lines, trees, proofs, count, mend = [], {}, {}, [0], {}
    for n, k, d in mended:
        mend.setdefault(n, []).append((k, d))

    def roots(cone, b):
        z = three_roots(*(b[2:] if cone == 'e1' else b[:2]), cone == 'e2') if cone in CUBIC else five_roots(*b, SIGN[cone[0]], SIGN[cone[1]])
        for a in z:
            for k, d in mend.get(count[0], ()):
                a[k] += d
            count[0] += 1
        return ' '.join('(CAff2.mk %s)' % ' '.join(num(v) for v in a) for a in z)

    def written(cone, kind, n, b):
        if n[0] == 'L':
            return 'BoxTree.leaf' if cone in FLAT else '(%s.leaf %s)' % (kind, roots(cone, b))
        l, r = halves(n[0], b)
        return '(%s.split%s %s %s)' % (kind, 'X2' if n[0] == 'X' else 'X3', written(cone, kind, n[1], l), written(cone, kind, n[2], r))

    def halves(cut, b):
        i = 0 if cut == 'X' else 2
        m = (b[i] + b[i + 1]) // 2
        return b[:i + 1] + [m] + b[i + 2:], b[:i] + [m] + b[i + 1:]

    def share(cone, kind, limit, test, n, b, no):
        if n[3] <= limit:
            name = '%s_%s_s%d' % (tag, cone, no[0])
            no[0] += 1
            lines.append('private def %s : %s := %s' % (name, kind, written(cone, kind, n, b)))
            lines.append('private theorem %s_ok : %s %d %d %d %d %s = true := by decide +kernel' % ((name, test) + tuple(b) + (name,)))
            return name, name + '_ok'
        l, r = halves(n[0], b)
        (a, p), (c, q) = share(cone, kind, limit, test, n[1], l, no), share(cone, kind, limit, test, n[2], r, no)
        s = 'split' + ('X2' if n[0] == 'X' else 'X3')
        return '(%s.%s %s %s)' % (kind, s, a, c), '(%s_%s %s %s)' % (TEST.get(cone, 'checkE3Tree'), s, p, q)
    big = dict(zip(QUINTIC, (r * ONE // 2 for r in radii)))
    b, c = 'box_' + tag, 'cert_' + tag
    head = 'def %s : CellBox := CellBox.mk %s' % (b, ' '.join(rat(v) for v in box))
    first = 'theorem %s_ok : boxOK %s = true := by decide +kernel' % (b, b)
    if not parts:
        t = ['    (%s)' % written(k, 'BoxTree' if k in FLAT else 'W3Tree' if k in CUBIC else 'E3Tree', tree_of(shapes[k]), x) for k in ORDER]
        return '\n'.join([head, '', 'def %s : CertData :=' % c, '  CertData.mk %d %d %d %d' % tuple(x)] + t[:4] + ['    %d %d' % tuple(circle)] + t[4:6] + [
            '    ' + ' '.join('%d' % big[k] for k in QUINTIC)] + t[6:] + ['', first, 'theorem %s_ok : certsOK %s %s = true := by decide +kernel' % (c, b, c)])
    for k in ORDER:
        if k in FLAT:
            kind, limit, test = 'BoxTree', 16, TEST[k]
        elif k in CUBIC:
            kind, limit, test = 'W3Tree', 8, '%s %d' % (TEST[k], circle[CUBIC.index(k)])
        else:
            kind, limit, test = 'E3Tree', 10, 'checkE3Tree %s %s %d' % (num(SIGN[k[0]]), num(SIGN[k[1]]), big[k])
        trees[k], proofs[k] = share(k, kind, limit, test, tree_of(shapes[k]), x, [0])
    lines += [head,
              'def %s : CertData := CertData.mk %d %d %d %d %s %d %d %s %s %s' % ((c,) + tuple(x) + (
                  ' '.join(trees[k] for k in FLAT), circle[0], circle[1], ' '.join(trees[k] for k in CUBIC), ' '.join('%d' % big[k] for k in QUINTIC),
                  ' '.join(trees[k] for k in QUINTIC))),
              first,
              'private theorem hdr_%s_ok : (intDivLeRat %s.x2l %s.x2lo && ratLeIntDiv %s.x2hi %s.x2h && intDivLeRat %s.x3l %s.x3lo && ratLeIntDiv %s.x3hi %s.x3h && '
              'cubicRadOk %s.x3hi %s.rE1 && cubicRadOk %s.x2hi %s.rE2) = true := by decide +kernel' % (tag, c, b, b, c, c, b, b, c, b, c, b, c),
              'theorem %s_ok : certsOK %s %s = true := certsOK_of_parts hdr_%s_ok %s' % (c, b, c, tag, ' '.join(proofs[k] for k in ORDER))]
    return '\n'.join(lines)


def marks(tag, node, box, shapes):
    big = [v * 2 ** 80 for v in box]
    r = {'TAG': tag, 'NODE': node, 'BOX': '[%s, %s] x [%s, %s]' % tuple(box), 'RAT': ' '.join(rat(v) for v in box),
         'LEAVES': '%d' % sum(shapes[k].count('L') for k in ORDER)}
    if all(v.denominator == 1 for v in big):
        r['LIMITS'] = 'xLo := %d, xHi := %d, yLo := %d, yHi := %d' % tuple(big)
    return r


def text(frame, tag, node, box, shapes, radii, mended):
    r = marks(tag, node, box, shapes)
    k = 'PARTS' if '@PARTS@' in frame else 'WHOLE'
    r[k] = certificate(tag, box, shapes, radii, mended, k == 'PARTS')
    return re.sub('@([A-Z]+)@', lambda x: r[x.group(1)], frame)


# ---------------------------------------------------------------- tables
def table(name):
    with lzma.open(os.path.join(DATA, name), 'rt', encoding='utf-8', newline='\n') as f:
        for l in f:
            if l[0] != '#':
                yield l.rstrip('\n').split('\t')


def frames():
    with lzma.open(os.path.join(DATA, 'frames.xz'), 'rt', encoding='utf-8', newline='') as f:
        return json.load(f)


def line_of(a):
    """module, frame, tag, node, box, shapes, radii, mended, sum"""
    s = a[8].split(' ')
    return a[0], int(a[1]), a[2], a[3], tuple(Fr(v) for v in a[4:8]), dict(zip(ORDER, s * 10 if len(s) == 1 else s)), [int(v) for v in a[9].split(' ')], [
        tuple(int(w) for w in v.split(':')) for v in a[10].split(' ')] if a[10] else [], a[11]


def sha(t):
    return hashlib.sha256(t.encode()).hexdigest()


def main(a):
    if a == ['--list']:
        for l in table('boxes.tsv.xz'):
            print(l[0])
        return 0
    f, n, bad, sums = frames(), 0, 0, a[0] == '--sums'
    part = (int(a[1]), int(a[2])) if sums else (int(a[2]), int(a[3])) if a[0] == 'all' and len(a) > 2 else (0, 1)
    for i, l in enumerate(table('boxes.tsv.xz')):
        if i % part[1] != part[0] or not (sums or a[0] in ('all', l[0])):
            continue
        m, frame, tag, node, box, shapes, radii, mended, s = line_of(l)
        t = text(f[frame], tag, node, box, shapes, radii, mended)
        n += 1
        if sums:
            print(m, sha(t), sep='\t', flush=True)
            continue
        path = os.path.join(a[1], *m.split('.')) + '.lean'
        os.makedirs(os.path.dirname(path), exist_ok=True)
        aside = '%s.part%d' % (path, os.getpid())          # under a name of its own first, then renamed in one step
        with open(aside, 'w', encoding='utf-8', newline='\n') as g:
            g.write(t)
        os.replace(aside, path)
        if sha(t)[:8] != s:
            bad += 1
            print('other last digits than the published text: ' + m, file=sys.stderr)
    if n == 0:
        sys.exit('no such module')
    return 3 if bad else 0


if __name__ == '__main__':
    if len(sys.argv) not in (2, 3, 4, 5) or sys.argv[1:] == ['--help'] or (len(sys.argv) == 2 and sys.argv[1] != '--list'):
        sys.exit(__doc__)
    sys.exit(main(sys.argv[1:]))
