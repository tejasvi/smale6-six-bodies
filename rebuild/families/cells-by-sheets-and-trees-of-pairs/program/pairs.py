"""pairs.py: the files of leaves of a tree of pairs (modules D000, D001, ..) out of their table.

One file holds up to 400 leaves, one leaf 521 whole numbers (see pair_leaf.py). Kept of a leaf: the step from the box of the
leaf before, the last digits of the zero (Newton's method, started from the leaf before or from rough values of two of its
seven numbers and five signs, gives all others), the two radii, the scales where they are not simply the absolute values of
the zero, and a list of numbers to be corrected. The list is empty for most leaves; it is needed where a zero is its own
mirror image, because there some parts are only rounding noise and the text has cut them at 2^-80."""
import pair_leaf
from sheets import size
from zeros import SC, BL, FINE, before, by_signs, i80, newton, order, start, two, zero_ints

HEAD = ['import HpG354T.PairPackV2', '', 'set_option maxHeartbeats 0', 'set_option maxRecDepth 100000', '']


def text(name, hexs, signs, radius):
    m = len(hexs); ea = ' '.join('1' if e == 1 else '(-1)' for e in signs)
    out = HEAD + ['namespace %s' % name, 'open HpG354L.PackV1 HpG354L.PackV3 HpG354T.PairPackV1 HpG354T.PairPackV2', '', 'noncomputable def D : List Nat := [%s]\n' % ', '.join('0x' + h for h in hexs)]
    out += ['theorem c%d : leafOkK %s %d (nthD D %d) = true := by decide +kernel' % (k, ea, radius, k) for k in range(m)]
    pr = 'all_drop_ge D %d (leafOk %s %d) (by decide)' % (m, ea, radius)
    for k in range(m - 1, -1, -1): pr = 'all_stepL c%d (%s)' % (k, pr)
    return '\n'.join(out + ['', 'theorem ok : D.all (leafOk %s %d) = true := all_of_drop_zero (%s)\n' % (ea, radius, pr), 'end %s' % name]) + '\n'


def own_scales(z):                   # the scales that follow from the zero
    return [int(max(size(z[2 * k], z[2 * k + 1]), 0.1) * SC) for k in range(7)]


def decode(n, s, signs):             # number of leaves, streams -> the leaves, 521 whole numbers each
    R = []; box = []; rad = (0, 0)
    for i in range(n):
        j = before(i); pb = box[j] if j >= 0 else [0, 0, 0, 0]; f = [0] * 4; sw = {}
        for k in (1, 3): m0, s0 = two(pb[k]); m = m0 + s.i('box'); sw[k] = s0 + s.i('box'); f[k] = m << sw[k]
        for k in (0, 2): m = s.i('box'); e = s.i('box') + sw[k + 1]; f[k] = pb[k] + (m << e if e >= 0 else m >> -e)
        box.append(f); way = s.u('mode'); rough = ([s.i('raw') for _ in range(4)], s.u('sg')) if way > 1 else None
        if way: z = [s.i('z') for _ in range(14)]
        else:
            z = []
            for _ in range(14): m = s.i('raw'); z.append(m << s.u('raw'))
        rad = (rad[0] + s.i('r0'), rad[1] + s.i('r1')); sc = None
        if s.u('sf'):
            sc = []
            for _ in range(7): m = s.i('sc'); sc.append(m << s.u('sc'))
        kind = s.u('kind'); fix = []; c = 0
        for _ in range(s.u('fix')): c += s.u('fix'); fix.append((c, s.i('fix')))
        R.append((way, rough, z, rad, sc, kind, fix))
    B = [[x * 2.0 ** -80 for x in f] for f in box]; P = [None] * n; out = [None] * n
    for i in order(n):
        way, rough, z, rad, sc, kind, fix = R[i]; b = B[i]
        if way:
            q = start(P[before(i)], B[before(i)], b) if way == 1 else by_signs([x * 2.0 ** -FINE[way] for x in rough[0]], rough[1], b[0], b[2])
            z = zero_ints([i80(x) for p in newton(q, b[0], b[2]) for x in p], z)
        z = [v / SC for v in z]; f = pair_leaf.leaf(z, signs, box[i], kind, rad[0], rad[1], sc or own_scales(z))
        for p, v in fix: f[p] += v
        out[i] = f; P[i] = [[(float(f[4 + 21 * k + 2 * m]) * 2.0 ** -80, float(f[5 + 21 * k + 2 * m]) * 2.0 ** -80) for m in range(10)] for k in range(7)]
    return out
