"""pairs.py: the files of leaves of a tree of pairs (modules D000, D001, ..) out of their table.

One file holds one or several lists of up to 400 leaves, one leaf 521 whole numbers (see pair_leaf.py); a leaf in which the two zeros cross has 29 more, which are kept as they are. Kept of a leaf: the step from the box of the leaf before, the last digits of the zero (Newton's
method, started from the leaf before or from rough values of two of its seven numbers and five signs, gives all others), the two radii, the seven scales where they are neither the
absolute values of the zero nor scales that stood in the file before, and a list of numbers to be corrected, empty for nearly all leaves.
Two parts of the zero (the imaginary parts of the first two unknowns) are so small in most of these trees that the text, in units of 2^-80, has cut their last bits. A few numbers of the
inverse hang on these bits; the table keeps them (stream hid), and then nothing has to be corrected."""
import pair_leaf
from polynomials import size
from zeros import SC, FINE, before, by_signs, i80, newton, order, start, two, zero_ints

STREAMS = ['box', 'mode', 'raw', 'sg', 'z', 'r0', 'r1', 'sf', 'sc', 'kind', 'hid', 'fix', 'more']


def block(name, hexs, signs, radius, cross):
    """one namespace: the leaves as packed numbers, a theorem for each, and the theorem ok for all of them; cross: the form for lists in which the two zeros may cross in a leaf"""
    m = len(hexs); a = '%s %d' % (' '.join('1' if e == 1 else '(-1)' for e in signs), radius); x = 'X' if cross else ''; f = '(leafOk%s %s)' % (x, a)
    o = ['namespace %s' % name, 'open HpG354L.PackV1 HpG354L.PackV3 HpG354T.PairPackV1 HpG354T.PairPackV2' + (' FJCROSS.PairPackXV1' if cross else ''), '', 'noncomputable def D : List Nat := [%s]\n' % ', '.join('0x' + h for h in hexs)]
    o += ['theorem c%d : leafOkK%s %s (nthD D %d) = true := by decide +kernel' % (k, x, a, k) for k in range(m)]; p = 'all_drop_ge D %d %s (by decide)' % (m, f)
    for k in range(m - 1, -1, -1): p = 'all_stepL%s c%d (%s)' % (x, k, p)
    return '\n'.join(o + ['', 'theorem ok : D.all %s = true := all_of_drop_zero%s (%s)\n' % (f, x, p), 'end %s' % name]) + '\n'


def text(module, blocks):            # blocks: list of (name, packed numbers, signs, radius, cross); a file that was put together out of others has their names and a blank line at its end
    return '\n'.join(['import HpG354T.PairPackV2'] + ['import FJCROSS.PairPackXV1'] * any(b[4] for b in blocks) + ['', 'set_option maxHeartbeats 0', 'set_option maxRecDepth 100000', '']) + '\n' + '\n'.join(block(*b) for b in blocks) + '\n' * any(b[0] != module for b in blocks)


def own_scales(z):                   # the scales that follow from the zero
    return [int(max(size(z[2 * k], z[2 * k + 1]), 0.1) * SC) for k in range(7)]


def cut(k): return min(26, max(0, 53 - abs(k).bit_length()))       # number of bits that a double of the size k / 2^80 has below 2^-80


def zero(z, hid):                    # 14 whole numbers and the cut bits of the parts 1 and 3 -> 14 doubles
    o = [v / SC for v in z]
    for c, h in zip((1, 3), hid): b = cut(z[c]); o[c] = ((z[c] << b) + h) / (SC << b)
    return o


def decode(n, s, signs, sky, cross=False):      # number of leaves, streams, five signs, kind of the matrix routines -> the leaves, 521 whole numbers each, and what follows them in a leaf where the zeros cross (kept as it is)
    R = []; box = []; rad = (0, 0); old = []
    for i in range(n):
        j = before(i); pb = box[j] if j >= 0 else [0, 0, 0, 0]; f = [0] * 4; sw = {}
        for k in (1, 3): m0, s0 = two(pb[k]); m = m0 + s.i('box'); sw[k] = s0 + s.i('box'); f[k] = m << sw[k]
        for k in (0, 2): m = s.i('box'); e = s.i('box') + sw[k + 1]; f[k] = pb[k] + (m << e if e >= 0 else m >> -e)
        box.append(f); way = s.u('mode'); rough = ([s.i('raw') for _ in range(4)], s.u('sg')) if way > 1 else None
        if way: z = [s.i('z') for _ in range(14)]
        else:
            z = []
            for _ in range(14): m = s.i('raw'); z.append(m << s.u('raw'))
        rad = (rad[0] + s.i('r0'), rad[1] + s.i('r1')); sf = s.u('sf'); sc = None      # scales: 0 those of the zero, 1 new ones, 2, 3, .. the last ones, those before them, ..
        if sf == 1:
            sc = []
            for _ in range(7): m = s.i('sc'); sc.append(m << s.u('sc'))
            old.insert(0, sc)
        elif sf: sc = old.pop(sf - 2); old.insert(0, sc)
        kind = s.u('kind'); hid = (s.i('hid'), s.i('hid')) if kind & 2 else (0, 0); fix = []; c = 0
        for _ in range(s.u('fix')): c += s.u('fix'); fix.append((c, s.i('fix')))
        R.append((way, rough, z, rad, sc, kind & 1, hid, fix, [s.i('more') for _ in range(s.u('more'))] if cross else []))
    B = [[x * 2.0 ** -80 for x in f] for f in box]; P = [None] * n; out = [None] * n
    for i in order(n):
        way, rough, z, rad, sc, kind, hid, fix, more = R[i]; b = B[i]
        if way:
            q = start(P[before(i)], B[before(i)], b) if way == 1 else by_signs([x * 2.0 ** -FINE[way] for x in rough[0]], rough[1], b[0], b[2])
            z = zero_ints([i80(x) for p in newton(q, b[0], b[2]) for x in p], z)
        f = pair_leaf.leaf(zero(z, hid), signs, box[i], kind, rad[0], rad[1], sc or own_scales([v / SC for v in z]), sky)
        for p, v in fix: f[p] += v
        out[i] = f + more; P[i] = [[(float(f[4 + 21 * k + 2 * m]) * 2.0 ** -80, float(f[5 + 21 * k + 2 * m]) * 2.0 ** -80) for m in range(10)] for k in range(7)]
    return out
