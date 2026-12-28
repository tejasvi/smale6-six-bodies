#!/usr/bin/env python3
# leaves.py: the files with the leaves of a cell (M<k>).  A leaf is a box with a record; everything in the text follows from the path of the box in its tree, the number of the family and a few corrections.
import json
import math
import os
import re
import subprocess
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
PROG = json.load(open(os.path.join(HERE, 'families.json')))
_t = open(os.path.join(HERE, 'exp_table.txt')).read().split('\n')
TI, TJ = [[tuple(int(v) for v in e.split(',')) for e in _t[k].split()[1:]] for k in (0, 1)]
KS, BIAS = 1 << 32, 1 << 62
CODE = dict(inp=0, cst=1, add=2, sub=3, mul=4, neg=5, conj=6, inv=7, pow=8, csqrt=9)
CSLOT = 1417
zig = lambda v: 2 * v if v >= 0 else -2 * v - 1
unzig = lambda z: z // 2 if z % 2 == 0 else -(z // 2) - 1


# ---- the families of a cell
FAM = re.compile(r'C30P77R0\.r0fam([ABC])(\w*) ((?:\d+ )*)(\(-1\)|1) (\(-1\)|1) \{ (b0 .*?) \} \} \{ pp')


def families(text):
    """for every family: letter, m, register of the equation, steps, keys"""
    out = []
    for m in FAM.finditer(text):
        x, suffix, prm = m.group(1), m.group(2), [int(v) for v in m.group(3).split()]
        if not suffix and len(prm):                     # "r0famC 1 1": the first number is a sign, not a parameter
            prm = []
        more = PROG[x + suffix] if suffix[:1] == 'G' else None
        p = PROG[more['base'] if more else x + suffix]
        e = {'e1': int(m.group(4).strip('()')), 'e4': int(m.group(5).strip('()'))}
        br = [(a == 'true', b == 'true') for a, b in re.findall(r't := (\w+), ng := (\w+)', m.group(6) + ' }')]
        flag = lambda a, k: a if isinstance(a, bool) else a == 'true' if a in ('true', 'false') else br[int(a[1:])][k]
        c = dict(zip(('km', 'ka', 'ki', 'jv', 'kz'), prm))

        def power(a):
            if isinstance(a, int):
                return a
            if isinstance(a, str):
                return c[a]
            return (2 * c['km'] + 3 * c['ka'] + 2 * c['ki'] if a[0] == 'z' else c['kz']) - more['vp'] * c['jv']
        steps = []
        for o in p['steps'] + (more['steps'] if more else []):
            k, a = o[0], o[1:]
            if k == 'cst':
                steps.append([1, e.get(a[0], a[0]), a[1], power(a[2])])
            elif k == 'csqrt':
                steps.append([9, int(flag(a[0], 0)), a[1]])
            elif k == 'sop':
                steps.append([5, a[1]] if flag(a[0], 1) else [2, a[1], p['zero']])
            else:
                steps.append([CODE[k]] + list(a))
        out.append((x, p['m'], p['kF'], steps, [tuple(q) for q in p['keys']]))
    return out


def derivative(steps):
    """the program that runs the steps together with their derivative by the first input (registers 0-3 the inputs, 4-7 their derivatives)"""
    out, v, d = [], [0, 1, 2, 3], [4, 5, 6, 7]
    c = 8
    for o in steps:
        t, a = o[0], o[1:]
        if t == 1:
            b, x = [[1] + a, [1, 0, 0, 0]], 1
        elif t in (2, 3):
            b, x = [[t, v[a[0]], v[a[1]]], [t, d[a[0]], d[a[1]]]], 1
        elif t == 4:
            b, x = [[4, v[a[0]], v[a[1]]], [4, v[a[0]], d[a[1]]], [4, d[a[0]], v[a[1]]], [2, c + 1, c + 2]], 3
        elif t == 5:
            b, x = [[5, v[a[0]]], [5, d[a[0]]]], 1
        elif t == 6:
            b, x = [[6, v[a[0]]], [1, 0, 0, 0]], 1
        elif t == 7:
            b, x = [[7, v[a[0]]], [8, c, 2], [4, d[a[0]], c + 1], [5, c + 2]], 3
        elif t == 8:
            b, x = [[8, v[a[0]], a[1]], [8, v[a[0]], max(a[1] - 1, 0)], [1, a[1], 0, 0], [4, c + 2, c + 1], [4, c + 3, d[a[0]]]], 4
        else:
            b, x = [[9, a[0], v[a[1]]], [1, 2, 0, 0], [4, c + 1, c], [7, c + 2], [4, d[a[1]], c + 3]], 4
        out += b
        v.append(c)
        d.append(c + x)
        c += len(b)
    return out


def head(fams, hints):
    s = ['%d' % len(fams)]
    for _, m, kf, steps, keys in fams:
        st = steps if hints else steps[:max(m, max(r for _, r in keys) - 3)]
        ds = derivative(steps[:m]) if hints else []
        s.append('%d %d %d %d %d ' % (m, kf, len(st), len(keys), len(ds)) + ' '.join(' '.join(map(str, o)) for o in st + ds) + ' ' + ' '.join('%d %d' % k for k in keys))
    return '\n'.join(s) + '\n'


# ---- the three inputs of a leaf: middle and radius in units of 2^-32, outward
def _index(a, s):
    n = (64 * a) // 2 ** s
    return n // 64, n % 64


def exp_low(a, s):
    a = min(a, 16 * 2 ** s)
    i, j = _index(a, s)
    r = 64 * a - (64 * i + j) * 2 ** s
    if not (-24 <= i <= 16 and 0 <= r < 2 ** s):
        return Fraction(0)
    d = 64 * 2 ** s
    return Fraction(TI[i + 24][0] * TJ[j][0] * (2 * d * d + 2 * r * d + r * r), 2 ** 192 * (2 * d * d))


def exp_high(a, s):
    i, j = _index(a, s)
    r = 64 * a - (64 * i + j) * 2 ** s
    assert -24 <= i <= 16 and 0 <= r < 2 ** s
    d = 64 * 2 ** s
    return Fraction(TI[i + 24][1] * TJ[j][1] * (18 * d ** 3 + 18 * r * d ** 2 + 9 * r ** 2 * d + 4 * r ** 3), 2 ** 192 * (18 * d ** 3))


class Inputs:
    """m = first coordinate, exp(second / 2), exp(third)"""
    def __init__(self, off, sc):
        self.off, self.sc, self.known = off, sc, {}

    def end(self, axis, up, n):
        k = (axis, up, n)
        v = self.known.get(k)
        if v is None:
            if axis == 0:
                q = Fraction(max(n - self.off, 0), 2 ** self.sc)
            else:
                q = (exp_high if up else exp_low)(n - self.off, self.sc + 1 if axis == 1 else self.sc)
            v = self.known[k] = math.ceil(q * KS) if up else math.floor(q * KS)
        return v

    def of(self, box):
        out = []
        for a in range(3):
            lo, hi = self.end(a, 0, box[a]), self.end(a, 1, box[3 + a])
            c = (lo + hi) // 2
            r = max(c - lo, hi - c)
            if c - r < 0 <= lo:
                c = r = (hi + 1) // 2
            out += [c, r]
        return out


def half(box, k):
    a = k // 2
    s = box[a] + box[3 + a]
    assert s % 2 == 0
    b = list(box)
    b[a if k % 2 else 3 + a] = s // 2
    return b


def boxes(root, paths):
    """box of every path; the boxes on the way are kept from path to path"""
    way, old = [list(root)], ''
    for p in paths:
        n = len(os.path.commonprefix([p, old]))
        del way[n + 1:]
        for ch in p[n:]:
            way.append(half(way[-1], ord(ch) - 48))
        old = p
        yield way[-1]


# ---- packing of a block of leaves into two numbers
def pack_block(leaves):
    """leaves: (path, box, [[(key, four ends)]], family, number of the root box, the 23 numbers, the six inputs)"""
    n = len(leaves)
    pos, table, body, certs = 24 * n, [], [], []
    for path, box, rbs, fi, rbi, h, inp in leaves:
        v, w = len(path), 6
        for ch in path:
            v |= (ord(ch) - 48) << w
            w += 3
        for x in box:
            v |= x << w
            w += 96
        v |= len(rbs) << w
        w += 3
        for e in rbs:
            v |= len(e) << w
            w += 6
            for k, ends in e:
                v |= k << w
                w += 6
                for x in ends:
                    v |= zig(x) << w
                    w += 48
        table.append(pos)
        body.append((v, w))
        pos += w
        c, w = 1 | fi << 1 | rbi << 17, 25
        for x in h:
            c |= zig(x) << w
            w += 48
        for x in inp:
            c |= zig(x) << w
            w += 48
        certs.append(c)
    b = join_bits([(t, 24) for t in table] + body)
    return b, join_bits([(c, CSLOT) for c in certs])


def join_bits(parts):
    while len(parts) > 1:
        parts = [(parts[i][0] | parts[i + 1][0] << parts[i][1], parts[i][1] + parts[i + 1][1]) if i + 1 < len(parts) else parts[i] for i in range(0, len(parts), 2)]
    return parts[0][0]


def unpack_leaf(n):
    pl = n & 63
    path = ''.join(chr(48 + (n >> (6 + 3 * i) & 7)) for i in range(pl))
    s = 6 + 3 * pl
    box = [n >> (s + 96 * i) & ((1 << 96) - 1) for i in range(6)]
    s += 576
    nr = n >> s & 7
    s += 3
    rbs = []
    for _ in range(nr):
        nk = n >> s & 63
        s += 6
        e = []
        for _ in range(nk):
            e.append((n >> s & 63, tuple(unzig(n >> (s + 6 + 48 * i) & ((1 << 48) - 1)) for i in range(4))))
            s += 198
        rbs.append(e)
    return path, box, rbs, s


def unpack_cert(m):
    if not m & 1:
        return None
    v = [unzig(m >> (25 + 48 * i) & ((1 << 48) - 1)) for i in range(29)]
    return m >> 1 & 65535, m >> 17 & 255, v[:23], v[23:]


# ---- the text
def block_text(p, ti, ci, j0, b, c, n, tail, hints):
    """one block of leaves; hints = None (first form of the files) or one hexadecimal number a leaf (second form)"""
    a = '%sT%d' % (p, ti)
    s = ['noncomputable def %sB%d : Nat := 0x%x' % (a, ci, b), 'noncomputable def %sC%d : Nat := 0x%x' % (a, ci, c)]
    if hints is None:
        cert = ['(l77zCertI %sC%d %d)' % (a, ci, i) for i in range(n)]
        certs = 'l77zCertsI %sC%d 0 %d' % (a, ci, n)
    else:
        s += ['noncomputable def %sH%d_%d : Nat := 0x%s' % (a, ci, i, h) for i, h in enumerate(hints)]
        cert = ['(l77zCertHB %sC%d %sH%d_%d %d)' % (a, ci, a, ci, i, i) for i in range(n)]
        certs = '[' + ', '.join(x[1:-1] for x in cert) + ']'
    s.append('')
    s += ['theorem %sK%d : %sK (l77zLeafI %sB%d %d) %s = true := by decide +kernel' % (a, j0 + i, p, a, ci, i, cert[i]) for i in range(n)]
    s += ['', 'noncomputable def %sLs%d : List L77nLeaf := l77zLeavesI %sB%d 0 %d' % (a, ci, a, ci, n),
          'noncomputable def %sXs%d : List L77rCert := %s' % (a, ci, certs), '',
          'theorem %sChunk%d : l77rLeavesChkB %s %sLs%d %sXs%d = true :=' % (a, ci, tail, a, ci, a, ci),
          '  ' + ''.join('(l77z_cons %sK%d ' % (a, j0 + i) for i in range(n)) + '(l77z_nil _ _ _ _ _ _ _)' + ')' * n]
    return s
