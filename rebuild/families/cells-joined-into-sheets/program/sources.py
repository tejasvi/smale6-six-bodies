"""sources.py: the numbers of a cell out of the Lean texts that hold them, and the values of its centre at a point.
Two kinds of texts: PEGC.L<name> (numbers written out, cell C<i>) and ENDCOV1E.<..> (a list of packed cells, one whole number each)."""
import os
import re
from functools import lru_cache
from operator import mul

MON = {d: [(a, b, t - a - b) for t in range(d + 1) for a in range(t, -1, -1) for b in range(t - a, -1, -1)] for d in (6, 8)}
SUM6 = [sum(t) for t in MON[6]]


def text(root, mod):
    p = os.path.join(root, *mod.split('.')) + '.lean'
    if not os.path.exists(p):
        raise SystemExit('%s is missing: first write %s there (INPUTS.tsv says which folder gives it)' % (p, mod))
    with open(p, 'rb') as f:
        return f.read()


def signed(s, n):
    """n fields of 96 bits, the lowest first; the sign is the lowest bit"""
    b, r = s.to_bytes(12 * n, 'little'), []
    for k in range(0, 12 * n, 12):
        f = int.from_bytes(b[k:k + 12], 'little')
        r.append(-(f >> 1) if f & 1 else f >> 1)
    return r


def written_out(t, i):
    """cell C<i> of a text PEGC.L..: centre c and half widths h of the box, 22 polynomials (real parts, then imaginary parts), outer and inner radii, degree"""
    a = t.index(b'\nnamespace C%d\n' % i)
    e = t.index(b'\nnoncomputable def ySt ', a)
    part = lambda k: t[t.index(b'\nnoncomputable def ' + k + b' ', a, e):].split(b':=', 1)[1]
    line = lambda k: part(k).split(b'\n', 1)[0]
    rad, rin = ([int(v) for v in line(k).strip(b' []').split(b',')] for k in (b'radN', b'rinN'))
    p = [int(v) for v in re.findall(rb'\), \((-?\d+)\)\)', line(b'pcs'))]
    s = [int(v, 0) for q in re.findall(rb'\((?:nat_lit )?(0x[0-9a-f]+|\d+), (?:nat_lit )?(0x[0-9a-f]+|\d+)\)', t[t.index(b'\nnoncomputable def cenSt ', a, e):e]) for v in q]
    d = int(re.search(rb'\ntheorem ok : [^\n]*?\(monos (\d+)\)', t[e:t.index(b'\nend C%d\n' % i, e)]).group(1))
    assert len(p) == 6 and len(s) == 22, 'the text has another form'
    return tuple(p[0::2]), tuple(p[1::2]), [signed(v, len(MON[d])) for v in s[0::2] + s[1::2]], rad, rin, d


def packed(z):
    """one packed cell: 14 bytes with the widths of the fields, 22 outer and 22 inner radii, centre and half width of the three parameters, 22 polynomials of degree 6"""
    b = (z >> 64).to_bytes((z.bit_length() - 64) // 8 + 9, 'little')
    o = 112

    def field(w):
        nonlocal o
        if w == 0:
            return 0
        i = o >> 3
        v = (int.from_bytes(b[i:i + ((o & 7) + w + 7 >> 3)], 'little') >> (o & 7)) & ((1 << w) - 1)
        o += w
        return v
    shift, wr, wp, wc = b[0], b[2], b[3], b[4:11]
    rad, rin = [field(wr) for _ in range(22)], [field(wr) for _ in range(22)]
    p = [v >> 1 if not v & 1 else -(v >> 1) - 1 for v in (field(wp) for _ in range(6))]
    c = [[(-(v >> 1) if v & 1 else v >> 1) << shift for v in (field(wc[d]) for d in SUM6)] for _ in range(22)]
    return tuple(p[0::2]), tuple(p[1::2]), c[0::2] + c[1::2], rad, rin, 6


class Sources:
    def __init__(s, root):
        s.root = root
        s.text = lru_cache(4)(lambda m: text(root, m))
        s.list = lru_cache(8)(lambda m: [int(v, 16) for v in re.findall(rb'\n\s*0x([0-9a-f]+)', text(root, m).split(b'cells : List Nat := [', 1)[1].split(b'\n]', 1)[0])])

    def cell(s, mod, i):
        return written_out(s.text(mod), i) if mod.startswith('PEGC.') else packed(s.list(mod)[i])


def values(c, d, u):
    """the 22 polynomials at the point (n0/D, n1/D, n2/D), rounded to whole numbers"""
    p = []
    for z in u:
        l = [1]
        for _ in range(8):
            l.append(l[-1] * z)
        p.append(l)
    w = [p[0][a] * p[1][b] * p[2][e] * p[3][8 - a - b - e] for a, b, e in MON[d]]
    k = [i for i, x in enumerate(w) if x]
    if len(k) < len(w):
        w = [w[i] for i in k]
        c = [[l[i] for i in k] for l in c]
    e = p[3][8]
    return [(2 * sum(map(mul, l, w)) + e) // (2 * e) for l in c]
