#!/usr/bin/env python3
"""pack4_v1.py IN.lean OUT.lean | IN_DIR OUT_DIR LIST (maker05, 2026-12-25): kill modules with the leaves of CBLP.PL4 (treeP9) or CBLP.PL3 (treeP8): every leaf becomes one number, read back by CBLP.PackV1 (rU, bU, dU, eU, rU8 ..).  Every packed leaf is decoded here again and compared with what stood there; a module with a leaf of another form stays as it is"""
import sys, re, os
M3 = [(a, b, c) for a in range(4) for b in range(4 - a) for c in range(4 - a - b)]; IM = {m: i for i, m in enumerate(M3)}; W = 160; HF = 1 << 159; HQ = 1 << 95; HH = 1 << 127
NUM = r'\(?(-?\d+)\)?'
SWR = r'⟨⟨⟨(\d+), (true|false), ⟨' + ', '.join([NUM] * 12) + r'⟩, (\d+), (\d+), (\d+)⟩, \[\], (\d+)⟩, (\[[\d, \[\]]*\])⟩'
PLR = r'(\[(?:\(\(\d+, \d+, \d+\), \(?-?\d+\)?\)(?:, )?)*\])'
EX = re.compile(r'\(\((\d+), (\d+), (\d+)\), \(?(-?\d+)\)?\)')
HR = r'⟨' + ', '.join([r'\(?-?\d+\)?'] * 6) + r'⟩'
R4 = re.compile(r'\.o \(\.o \(\.o \(\.r (true|false) ' + PLR + ' ' + PLR + ' ' + SWR + ' ' + SWR + r'\)\)\)')
B4 = re.compile(r'\.o \(\.o \(\.o \(\.b (\d+) ' + SWR + r'\)\)\)')
D4 = re.compile(r'\.o \(\.d (\d+) ' + SWR + r'\)')
E4 = re.compile(r'\.e (\d+) \[((?:' + HR + r'(?:, )?){12})\] ' + SWR)
R3 = re.compile(r'\.o \(\.o \(\.r (true|false) ' + PLR + ' ' + PLR + ' ' + SWR + ' ' + SWR + r'\)\)')
B3 = re.compile(r'\.o \(\.o \(\.b (\d+) ' + SWR + r'\)\)')
D3 = re.compile(r'\.d (\d+) ' + SWR)


def sw(g):
    """19 groups of a test -> 18 fields and the list of weights"""
    v = [int(g[0]), int(g[1] == 'true')] + [int(x) for x in g[2:14]] + [int(x) for x in g[14:18]]
    f = v[:11] + [x + HF for x in v[11:14]] + v[14:]
    assert len(f) == 18 and all(0 <= x < 1 << W for x in f)
    return f, g[18]


def pol(s):
    f = [HQ] * 20
    for a, b, c, v in EX.findall(s):
        f[IM[int(a), int(b), int(c)]] = int(v) + HQ
    assert all(0 <= x < 1 << 96 for x in f)
    return f


def num(f, w=W):
    N = 0
    for x in reversed(f):
        N = (N << w) | x
    assert [(N >> (w * i)) % (1 << w) for i in range(len(f))] == f
    return '0x%x' % N


def one(t):
    n = [0]
    p9 = 'treeP9' in t
    s = '' if p9 else '8'

    def fr(m):
        g = m.groups()
        a, wa = sw(g[3:22])
        b, wb = sw(g[22:41])
        n[0] += 1
        return 'rU%s %s %s %s %s' % (s, num([int(g[0] == 'true')] + pol(g[1]) + pol(g[2]), 96), num(a + b), wa, wb)

    def fb(k):
        def f(m):
            g = m.groups()
            a, wa = sw(g[1:20])
            assert int(g[0]) < 1 << W
            n[0] += 1
            return '%sU%s %s %s' % (k, s, num(a + [int(g[0])]), wa)
        return f

    def fe(m):
        g = m.groups()
        h = [int(x) + HH for x in re.findall(r'-?\d+', g[1])]
        assert len(h) == 72 and all(0 <= x < 1 << 128 for x in h)
        a, wa = sw(g[2:21])
        n[0] += 1
        return 'eU %s %s %s' % (num(a + [int(g[0])]), num(h, 128), wa)

    r = t
    for rx, f in (((R4, fr), (B4, fb('b')), (D4, fb('d')), (E4, fe)) if p9 else ((R3, fr), (B3, fb('b')), (D3, fb('d')))):
        r = rx.sub(f, r)
    nl = len(re.findall(r'\.lf \(', t))
    if n[0] != nl or '⟨⟨⟨' in r:
        return t, 0, nl - n[0]
    r = r.replace('import CBLP.LeafP9\n' if p9 else 'import CBLP.LeafP8\n', 'import CBLP.PackV1\n', 1)
    assert 'import CBLP.PackV1' in r
    return r, n[0], 0


def g_(x):
    a, b, m = x
    t = open('%s/%s.lean' % (a, m)).read()
    r, n, o = one(t)
    q = '%s/%s.lean' % (b, m)
    open(q + '.p4', 'w').write(r)
    os.replace(q + '.p4', q)
    return len(t), len(r), n, o


if __name__ == '__main__':
    a, b = sys.argv[1:3]
    if os.path.isdir(a):
        from multiprocessing import Pool
        L = [l.strip().replace('E1FLK.', '') for l in open(sys.argv[3])]
        with Pool(24) as p:
            R = p.map(g_, [(a, b, m) for m in L], chunksize=4)
        print('modules', len(R), 'packed', sum(x[2] > 0 for x in R), 'left as they are', sum(x[2] == 0 for x in R), 'text before', sum(x[0] for x in R), 'after', sum(x[1] for x in R), 'leaves', sum(x[2] for x in R))
    else:
        t = open(a).read()
        r, n, o = one(t)
        open(b, 'w').write(r)
        print(len(t), len(r), 'leaves', n, 'other', o)
