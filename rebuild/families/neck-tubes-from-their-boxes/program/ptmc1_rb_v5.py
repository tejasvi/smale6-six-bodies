#!/usr/bin/env python3
"""ptmc1_rb_v5: one-stream records (mirror of PTMCore1.CompactV5Core.decTubeS).
enc_tubeS(ly, t) -> record dict in the v2 shape with cen = [(STREAM, 0)], rad = Y = seed = keys = [], atoms kept;
dec_tubeS(ly, r) -> the decoded tube dict. Stream (low bits first): natR m, natR ns, natR nk, m centre pairs, m radii
(natR), m x m Y pairs, ns seed pairs, nk keys (re, im, natR L, natR e); components are sparse v4 streams."""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ptmc1_base_v1 as B  # noqa: E402
import ptmc1_rb_v2 as RB2  # noqa: E402
import ptmc1_rb_v4 as RB4  # noqa: E402


def natR_piece(v):
    L = v.bit_length()
    assert L < 128
    return L | (v << 7), 7 + L


def comp_len(x):
    w = x % 256
    g = (x >> 16) % 256
    L = (x >> 24) % 128
    n = (x >> 31) % (1 << L)
    return 31 + L + n * (g + w)


class W:
    def __init__(self):
        self.acc, self.pos = 0, 0

    def put(self, v, nbits):
        assert 0 <= v < (1 << nbits) or nbits == 0
        self.acc |= v << self.pos
        self.pos += nbits

    def nat(self, v):
        p, n = natR_piece(v)
        self.put(p, n)

    def comp(self, ly, kept, x):
        c = RB4.enc_comp4(ly, kept, x)
        self.put(c, comp_len(c))


def enc_tubeS(ly, t):
    kept = RB2.kept_of(ly)
    m = len(t['cen'])
    assert len(t['rad']) == m and len(t['Y']) == m and all(len(row) == m for row in t['Y'])
    w = W()
    w.nat(m)
    w.nat(len(t['seed']))
    w.nat(len(t['keys']))
    for p in t['cen']:
        w.comp(ly, kept, p[0])
        w.comp(ly, kept, p[1])
    for r in t['rad']:
        w.nat(r)
    for row in t['Y']:
        for p in row:
            w.comp(ly, kept, p[0])
            w.comp(ly, kept, p[1])
    for p in t['seed']:
        w.comp(ly, kept, p[0])
        w.comp(ly, kept, p[1])
    for k in t['keys']:
        w.comp(ly, kept, k[0])
        w.comp(ly, kept, k[1])
        w.nat(k[2])
        w.nat(k[3])
    return {'kind': t['kind'], 'cen': [(w.acc, 0)], 'rad': [], 'Y': [], 'seed': [], 'atoms': list(t['atoms']), 'keys': []}


def splitN(x):
    L = x % 128
    return (x >> 7) % (1 << L), x >> (7 + L)


def splitC4(x):
    tot = comp_len(x)
    return x % (1 << tot), x >> tot


def dec_tubeS(ly, r):
    kept = RB2.kept_of(ly)
    x = r['cen'][0][0] if r['cen'] else 0

    def pair(x):
        a, x = splitC4(x)
        b, x = splitC4(x)
        return (RB4.dec_comp4(ly, kept, a), RB4.dec_comp4(ly, kept, b)), x
    m, x = splitN(x)
    ns, x = splitN(x)
    nk, x = splitN(x)
    cen = []
    for _ in range(m):
        p, x = pair(x)
        cen.append(p)
    rad = []
    for _ in range(m):
        v, x = splitN(x)
        rad.append(v)
    Y = []
    for _ in range(m):
        row = []
        for _ in range(m):
            p, x = pair(x)
            row.append(p)
        Y.append(row)
    seed = []
    for _ in range(ns):
        p, x = pair(x)
        seed.append(p)
    keys = []
    for _ in range(nk):
        a, x = splitC4(x)
        b, x = splitC4(x)
        L, x = splitN(x)
        e, x = splitN(x)
        keys.append((RB4.dec_comp4(ly, kept, a), RB4.dec_comp4(ly, kept, b), L, e))
    return {'kind': r['kind'], 'cen': cen, 'rad': rad, 'Y': Y, 'seed': seed, 'atoms': list(r['atoms']), 'keys': keys}
