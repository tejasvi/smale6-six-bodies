#!/usr/bin/env python3
"""ptmc1_rb_v4: sparse v4 compact streams (mirror of PTMCore1.CompactV4Core.compD4 / decTube4).
Stream: bits 0-7 w, bits 8-15 shift k, bits 16-23 gap width g, natR(n), then n entries (gap g bits, digit w bits) for the
nonzero coefficients over the kept slots (gap 1 = next slot); digit d stands for (d - 2^(w-1)) * 2^k.
Records keep the v2 dict shape, so ptmc1_rb_v2.tubec_lean prints them."""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ptmc1_base_v1 as B  # noqa: E402
import ptmc1_rb_v2 as RB2  # noqa: E402
import ptmc1_rb_v3 as RB3  # noqa: E402


def enc_comp4(ly, kept, x, kmax=255):
    dg = RB2.digits_of(ly, x)
    pos = {j: t for t, j in enumerate(kept)}
    for j in dg:
        if j not in pos:
            raise ValueError('digit outside the kept slots: slot %d' % j)
    ent = sorted((pos[j], d) for j, d in dg.items())
    if not ent:
        nb, nn = RB2.natR_enc(0)
        return 1 | (0 << 8) | (1 << 16) | (nb << 24)
    k = min(min(RB3.tz(d) for _, d in ent), kmax)
    red = [(t, d >> k) for t, d in ent]
    assert all((r << k) == d for (_, r), (_, d) in zip(red, ent))
    mx = max(abs(r) for _, r in red)
    w = mx.bit_length() + 1
    while not all(-(1 << (w - 1)) <= r < (1 << (w - 1)) for _, r in red):
        w += 1
    gaps = []
    last = -1
    for t, _ in red:
        gaps.append(t - last)
        last = t
    g = max(1, max(gaps).bit_length())
    assert w < 256 and g < 256
    nb, nn = RB2.natR_enc(len(red))
    x_out = w | (k << 8) | (g << 16) | (nb << 24)
    sh = 24 + nn
    off = 1 << (w - 1)
    for (t, r), gp in zip(red, gaps):
        x_out |= gp << sh
        x_out |= (r + off) << (sh + g)
        sh += g + w
    return x_out


def dec_comp4(ly, kept, x):
    """mirror of PTMCore1.compD4"""
    w = x % 256
    k = (x >> 8) % 256
    g = (x >> 16) % 256
    n, rest = RB2.natR_dec(x >> 24)
    js = list(kept)
    a = b = 0
    for _ in range(n):
        gap = rest % (1 << g)
        js = js[max(gap - 1, 0):] if gap >= 1 else js
        j = js[0] if js else 0
        a += ((rest >> g) % (1 << w)) << (ly.s * j)
        b += (1 << (w - 1)) << (ly.s * j)
        js = js[1:]
        rest >>= (g + w)
    return (a - b) * (1 << k)


def enc_tube4(ly, t):
    kept = RB2.kept_of(ly)

    def pr(p):
        return (enc_comp4(ly, kept, p[0]), enc_comp4(ly, kept, p[1]))
    return {'kind': t['kind'], 'cen': [pr(p) for p in t['cen']], 'rad': list(t['rad']),
            'Y': [[pr(p) for p in row] for row in t['Y']], 'seed': [pr(p) for p in t['seed']],
            'atoms': list(t['atoms']),
            'keys': [(enc_comp4(ly, kept, k[0]), enc_comp4(ly, kept, k[1]), k[2], k[3]) for k in t['keys']]}


def dec_tube4(ly, r):
    kept = RB2.kept_of(ly)

    def pr(p):
        return (dec_comp4(ly, kept, p[0]), dec_comp4(ly, kept, p[1]))
    return {'kind': r['kind'], 'cen': [pr(p) for p in r['cen']], 'rad': list(r['rad']),
            'Y': [[pr(p) for p in row] for row in r['Y']], 'seed': [pr(p) for p in r['seed']],
            'atoms': list(r['atoms']),
            'keys': [(dec_comp4(ly, kept, k[0]), dec_comp4(ly, kept, k[1]), k[2], k[3]) for k in r['keys']]}


