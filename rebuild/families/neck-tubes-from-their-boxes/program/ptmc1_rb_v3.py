#!/usr/bin/env python3
"""ptmc1_rb_v3: v3 compact streams (mirror of PTMCore1.CompactV3Core.compD3 / decTube3).

A v3 component stream: bits 0-7 digit width w (< 256), bits 8-15 shift k (< 256), then natR(c) and c digits of w bits
(offset 2^(w-1)) over the kept slots in keptOf order; digit d stands for (d - 2^(w-1)) * 2^k. enc_comp3 picks
k = the common trailing zeros of the nonzero digits (capped at 255) and the least w. Records keep the v2 dict shape
(ptmc1_rb_v2.enc_tube), so ptmc1_rb_v2.tubec_lean prints them unchanged."""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ptmc1_base_v1 as B  # noqa: E402
import ptmc1_rb_v2 as RB2  # noqa: E402


def tz(v):
    """trailing zero bits of a nonzero int"""
    return (v & -v).bit_length() - 1


def enc_comp3(ly, kept, x, kmax=255):
    dg = RB2.digits_of(ly, x)
    pos = {j: t for t, j in enumerate(kept)}
    for j in dg:
        if j not in pos:
            raise ValueError('digit outside the kept slots: slot %d' % j)
    coefs = [0] * len(kept)
    for j, d in dg.items():
        coefs[pos[j]] = d
    c = 0
    for t in range(len(coefs)):
        if coefs[t] != 0:
            c = t + 1
    nz = [v for v in coefs[:c] if v != 0]
    k = min(min(tz(v) for v in nz), kmax) if nz else 0
    red = [v >> k for v in coefs[:c]]
    assert all((r << k) == v for r, v in zip(red, coefs[:c]))
    mx = max([abs(v) for v in red] + [0])
    w = max(1, (mx.bit_length() + 1) if mx > 0 else 1)
    while not all(-(1 << (w - 1)) <= v < (1 << (w - 1)) for v in red):
        w += 1
    assert w < 256, 'digit width %d' % w
    nb, nn = RB2.natR_enc(c)
    x_out = w | (k << 8) | (nb << 16)
    sh = 16 + nn
    off = 1 << (w - 1)
    for t in range(c):
        x_out |= (red[t] + off) << (sh + w * t)
    return x_out


def dec_comp3(ly, kept, x):
    """mirror of PTMCore1.compD3"""
    w = x % 256
    k = (x >> 8) % 256
    c, rest = RB2.natR_dec(x >> 16)
    js = kept[:c]
    acc = 0
    for j in js:
        acc += (rest % (1 << w)) << (ly.s * j)
        rest >>= w
    bias = B.slots(ly.s, js, 1 << (w - 1)) if w >= 1 else 0
    return (acc - bias) * (1 << k)


def enc_tube3(ly, t):
    kept = RB2.kept_of(ly)

    def pr(p):
        return (enc_comp3(ly, kept, p[0]), enc_comp3(ly, kept, p[1]))
    return {'kind': t['kind'], 'cen': [pr(p) for p in t['cen']], 'rad': list(t['rad']),
            'Y': [[pr(p) for p in row] for row in t['Y']], 'seed': [pr(p) for p in t['seed']],
            'atoms': list(t['atoms']),
            'keys': [(enc_comp3(ly, kept, k[0]), enc_comp3(ly, kept, k[1]), k[2], k[3]) for k in t['keys']]}


def dec_tube3(ly, r):
    kept = RB2.kept_of(ly)

    def pr(p):
        return (dec_comp3(ly, kept, p[0]), dec_comp3(ly, kept, p[1]))
    return {'kind': r['kind'], 'cen': [pr(p) for p in r['cen']], 'rad': list(r['rad']),
            'Y': [[pr(p) for p in row] for row in r['Y']], 'seed': [pr(p) for p in r['seed']],
            'atoms': list(r['atoms']),
            'keys': [(dec_comp3(ly, kept, k[0]), dec_comp3(ly, kept, k[1]), k[2], k[3]) for k in r['keys']]}


def recode_v2_to_v3(ly, r2):
    """a v2 record (rb_v2.enc_tube) as a v3 record with the same decoded tube"""
    return enc_tube3(ly, RB2.dec_tube(ly, r2))


