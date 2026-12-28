#!/usr/bin/env python3
"""ptmc1_rb_v3"""
import os
import sys


import ptmc1_base_v1 as B
import ptmc1_rb_v2 as RB2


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


if __name__ == '__main__':
    import random
    random.seed(3)
    for (n, d, s) in [(3, 8, 184), (2, 8, 184), (3, 9, 256)]:
        ly = B.Lay(n, d, 60, s)
        kept = RB2.kept_of(ly)
        bad = 0
        for trial in range(300):
            kq = random.choice([0, 5, 40, 120])
            amp = random.choice([10, 60, 130, 200])
            if amp + kq > s - 12:
                amp = max(1, s - 12 - kq)
            x = sum((random.randrange(-(1 << amp), 1 << amp) << kq) << (s * j) for j in kept if random.random() < 0.7)
            y = dec_comp3(ly, kept, enc_comp3(ly, kept, x))
            if y != x:
                bad += 1
        print('n%d d%d s%d: 300 round trips, %d bad' % (n, d, s, bad))
