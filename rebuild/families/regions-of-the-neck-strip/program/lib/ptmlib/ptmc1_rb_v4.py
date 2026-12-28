#!/usr/bin/env python3

import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ptmc1_base_v1 as B
import ptmc1_rb_v2 as RB2
import ptmc1_rb_v3 as RB3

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

if __name__ == '__main__':
    import random
    random.seed(11)
    for (n, d, s) in [(3, 8, 184), (2, 8, 184), (3, 9, 256)]:
        ly = B.Lay(n, d, 60, s)
        kept = RB2.kept_of(ly)
        bad = 0
        for _ in range(300):
            kq = random.choice([0, 9, 70])
            amp = min(random.choice([5, 60, 150]), s - 12 - kq)
            dens = random.choice([0.05, 0.3, 1.0])
            x = sum((random.randrange(-(1 << amp), 1 << amp) << kq) << (s * j) for j in kept if random.random() < dens)
            bad += dec_comp4(ly, kept, enc_comp4(ly, kept, x)) != x
        print('v4 round trips n%d d%d s%d: 300, %d bad' % (n, d, s, bad))
