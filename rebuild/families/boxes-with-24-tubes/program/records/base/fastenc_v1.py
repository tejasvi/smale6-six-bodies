#!/usr/bin/env python3
"""fastenc_v1: fast drop-in replacements for another package ptmc1_rb_v2.digits_of / enc_comp / enc_tube
(same output, bit for bit): balanced base-2^s digits by one biased addition and a byte slice per slot (s % 8 == 0),
instead of one big shift per slot. selftest compares with RB2 on random packed models."""
import os
import sys
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)) + '/checks')
import ptmc1_rb_v2 as RB2  # noqa: E402
import ptmc1_base_v1 as B  # noqa: E402
import ptmc1_fast_v1 as FAST  # noqa: E402

_BIAS = {}


def digits_of(ly, x):
    s = ly.s
    assert s % 8 == 0
    if x == 0:
        return {}
    half = 1 << (s - 1)
    J = x.bit_length() // s + 2
    key = (s, J)
    if key not in _BIAS:
        _BIAS[key] = B.slots(s, list(range(J)), half)
    y = x + _BIAS[key]
    nb = s // 8
    bs = y.to_bytes(nb * J, 'little')
    out = {}
    for j in range(J):
        d = int.from_bytes(bs[nb * j: nb * (j + 1)], 'little') - half
        if d != 0:
            out[j] = d
    return out


def digits_at(ly, kept, x):
    """the same for a number that has digits at the kept slots only (products.c looks), else the slow way"""
    try:
        FAST._norm(ly, x)
        size, b = ly.s // 8, FAST._biased(ly, FAST._consts(ly), x)
    except FAST.Far:
        return digits_of(ly, x)
    half, out = 1 << (ly.s - 1), {}
    for j in kept:
        d = int.from_bytes(b[size * j:size * (j + 1)], 'little') - half
        if d:
            out[j] = d
    return out


def enc_comp(ly, kept, x, pos=None):
    dg = digits_at(ly, kept, x)
    if pos is None:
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
    mx = max([abs(v) for v in coefs[:c]] + [0])
    w = max(1, (mx.bit_length() + 1) if mx > 0 else 1)
    while not all(-(1 << (w - 1)) <= v < (1 << (w - 1)) for v in coefs[:c]):
        w += 1
    assert w < 128
    nb, nn = RB2.natR_enc(c)
    x_out = w | (nb << 7)
    sh = 7 + nn
    off = 1 << (w - 1)
    for t in range(c):
        x_out |= (coefs[t] + off) << (sh + w * t)
    return x_out


def enc_tube(ly, t):
    kept = RB2.kept_of(ly)
    pos = {j: q for q, j in enumerate(kept)}

    def pr(p):
        return (enc_comp(ly, kept, p[0], pos), enc_comp(ly, kept, p[1], pos))
    return {'kind': t['kind'], 'cen': [pr(p) for p in t['cen']], 'rad': list(t['rad']),
            'Y': [[pr(p) for p in row] for row in t['Y']], 'seed': [pr(p) for p in t['seed']],
            'atoms': list(t['atoms']),
            'keys': [(enc_comp(ly, kept, k[0], pos), enc_comp(ly, kept, k[1], pos), k[2], k[3]) for k in t['keys']]}


def selftest():
    import random
    rng = random.Random(7)
    for (n, d, s) in [(3, 8, 184), (3, 6, 184), (2, 8, 184), (3, 6, 248)]:
        ly = B.Lay(n, d, 60, s)
        kept = RB2.kept_of(ly)
        for _ in range(20):
            x = 0
            for j in kept[:rng.randint(0, len(kept))]:
                x += rng.randint(-(1 << rng.randint(1, 120)), 1 << rng.randint(1, 120)) << (s * j)
            a, b = enc_comp(ly, kept, x), RB2.enc_comp(ly, kept, x)
            assert a == b, ('mismatch', n, d, s)
            assert RB2.dec_comp(ly, kept, a) == x
    print('FASTENC_SELFTEST_OK')


if __name__ == '__main__':
    selftest()
