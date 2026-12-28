#!/usr/bin/env python3

import os
import sys

_P = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'd3lean', 'ptm')
sys.path.insert(0, os.path.abspath(_P))
import ptm_ref_v1 as R

def mono_order(ly):

    ms = sorted(ly.K, key=lambda a: (sum(a), ly.idx(a)))
    pos = [ly.idx(a) for a in ms]
    cum = [0] * (ly.d + 2)
    for a in ms:
        cum[sum(a) + 1] += 1
    for j in range(1, ly.d + 2):
        cum[j] += cum[j - 1]
    return pos, cum

def digits(ly, P):
    if P == 0:
        return {}
    s, half = (ly.s, 1 << ly.s - 1)
    n = abs(P).bit_length() // s + 2
    q = P + ((1 << s * n) - 1) // ((1 << s) - 1) * half
    if s % 8:
        d = [q >> s * k & (1 << s) - 1 for k in range(n)]
    else:
        b, w = (q.to_bytes(s * n // 8 + 2, 'little'), s // 8)
        d = [int.from_bytes(b[w * k:w * k + w], 'little') for k in range(n)]
    return {k: v - half for k, v in enumerate(d) if v != half}

def enc_comp(ly, POS, CUM, P):

    dg = digits(ly, P)
    rank = {p: i for i, p in enumerate(POS)}
    assert all(k in rank for k in dg), 'digit outside the monomial slots'
    if not dg:
        return 0
    m = 1 + max(rank[k] for k in dg)
    m = next(c for c in CUM if c >= m)
    e = min((c & -c).bit_length() - 1 for c in dg.values())
    e = min(e, 255)
    mags = [abs(dg.get(POS[i], 0)) >> e for i in range(m)]
    w = max(g.bit_length() for g in mags) + 1
    assert w < 256 and m < 1024
    x = 0
    for i in reversed(range(m)):
        c = dg.get(POS[i], 0) >> e if dg.get(POS[i], 0) >= 0 else -((-dg[POS[i]]) >> e)
        x = (x << w) | (abs(c) << 1) | (1 if c < 0 else 0)
    return (((x << 10) | m) << 16) | (w << 8) | e

def dec_comp(ly, POS, x):

    e, w, m = x % 256, (x >> 8) % 256, (x >> 16) % 1024
    x >>= 26
    pos = neg = 0
    for p in POS[:m]:
        d = x % (1 << w)
        g = d >> 1
        if g:
            if d % 2 == 0:
                pos += g << (ly.s * p + e)
            else:
                neg += g << (ly.s * p + e)
        x >>= w
    return pos - neg

def enc_pairs(ly, POS, CUM, ps):
    return [enc_comp(ly, POS, CUM, v) for p in ps for v in p]

def enc_cms(ly, POS, CUM, ms):
    out = []
    for m in ms:
        out += [enc_comp(ly, POS, CUM, m[0]), enc_comp(ly, POS, CUM, m[1]), m[2], m[3]]
    return out

def dec_pairs(ly, POS, xs):
    return [(dec_comp(ly, POS, xs[2 * i]), dec_comp(ly, POS, xs[2 * i + 1])) for i in range(len(xs) // 2)]

def dec_cms(ly, POS, xs):
    return [(dec_comp(ly, POS, xs[4 * i]), dec_comp(ly, POS, xs[4 * i + 1]), xs[4 * i + 2], xs[4 * i + 3])
            for i in range(len(xs) // 4)]

def lean_nat(v):
    return '(nat_lit %d)' % v if v < (1 << 64) else '(nathex% "' + format(v, 'x') + '")'

def lean_nats(xs, per_line=1):
    return '[' + ',\n  '.join(lean_nat(v) for v in xs) + ']'

def selftest():
    import random
    ly = R.Lay(3, 4, 60, 168)
    POS, CUM = mono_order(ly)
    rnd = random.Random(1)
    for t in range(200):
        co = {a: rnd.randint(-(1 << 70), 1 << 70) << rnd.randint(0, 5) for a in ly.K if rnd.random() < 0.7}
        if t % 7 == 0:
            co = {a: c for a, c in co.items() if sum(a) <= 2}
        P = ly.pack(co)
        assert dec_comp(ly, POS, enc_comp(ly, POS, CUM, P)) == P
    print('PTM_PACK_V1_SELFTEST_OK')

if __name__ == '__main__':
    selftest()
