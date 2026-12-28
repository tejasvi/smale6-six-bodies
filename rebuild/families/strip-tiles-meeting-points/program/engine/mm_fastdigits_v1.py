#!/usr/bin/env python3

def _balanced(P, S):
    if P == 0:
        return {}
    n = (abs(P).bit_length() // S) + 2
    half = 1 << (S - 1)
    if S % 8 == 0:
        nb = S // 8
        bias = int.from_bytes(half.to_bytes(nb, 'little') * n, 'little')
        Q = P + bias
        assert Q >= 0 and Q >> (S * n) == 0
        qb = Q.to_bytes(nb * n, 'little')
        out = {}
        for k in range(n):
            r = int.from_bytes(qb[nb * k:nb * k + nb], 'little') - half
            if r:
                out[k] = r
        return out
    mask = (1 << S) - 1
    bias = sum(half << (S * k) for k in range(n))
    Q = P + bias
    assert Q >= 0 and Q >> (S * n) == 0
    out = {}
    for k in range(n):
        r = ((Q >> (S * k)) & mask) - half
        if r:
            out[k] = r
    return out

def install(V4, PK, check=50):
    orig_digs, orig_digits = V4.digs, PK.digits
    cnt = {'digs': 0, 'digits': 0}

    def digs(P, SL):
        out = _balanced(P, SL)
        if cnt['digs'] < check:
            cnt['digs'] += 1
            assert out == orig_digs(P, SL), 'fast digs differs'
        return out

    def digits(ly, P):
        out = _balanced(P, ly.s)
        if cnt['digits'] < check:
            cnt['digits'] += 1
            assert out == orig_digits(ly, P), 'fast digits differs'
        return out

    V4.digs = digs
    PK.digits = digits
    return cnt

if __name__ == '__main__':
    import random
    import time

    def ref(P, S):
        out, k, half, base = {}, 0, 1 << (S - 1), 1 << S
        while P:
            r = ((P + half) % base) - half
            if r:
                out[k] = r
            P = (P - r) >> S
            k += 1
        return out
    random.seed(1)
    for S in (184, 60, 72, 100):
        for _ in range(300):
            nb = random.choice([10, 200, 5000, 100000])
            P = random.getrandbits(nb) * random.choice([1, -1])
            if random.random() < 0.3:
                P = sum(random.randint(-(1 << (S - 1)), (1 << (S - 1)) - 1) << (S * k) for k in range(random.randint(1, 40)))
            assert _balanced(P, S) == ref(P, S), (S, nb)
    P = random.getrandbits(900000) - (1 << 899999)
    t0 = time.time(); a = ref(P, 184); t1 = time.time(); b = _balanced(P, 184); t2 = time.time()
    assert a == b
    print('SELFTEST_OK 1200 cases; 900k-bit int: loop %.3f s, fast %.4f s' % (t1 - t0, t2 - t1))

def undigs_fast(dg, SL):

    if not dg:
        return 0
    if SL % 8 or max(abs(v) for v in dg.values()) >= (1 << SL):
        return sum(v << (SL * p) for p, v in dg.items())
    nb = SL // 8
    n = max(dg) + 1
    pb = bytearray(nb * n)
    mb = bytearray(nb * n)
    for p, v in dg.items():
        if v > 0:
            pb[nb * p:nb * p + nb] = v.to_bytes(nb, 'little')
        elif v < 0:
            mb[nb * p:nb * p + nb] = (-v).to_bytes(nb, 'little')
    return int.from_bytes(pb, 'little') - int.from_bytes(mb, 'little')

def install_undigs(V4, check=50):
    orig = V4.undigs
    cnt = {'undigs': 0}

    def undigs(dg, SL):
        out = undigs_fast(dg, SL)
        if cnt['undigs'] < check:
            cnt['undigs'] += 1
            assert out == orig(dg, SL), 'fast undigs differs'
        return out
    V4.undigs = undigs
    return cnt
