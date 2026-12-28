"""fields.py: how whole numbers are rounded and packed."""


def to40(v):
    """nearest multiple of 2^40, halves up"""
    q, r = divmod(v, 1 << 40)
    return (q + (2 * r >= 1 << 40)) << 40


def pack(vals, W, off=0):
    """signed fields of W bits, offset 2^(W-1), the first one lowest, from bit off on"""
    o, x = 1 << (W - 1), 0
    for v in reversed(vals):
        v += o
        if not 0 <= v < 1 << W:
            raise ValueError('a field does not fit')
        x = x << W | v
    return x << off


def unpack(x, n, W, off=0):
    o, m = 1 << (W - 1), (1 << W) - 1
    x >>= off
    r = []
    for _ in range(n):
        r.append((x & m) - o)
        x >>= W
    return r
