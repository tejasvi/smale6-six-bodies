"""The boxes of the halving grid: box_of(L, i, j) has the centre (i, j) / 2^L and the half width 1 / 2^L."""


def box_of(L, i, j):
    s = 2 ** (30 - L)
    return {'m1c': i * s, 'm2c': j * s, 'h': s, 'u0': 0, 'u1': 0, 'w0': 0, 'w1': 0}
