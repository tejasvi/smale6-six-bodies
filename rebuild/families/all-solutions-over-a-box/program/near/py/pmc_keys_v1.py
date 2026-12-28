import numpy as np

ER = {'PNa': (0, 0, -2, -2, 0, 0, -2), 'PNb': (0,) * 7, 'PNeP': (0,) * 7, 'PNeM': (0,) * 7, 'PNf': (0, 0, 0, 0, 0, 0, -2.0 / 3.0)}
MPH = {'PNa': (-1, -1, 1, 1, -1, -1, 1), 'PNb': (-1,) * 7, 'PNeP': (-1, -1, 0, 0, -1, -1, -1), 'PNeM': (-1, -1, 0, 0, -1, -1, -1),
       'PNf': (-1, -1, 0, 0, -1, -1, 0)}


def zp(t):
    T = t ** 3
    return (T - 1j) / (T + 1j)


def denorm(key, z, w, q, t):
    pass
    r = q ** 12
    f = np.array([r ** ER[key][j] * zp(t) ** MPH[key][j] for j in range(7)])
    return z * f


def renorm(key, zeta, w, q, t):
    r = q ** 12
    f = np.array([r ** ER[key][j] * zp(t) ** MPH[key][j] for j in range(7)])
    return zeta / f


def to_lp1(key, zeta, W):
    pass
    z0, z1, z2, z3, z4, z5, z6 = [zeta[..., j] for j in range(7)]
    u2, u3 = W ** 6 * z0, z1
    if key == 'PNa':
        x, y, c12, c13, c23 = z2 / W ** 42, z3 / W ** 42, W ** 6 * z4, z5, z6 / W ** 36
    elif key == 'PNb':
        x, y, c12, c13, c23 = z2, W ** 6 * z3, W ** 6 * z4, W ** 6 * z5, W ** 12 * z6
    elif key in ('PNeP', 'PNeM'):
        sx = 1 if key == 'PNeP' else -1
        x, y, c12, c13, c23 = sx * W ** 6 * z0 * (1 + W ** 12 * z2), z1 * z3, z4, z5, W ** 6 * z6
    elif key == 'PNf':
        x, y, c12, c13, c23 = W ** 6 * z0 * z2, z1 * z3, W ** 6 * z4, z5, z6 / W ** 8
    else:
        raise ValueError(key)
    return np.stack([u2, u3, x, y, c12, c13, c23], axis=-1)


def from_lp1(key, L, W):
    u2, u3, x, y, c12, c13, c23 = [L[..., j] for j in range(7)]
    z0, z1 = u2 / W ** 6, u3
    if key == 'PNa':
        z2, z3, z4, z5, z6 = W ** 42 * x, W ** 42 * y, c12 / W ** 6, c13, W ** 36 * c23
    elif key == 'PNb':
        z2, z3, z4, z5, z6 = x, y / W ** 6, c12 / W ** 6, c13 / W ** 6, c23 / W ** 12
    elif key in ('PNeP', 'PNeM'):
        sx = 1 if key == 'PNeP' else -1
        z2, z3, z4, z5, z6 = (sx * x / u2 - 1) / W ** 12, y / u3, c12, c13, c23 / W ** 6
    elif key == 'PNf':
        z2, z3, z4, z5, z6 = x / u2, y / u3, c12 / W ** 6, c13, W ** 8 * c23
    else:
        raise ValueError(key)
    return np.stack([z0, z1, z2, z3, z4, z5, z6], axis=-1)


def key_to_lp1(key, z, w, q, t):
    return to_lp1(key, denorm(key, z, w, q, t), w)


def lp1_to_key(key, L, w, q, t):
    return renorm(key, from_lp1(key, L, w), w, q, t)
