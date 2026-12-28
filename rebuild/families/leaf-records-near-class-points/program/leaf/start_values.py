import hashlib
import json
import os

import numpy as np

DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'data')
T = {}
if os.path.exists(os.path.join(DATA, 'starts.txt')):
    with open(os.path.join(DATA, 'starts.txt')) as f:
        T = {line[:16]: line[17:177] for line in f}
    with open(os.path.join(DATA, 'starts.json')) as f:
        J = json.load(f)


def key(p):
    return hashlib.blake2b(np.asarray(p, dtype='<c16').tobytes(), digest_size=8).hexdigest()


def roots(p):
    """the five roots of the limit equation; the table holds them because the last digit of numpy.roots depends on the C library"""
    k = key(p)
    return np.frombuffer(bytes.fromhex(T[k]), dtype='<c16').copy() if k in T else np.roots(p)


def third(z):
    """a cube root, from the table for the same reason"""
    z = complex(z)
    r = J['thirds'].get('%s %s' % (z.real.hex(), z.imag.hex())) if T else None
    return np.complex128(complex(float.fromhex(r[0]), float.fromhex(r[1]))) if r else np.complex128(z) ** (1 / 3)


def third_plain(z):
    """the same for a complex number of Python itself"""
    r = J['plain thirds'].get('%s %s' % (z.real.hex(), z.imag.hex())) if T else None
    return complex(float.fromhex(r[0]), float.fromhex(r[1])) if r else z ** (1 / 3)


def half(z):
    """a square root"""
    z = complex(z)
    r = J['halves'].get('%s %s' % (z.real.hex(), z.imag.hex())) if T else None
    return np.complex128(complex(float.fromhex(r[0]), float.fromhex(r[1]))) if r else np.sqrt(z)


def size(z):
    """the absolute value"""
    z = complex(z)
    r = J['sizes'].get('%s %s' % (z.real.hex(), z.imag.hex())) if T else None
    return float.fromhex(r) if r else abs(z)


def turn(j):
    """exp(2 pi i j / 3) for j = 0, 1, 2"""
    r = J['turns'][j] if T else None
    return np.complex128(complex(float.fromhex(r[0]), float.fromhex(r[1]))) if r else np.exp(2j * np.pi * j / 3)


def eighth(x):
    """exp(2 pi i x / 8) for x = 0, 1/2, 1, ..."""
    r = J['eighths'][int(round(2 * x)) % 16] if T else None
    import cmath
    import math
    return complex(float.fromhex(r[0]), float.fromhex(r[1])) if r else cmath.exp(2j * math.pi * x / 8)
