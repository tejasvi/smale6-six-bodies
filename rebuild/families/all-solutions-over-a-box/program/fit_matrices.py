"""The certificates fit polynomials at fixed points; the matrices of these fits (pseudo-inverses; IV_17 and XP_17: inverse and powers of 17 fixed points) are constant, but numpy computes them with other last
digits on other processors.
data/fit_matrices.txt.xz holds them as the processors of the kinds 512 and 512i give them: one line a matrix: name, rows, columns, kind, numbers (kind 512: the bytes of the numbers, hexadecimal;
kind 512i: the differences to it in units of the last place, only where there are any)."""
import lzma
import os
import numpy as np
TABLE = {}


def matrix(name, kind):
    if not TABLE:
        for l in lzma.open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data', 'fit_matrices.txt.xz'), 'rt'):
            n, r, c, k, w = l.rstrip('\n').split(' ', 4)
            size = int(r), int(c)
            if k == '512':
                TABLE[n, '512'] = TABLE[n, '512i'] = np.frombuffer(bytes.fromhex(w), '<f8').reshape(size)
            else:
                TABLE[n, k] = (TABLE[n, '512'].view(np.int64) + np.array(w.split(), np.int64).reshape(size)).view(float)
    return TABLE[name, kind]


def four(DC, DY, kind):
    """the four matrices of a kernel with centres of degree DC and inverses of degree DY"""
    return matrix('PC_%d' % DC, kind), matrix('PY_%d_%d' % (DC, DY), kind), matrix('P27', kind), matrix('Q_%d' % DC, kind)
