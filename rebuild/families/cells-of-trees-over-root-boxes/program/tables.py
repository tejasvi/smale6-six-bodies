"""tables.py: one block of the tables: some dozen Lean files, each a frame and its cells.

A cell stands in one of two ways:
  exact        a letter (a, b, c; large = first edition of the outward step) and the start root, 20 doubles: tube_numbers.py gives all 5,680 numbers
  differences  the root rounded to 2^-20, the number of outward steps, and for each of the 5,680 numbers the difference to the number that fit_numbers.cpp computes from box and root,
               counted in units of the last place of the computed number (a few numbers stand whole)
A block = four packed streams (xz), one behind the other: the head (JSON), the frames, the start roots, the differences, ordered by place.  Numbers are written in digits of 7 bits, one a byte
(the highest bit is set), lowest digit first, all first digits of a block before all second ones.  A whole table can be read with `xz -dc`."""
import json
import lzma
import numpy as np

COUNT = 5680
FILTER = [{'id': lzma.FILTER_LZMA2, 'preset': 6, 'lc': 0, 'lp': 0, 'pb': 0}]


def digits(z, n):
    """whole numbers 0 <= z < 2^(7 n) -> bytes"""
    z = np.asarray(z, np.uint64).ravel()
    return b''.join((z >> np.uint64(7 * i) & np.uint64(127) | np.uint64(128)).astype(np.uint8).tobytes() for i in range(n))


def undigits(b, n):
    t = np.frombuffer(b, np.uint8).reshape(n, -1).astype(np.uint64) & np.uint64(127)
    z = t[0]
    for i in range(1, n): z = z | t[i] << np.uint64(7 * i)
    return z


def make(files):
    """files: [(module, frame, [way of each cell], [root of each cell], differences (n x 5,680, int32), [[cell, place, number], ..])] -> four packed streams"""
    ex = [r for _, _, w, R, _, _ in files for s, r in zip(w, R) if isinstance(s, str)]
    ro = [r for _, _, w, R, _, _ in files for s, r in zip(w, R) if not isinstance(s, str)]
    q = np.concatenate([f[4].reshape(-1, COUNT) for f in files]).astype(np.int64)
    z = np.where(q >= 0, 2 * q, -2 * q - 1)
    big = [[int(i), int(j), int(z[i, j])] for i, j in np.argwhere(z >= 1 << 21)]
    z[z >= 1 << 21] = 0
    head = json.dumps({'files': [f[0] for f in files], 'ways': [f[2] for f in files], 'roots': ro, 'whole': [f[5] for f in files], 'big': big}, separators=(',', ':')).encode()
    x = np.array(ex, float).reshape(-1, 20).T.copy().view(np.uint64)
    return [lzma.compress(head, preset=6), lzma.compress('\0'.join(f[1] for f in files).encode(), preset=9), lzma.compress(digits(x, 10), filters=FILTER), lzma.compress(digits(z.T, 3), filters=FILTER)]


def read(parts):
    """the four streams -> the same list"""
    o = [lzma.decompress(b) for b in parts]
    h, fr = json.loads(o[0]), o[1].decode().split('\0')
    x = undigits(o[2], 10).view(float).reshape(20, -1).T
    z = undigits(o[3], 3).astype(np.int64).reshape(COUNT, -1).T.copy()
    for i, j, v in h['big']: z[i, j] = v
    q = np.where(z & 1, -((z + 1) >> 1), z >> 1)
    r, a, d = [], 0, 0
    for i, name in enumerate(h['files']):
        w, R, k = h['ways'][i], [], d
        for s in w:
            if isinstance(s, str): R.append(x[a]); a += 1
            else: R.append(h['roots'][d]); d += 1
        r.append((name, fr[i], w, R, q[k:d], h['whole'][i]))
    return r
