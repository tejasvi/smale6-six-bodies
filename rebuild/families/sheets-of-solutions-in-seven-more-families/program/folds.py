"""folds.py: a list of whole numbers, each of which packs 219 others side by side (HpG354L.PackFPCV1), as bytes and back. Nothing is computed, the numbers are kept as they are.
Column after column: how many binary zeros stand at the end of each number (127: the number is 0); how many bytes the column takes; the numbers without these zeros, the sign in the lowest bit.
Every byte holds seven bits, its highest bit is set."""
N = 219
zig = lambda n: 2 * n if n >= 0 else -2 * n - 1
unzig = lambda z: z // 2 if z % 2 == 0 else -(z // 2) - 1


def unpack(x):
    w = x % 256; m = (1 << w) - 1
    return [unzig((x >> (8 + w * i)) & m) for i in range(N)]


def pack(v):
    z = [zig(n) for n in v]; w = max(1, max(x.bit_length() for x in z)); b = ''.join(format(x, '0%db' % w) for x in reversed(z))
    return w | int(b, 2) << 8


def put(xs):
    V = [unpack(x) for x in xs]; zeros = []; size = []; out = bytearray()
    for c in zip(*V):
        u = []
        for n in c:
            a = abs(n); t = (a & -a).bit_length() - 1 if a else 127; zeros.append(t); u.append((a >> t) - 1 | (n < 0) if a else 0)
            if a and t > 126: raise ValueError('too many zeros')
        k = (max(u).bit_length() + 6) // 7; size.append(k)
        for j in range(k): out += bytes((x >> 7 * j) & 127 | 128 for x in u)
    r = len(xs)
    return bytes([r >> 7 | 128, r & 127 | 128] + [t | 128 for t in zeros] + [k | 128 for k in size]) + bytes(out)


def get(b):
    r = (b[0] & 127) << 7 | b[1] & 127; zeros = b[2:2 + N * r]; size = b[2 + N * r:2 + N * r + N]; p = 2 + N * r + N; C = []
    for c in range(N):
        u = [0] * r
        for j in range(size[c] & 127):
            for i, x in enumerate(b[p:p + r]): u[i] |= (x & 127) << 7 * j
            p += r
        z = zeros[c * r:c * r + r]; C.append([0 if t == 255 else (-1 if x & 1 else 1) * ((x & -2 | 1) << (t & 127)) for x, t in zip(u, z)])
    return [pack(v) for v in zip(*C)]
