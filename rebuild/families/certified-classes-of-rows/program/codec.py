"""codec.py: the packed whole numbers of the class records and their digits.
list:   per value a 16-bit width w, then w bits, low bits first
comp:   e (8 bits), w (8), m (10), then m fields of w bits (value 2^e, sign in the lowest bit); terms by degree, then by slot
compD:  e (8 bits), number of degrees (4), then for every degree w (8 bits) and its fields of w bits"""
import sys
CUM = [0, 1, 4, 10, 20, 35, 56, 84]
def dec_list(x):
    out = []
    while x: w = x & 65535; out.append((x >> 16) & ((1 << w) - 1)); x >>= 16 + w
    return out
def enc_list(v):
    b = bytearray(); x = p = 0
    for a in v: w = a.bit_length(); assert w < 65536; x |= (w | a << 16) << p; p += 16 + w
    return x
def dec_comp(x, n):
    if not x: return [0] * n
    e, w, m = x & 255, x >> 8 & 255, x >> 16 & 1023; x >>= 26; k = (1 << w) - 1; o = []
    for _ in range(m): f = x & k; x >>= w; o.append(-(f >> 1 << e) if f & 1 else f >> 1 << e)
    assert not x; return o + [0] * (n - m)
def low(d): return min(min((c & -c).bit_length() - 1 for c in d if c), 255)
def enc_comp(d):
    if not any(d): return 0
    m = next(c for c in CUM if c >= 1 + max(i for i, c in enumerate(d) if c)); e = low(d); w = max(abs(c) >> e for c in d).bit_length() + 1; x = 0
    for c in reversed(d[:m]): x = x << w | abs(c) >> e << 1 | (c < 0)
    return (x << 10 | m) << 16 | w << 8 | e
def dec_compD(x, n):
    if not x: return [0] * n
    e, ng = x & 255, x >> 8 & 15; x >>= 12; o = []
    for g in range(ng):
        w = x & 255; x >>= 8; k = (1 << w) - 1
        for _ in range(CUM[g + 1] - CUM[g]): f = x & k; x >>= w; o.append(-(f >> 1 << e) if f & 1 else f >> 1 << e)
    assert not x; return o + [0] * (n - len(o))
def enc_compD(d):
    if not any(d): return 0
    e = low(d); top = max(i for i, c in enumerate(d) if c); ng = next(g for g in range(1, 8) if CUM[g] > top); x = e | ng << 8; p = 12
    for g in range(ng):
        q = d[CUM[g]:CUM[g + 1]]; w = max(abs(c) >> e for c in q).bit_length() + 1 if any(q) else 0; x |= w << p; p += 8
        for c in q: x |= (abs(c) >> e << 1 | (c < 0)) << p; p += w
    return x
def zz(z): return 2 * z if z >= 0 else -2 * z - 1
def dzz(n): return -(n // 2) - 1 if n & 1 else n // 2
def rnd(v, K): return (v + (1 << K - 1) >> K) << K if K else v
def rnd_rel(d, K):
    e = max(0, max(map(abs, d)).bit_length() - K) if K else 0
    return [rnd(v, e) for v in d]
