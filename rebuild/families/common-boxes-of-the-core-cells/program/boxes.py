"""boxes.py: whole numbers behind the tests of common boxes (fixed point, unit 2^64).
A rectangle is (re low, re high, im low, im high).  For a box of the parameter and a record (chart, eight rectangles) `ef` gives the two enclosures that the
kernel test compares; `tree` cuts the records of one box by lines parallel to the axes so that only few pairs are left; `dline` and `sline` write the two lines."""
U = 1 << 64
def add(R, S): return (R[0] + S[0], R[1] + S[1], R[2] + S[2], R[3] + S[3])
def neg(R): return (-R[1], -R[0], -R[3], -R[2])
def sub(R, S): return add(R, neg(S))
def lo4(a, b, c, d): return min(a * c, a * d, b * c, b * d)
def hi4(a, b, c, d): return max(a * c, a * d, b * c, b * d)
def mul(R, S):
    return ((lo4(R[0], R[1], S[0], S[1]) - hi4(R[2], R[3], S[2], S[3])) // U, -((lo4(R[2], R[3], S[2], S[3]) - hi4(R[0], R[1], S[0], S[1])) // U),
            (lo4(R[0], R[1], S[2], S[3]) + lo4(R[2], R[3], S[0], S[1])) // U, -(-(hi4(R[0], R[1], S[2], S[3]) + hi4(R[2], R[3], S[0], S[1])) // U))
ONE = (U, U, 0, 0)
def powers(P):
    """P^2, P^3, 1 - P^2, 1 + P^2, (1 - P^2) P^3"""
    p2 = mul(P, P); p3 = mul(p2, P); M = sub(ONE, p2); return p2, p3, M, add(ONE, p2), mul(M, p3)
def ef(q, t, Z):
    """the two enclosures of a record in chart t over a box with powers q"""
    p2, p3, M, L, Mp3 = q; s = neg if t[-1] == '-' else (lambda R: R); k = t[:2]
    if k in ('A', 'A1'): return mul(p3, Z[3]), mul(M, Z[4])
    if k in ('B', 'B1'): return Z[3], mul(Mp3, Z[4])
    if k[0] == 'C': return add(s(Z[0]), mul(p2, Z[3])), mul(M, Z[4])
    if k == 'D2': return Z[3], add(s(mul(L, Z[0])), mul(p2, Z[4]))
    if k == 'D1': return Z[3], add(s(mul(L, Z[3])), mul(p2, Z[4]))
    if k == 'T': return Z[3], sub(mul(p2, Z[4]), L)
    raise ValueError(t)
def pack(v): return sum((x + (1 << 95)) << (96 * i) for i, x in enumerate(v))
def unpack(n):
    r = []
    while n: r.append((n & ((1 << 96) - 1)) - (1 << 95)); n >>= 96
    return r
def tree(ix, E):
    """cuts the list ix (data E[i] = (e, f)): order, tree"""
    n = len(ix)
    if n <= 2: return list(ix), ('leaf', n)
    best = None
    for c in range(4):
        a, b = c >> 1, 2 * (c & 1); s = sorted(ix, key=lambda i: E[i][a][b] + E[i][a][b + 1]); lo = [E[i][a][b] for i in s]; hi = [E[i][a][b + 1] for i in s]; pre = []; m = hi[0]
        for v in hi:
            if v > m: m = v
            pre.append(m)
        m = lo[-1]
        for i in range(n - 1, 0, -1):
            if lo[i] < m: m = lo[i]
            if pre[i - 1] < m:
                q = (max(i, n - i), c, i)
                if best is None or q < best[0]: best = (q, m, s)
    if best is None: return list(ix), ('leaf', n)
    (_, c, i), k, s = best; a, b = tree(s[:i], E), tree(s[i:], E); return a[0] + b[0], ('cut', c, k, a[1], b[1])
def z(v): return '(%d)' % v if v < 0 else '%d' % v
def tS(t): return '(.leaf %d)' % t[1] if t[0] == 'leaf' else '(.cut %d %s %s %s)' % (t[1], z(t[2]), tS(t[3]), tS(t[4]))
