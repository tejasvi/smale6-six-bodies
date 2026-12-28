"""whole_numbers.py: the exact arithmetic of the texts, in whole numbers in units 2^-64: rectangles (real from, to, imaginary from, to) for the records of the solutions, intervals (centre, half width) for the constants of a cell."""
import math
D = 1 << 64; O1 = 1 << 100
fl = lambda x: x // D
ce = lambda x: -((-x) // D)


# rectangles
def im(a, b): p = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]); return fl(min(p)), ce(max(p))
def rmul(a, b): r1, r2, i1, i2 = im(a[:2], b[:2]), im(a[2:], b[2:]), im(a[:2], b[2:]), im(a[2:], b[:2]); return (r1[0] - r2[1], r1[1] - r2[0], i1[0] + i2[0], i1[1] + i2[1])
def isq(a):
    x, y = a[0] * a[0], a[1] * a[1]
    return (fl(x), ce(y)) if a[0] >= 0 else (fl(y), ce(x)) if a[1] <= 0 else (0, ce(max(x, y)))
def rsq(a): r1, r2, m = isq(a[:2]), isq(a[2:]), im(a[:2], a[2:]); return (r1[0] - r2[1], r1[1] - r2[0], 2 * m[0], 2 * m[1])
def radd(a, b): return tuple(x + y for x, y in zip(a, b))
def rneg(a): return (-a[1], -a[0], -a[3], -a[2])
def con(n): return (n * D, n * D, 0, 0)
def rz(b): return (b[0] - b[2], b[0] + b[2], b[1] - b[3], b[1] + b[3])


def record(k, line, pc, h, B):
    """the record of one certificate: its box b, the numbers e and f, the rectangles Z; for a pair (kind N, line = the unknown that runs) also the lines V and dl"""
    b = [x for i in range(3) for x in (pc[i] - h[i], pc[i] + h[i])]; P = tuple(b[:4]); Z = [rz(x) for x in B]
    if k != 'N':
        q = rsq(P); q3 = rmul(q, P)
        e = rmul(q3, Z[2]) if k == 'A' else radd(con(1), rmul(q, Z[2])) if k == 'Cp' else radd(con(-1), rmul(q, Z[2])) if k == 'Cm' else Z[2]
        f = rmul(q3, Z[3]) if k == 'B' else radd(con(1), rmul(q, Z[3])) if k == 'D2p' else radd(con(-1), rmul(q, Z[3])) if k == 'D2m' else radd(Z[2], rmul(q, Z[3])) if k == 'D1p' else radd(rneg(Z[2]), rmul(q, Z[3])) if k == 'D1m' else Z[3]
        return dict(b=b, e=e, f=f, Z=Z)
    M = Z[2:7]; V = []; j = 7
    for i in range(5):
        if i == line: V.append((D, D, 0, 0))
        else: V.append(Z[j]); j += 1
    s = Z[11]; m2 = max(abs(s[0]), abs(s[1])) ** 2 + max(abs(s[2]), abs(s[3])) ** 2; a = math.isqrt(m2) + 1; dl = math.isqrt(a * D) + 1; dq = (-dl, dl, -dl, dl); W = [radd(M[i], rmul(dq, V[i])) for i in range(5)]
    return dict(b=b, e=W[0], f=W[1], Z=[Z[0], Z[1]] + W, dl=dl, rest=M + V + [s, (line - O1, -O1, -O1, -O1)])


def q_of(x, n):
    """the n further rectangles of a record: 0, 4 (its numbers times powers of p) or 16 (for a pair also its line)"""
    if n == 0: return []
    P = tuple(x['b'][:4]); P2 = rsq(P); Z = x['Z']; q = [rmul(P, Z[4]), rmul(P, Z[5]), rmul(P, Z[6]), rmul(P2, Z[6])]
    return q if n == 4 else q + x['rest']


# intervals (centre, half width)
S = D
add = lambda a, b: (a[0] + b[0], a[1] + b[1]); sub = lambda a, b: (a[0] - b[0], a[1] + b[1]); dbl = lambda a: (2 * a[0], 2 * a[1])
def mul(a, b): return ((a[0] * b[0]) // S, (abs(a[0]) * b[1] + abs(b[0]) * a[1] + a[1] * b[1]) // S + 2)
csq = lambda a: (sub(mul(a[0], a[0]), mul(a[1], a[1])), dbl(mul(a[0], a[1])))
def iv(l, h): m = (l + h) // 2; return (m, h - m)
def consts(C, A):
    """the constants of a cell: C = its six faces, A = the four faces of the rectangle of the root a2"""
    r2, r3 = iv(C[0], C[1]), iv(C[2], C[3]); a2 = (iv(A[0], A[1]), iv(A[2], A[3])); t0 = C[4] ** 3 // S ** 2; t1 = -((-C[5] ** 3) // S ** 2); one = (S, 0)
    u = [C[0] ** 6 // S ** 5, -((-C[1] ** 6) // S ** 5), C[2] ** 6 // S ** 5, -((-C[3] ** 6) // S ** 5)]; return dict(u=u, r2=r2, r3=r3, r26=iv(u[0], u[1]), r36=iv(u[2], u[3]), t=iv(t0, t1), a2=a2, a22=csq(a2), e0=csq(csq((one, (t0, 0)))), e1=csq(csq((one, (t1, 0)))), t0=t0, t1=t1)
