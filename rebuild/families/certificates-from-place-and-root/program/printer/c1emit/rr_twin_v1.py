"""Rectangles with whole numbers over 2^64: the arithmetic of the Lean file C2R.RectV1, number for number."""
from math import isqrt
U = 1 << 64
fl = lambda n: n // U
ce = lambda n: -((-n) // U)
lo4 = lambda a, b, c, d: min(a * c, a * d, b * c, b * d)
hi4 = lambda a, b, c, d: max(a * c, a * d, b * c, b * d)
add = lambda R, S: (R[0] + S[0], R[1] + S[1], R[2] + S[2], R[3] + S[3])
neg = lambda R: (-R[1], -R[0], -R[3], -R[2])
sub = lambda R, S: add(R, neg(S))
ONE = (U, U, 0, 0)
def mul(R, S):
    return (fl(lo4(*R[:2], *S[:2]) - hi4(*R[2:], *S[2:])), ce(hi4(*R[:2], *S[:2]) - lo4(*R[2:], *S[2:])), fl(lo4(*R[:2], *S[2:]) + lo4(*R[2:], *S[:2])), ce(hi4(*R[:2], *S[2:]) + hi4(*R[2:], *S[:2])))
def sqI(a, b):
    if 0 <= a: return fl(a * a), ce(b * b)
    if b <= 0: return fl(b * b), ce(a * a)
    return 0, ce(max(a * a, b * b))
def nI(R):
    x, y = sqI(*R[:2]), sqI(*R[2:]); return x[0] + y[0], x[1] + y[1]
no0 = lambda R: 0 < R[0] or R[1] < 0 or 0 < R[2] or R[3] < 0
rOf = lambda b: (b[0] - b[2], b[0] + b[2], b[1] - b[3], b[1] + b[3])
aR = lambda pc, h: (pc[0] - h[0], pc[0] + h[0], pc[1] - h[1], pc[1] + h[1])
mxA = lambda R: max(abs(v) for v in R)
def invOK(R, v1, v2, d):
    if not (0 < nI(R)[0] and 0 <= d): return False
    e = mxA(sub(ONE, mul((v1, v1, v2, v2), R))); return 2 * (e * e) * U <= d * d * nI(R)[0]
def inv(R):
    """centre and half width of 1 / z over R as invOK takes them, or None"""
    n = nI(R)[0]
    if n <= 0: return None
    x, y = (R[0] + R[1]) // 2, (R[2] + R[3]) // 2; q = x * x + y * y; v1, v2 = x * U * U // q, -y * U * U // q
    e = mxA(sub(ONE, mul((v1, v1, v2, v2), R))); d = isqrt(2 * e * e * U // n) + 1
    while not invOK(R, v1, v2, d): d += max(1, d >> 40)
    return v1, v2, d
# ---- records ----
posB = lambda B: B[1][0] - B[1][2] > 0 and B[2][0] - B[2][2] > 0
def box1(pc, h):
    P = aR(pc, h); P2 = mul(P, P); return no0(sub(ONE, P2)) and no0(add(ONE, P2))
def recLA1(pc, h, B):
    """C2J.C1.recLA1 (A1 across E = 0): list of the conditions that fail"""
    return [n for n, ok in (('posB', posB(B)), ('len', len(B) == 8), ('box', box1(pc, h)), ('f', no0(rOf(B[4])))) if not ok]
