"""leaves.py: the text of one leaf of a tree: the exact test of one kind over one cube of the box.
Kinds: o outside of the region, k first test on the three numbers H, b / c three term test with body 2 / body 3 leading, t / a case tree without / with the matrix, h a hole (done by another box)."""
import math
from fractions import Fraction as FR
import numpy as np
import search as QI, rect as RC, discs as QD
U24 = 1 << 24; IT = list(range(9)) + [21]; REGION = {'Hs_A1': [(1, 264, 0, 0, -1)]}
class Box:
    """polynomials of a box (coefficients [2 i, 2 i + 1][c][b][a], errors), its ends ab"""
    def __init__(s, ab, H, Q): s.ab = ab; s.M = dict(H=H, Q=Q); s.ps = [RC.pr(ab[2 * i], ab[2 * i + 1], 0, -1, 1) for i in range(3)]
    def ev(s, k, sel, lo, hi, Ex):
        """the polynomials sel on the cube [lo, hi] / 2^Ex, centred: value, three slopes, radius (the floors of the Lean evaluation)"""
        A, R = s.M[k]; A = A[sel]; d = A.shape[1] - 1; n = len(sel); X, HX, Y, HY, Z, HZ = lo[0] + hi[0], hi[0] - lo[0], lo[1] + hi[1], hi[1] - lo[1], lo[2] + hi[2], hi[2] - lo[2]; M = 2 ** (Ex + 1); z = lambda: np.zeros(n, np.int64)
        aX, aY, aZ = abs(X) + HX, abs(Y) + HY, abs(Z) + HZ; P = [z(), z(), z(), z(), z()]
        for c in range(d, -1, -1):
            Q = [z(), z(), z(), z()]
            for b in range(d - c, -1, -1):
                v = z(); g = z(); r = z()
                for a in range(d - b - c, -1, -1): v, g, r = v * X // M + A[:, c, b, a], (g * X + v * HX) // M, (np.abs(g) * HX + r * aX) // M + 3
                q0, q1, q2, q3 = Q; Q = [q0 * Y // M + v, q1 * Y // M + g, (q2 * Y + q0 * HY) // M, ((np.abs(q1) + np.abs(q2)) * HY + q3 * aY) // M + 4 + r]
            p0, p1, p2, p3, p4 = P; P = [p0 * Z // M + Q[0], p1 * Z // M + Q[1], p2 * Z // M + Q[2], (p3 * Z + p0 * HZ) // M, ((np.abs(p1) + np.abs(p2) + np.abs(p3)) * HZ + p4 * aZ) // M + 5 + Q[3]]
        w = [p.tolist() for p in P]; return [(w[0][i], w[1][i], w[2][i], w[3][i], w[4][i] + R[sel[i]]) for i in range(n)]
    def rects(s, k, idx, lo, hi, Ex):
        """{i: (centre re, im over 2^40, radius re, im over 2^64)}"""
        w = [(q[0], abs(q[1]) + abs(q[2]) + abs(q[3]) + q[4]) for q in s.ev(k, [x for i in idx for x in (2 * i, 2 * i + 1)], lo, hi, Ex)]; return {i: (w[2 * j][0], w[2 * j + 1][0], w[2 * j][1] * U24, w[2 * j + 1][1] * U24) for j, i in enumerate(idx)}
    def forms(s, idx, lo, hi, Ex):
        """{i: affine form of the output i}"""
        w = s.ev('Q', [x for i in idx for x in (2 * i, 2 * i + 1)], lo, hi, Ex); o = {}
        for j, i in enumerate(idx): a, b = w[2 * j], w[2 * j + 1]; o[i] = (a[0], b[0], a[1], b[1], a[2], b[2], a[3], b[3], QI.up2(a[4], b[4]) + 4)
        return o
z_ = lambda v: '(%d)' % v if v < 0 else '%d' % v
def cs(q, n): return '[%s]' % ', '.join('(%s, %s, 40, %d, %d)' % (z_(q[i][0]), z_(q[i][1]), q[i][2], q[i][3]) if i in q else '(0, 0, 0, 0, 0)' for i in range(n))
def leaf(B, region, E, lo, hi, kind, D=None):
    """text of the leaf of this kind over the cube [lo, hi] / 2^E, or None when the test does not hold; D: corrections of its matrix leaves"""
    if kind == 'h': return '.hole'
    lo_, hi_ = [[p[0] + p[1] * FR(v, 2 ** E) for p, v in zip(B.ps, x)] for x in (lo, hi)]
    if kind == 'o': r = RC.outR(REGION[region], lo_[0], hi_[0], lo_[1], hi_[1], lo_[2], hi_[2]); return None if r is None else '.out %d' % r
    if kind == 'k': return '.hk %s' % cs(B.rects('H', [0, 1, 2], lo, hi, E), 3)
    if kind in 'bc':
        q = B.rects('Q', list(range(9)), lo, hi, E); u = RC.quad([RC.Rec((q[i][0] * U24, q[i][1] * U24, q[i][2], q[i][3])) for i in range(9)], lo_[0], hi_[0], lo_[1], hi_[1], lo_[2], hi_[2])
        return None if not u or u[0].lower() != {'b': 'q2', 'c': 'q3'}[kind] else '.%s %s %s' % (u[0].lower(), cs(q, 9), ' '.join('⟨%s⟩' % ', '.join(RC.q_(v) for v in k) for k in u[1]))
    f = B.forms(IT if kind == 't' else list(range(22)), lo, hi, E); F = [f.get(i) for i in range(22)]; QI.KEEP.clear(); t = QI.find(F, *[QI.ival(B.ps[i], E, lo[i], hi[i], i) for i in range(3)], info={}, hok=kind == 'a')
    if t and D: t = QI.corrected(t, D)
    return '.%s [%s]\n (%s)' % ('qt' if kind == 't' else 'qa', ',\n  '.join(QI.al(f[i]) if i in f else 'Af.zero' for i in range(22)), QI.lean(t)) if t else None
