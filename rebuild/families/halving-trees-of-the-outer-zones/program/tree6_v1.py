"""Exact twin of the tree checker HE4B.E4TreeV2 and the encoder of its bit stream."""
import sys
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import leaf6mirror_v1 as L5

U = 1 << 32


def encode(tree):
    out = []  # list of (value, width)

    def rec(n):
        if n[0] == 'S':
            out.append((0, 1)); out.append((n[1], 3)); rec(n[2]); rec(n[3])
        elif n[0] == 'T':
            out.append((0, 1)); out.append((6, 3)); rec(n[1])
        elif n[0] == 'Y':
            out.append((1, 1)); out.append((0, 2)); out.append((n[1], 128))
        elif n[0] == 'E':
            out.append((1, 1)); out.append((1, 2))
        elif n[0] == 'O':
            out.append((1, 1)); out.append((3, 2)); out.append((n[1], 4))
        else:
            raise ValueError(n)
    rec(tree)
    v = 0; pos = 0
    for val, w in out:
        assert 0 <= val < (1 << w)
        v |= val << pos; pos += w
    return v, pos


def child(box, d, up):
    b = [list(p) for p in box]
    C, H = b[d]
    h2 = H >> 1
    b[d] = [C + h2 if up else C - h2, h2]
    return [tuple(p) for p in b]


def to_t(box):
    (C0, H0), (C1, H1) = box[0], box[1]
    return [(C0, H0), (C1 - C0, H1 + H0)] + list(box[2:])


def out_check(box, tc, code):
    (C0, H0), (C1, H1) = box[0], box[1]
    x2lo = C0 - H0; x2hi = C0 + H0; lo1 = C1 - H1; hi1 = C1 + H1
    if tc:
        x3lo = x2lo + lo1; x3hi = x2hi + hi1; tlo = lo1; thi = hi1
    else:
        x3lo = lo1; x3hi = hi1; tlo = lo1 - x2hi; thi = hi1 - x2lo
    if code == 0:
        return 4 * x2hi <= tlo if tc else 5 * x2hi <= x3lo
    if code == 1:
        return x3hi <= 10 * U
    if code == 2:
        return 15 * U < x2lo
    if code == 3:
        return x2hi <= 226492416
    if code == 4:
        return thi <= 51380224
    if code == 5:
        return 10 * U <= x2lo and 36 * thi <= x2lo
    if code == 6:
        return 9 * U <= x2lo and 40 * thi <= x2lo
    if code == 7:
        return x2hi <= U // 8 and x3hi <= 62277025792
    if code == 8:
        return x2hi <= 2 * U
    if code == 9:
        return 75 * U <= x3lo
    if code == 10:
        return 60 * U <= tlo
    return False


def check(tree, box, tc, ext=None):
    """mirror of chk: True iff every leaf passes and every split is legal (ext consumed in preorder)."""
    ext = list(ext or [])

    def rec(n, b, tc):
        if n[0] == 'S':
            d = n[1]
            H = b[d][1]
            if not (H > 0 and H % 2 == 0):
                return False
            return rec(n[2], child(b, d, False), tc) and rec(n[3], child(b, d, True), tc)
        if n[0] == 'T':
            if tc:
                return False
            return rec(n[1], to_t(b), True)
        if n[0] == 'Y':
            return L5.leaf_yf6(b, tc, n[1])
        if n[0] == 'E':
            if not ext:
                return False
            tc2, b2 = ext.pop(0)
            return tc2 == tc and [tuple(p) for p in b2] == [tuple(p) for p in b]
        if n[0] == 'O':
            return out_check(b, tc, n[1])
        return False
    return rec(tree, [tuple(p) for p in box], tc)


def yf_leaf(box, tc, prefer_cap=False):
    """a YF leaf for box (first passing code per mask; CAP preferred if asked), or None if some mask fails."""
    ok, st = L5.leaf_status6(box, tc)
    if not ok or not all(st):
        return None
    p = 0
    for m, cs in enumerate(st):
        c = 8 if (prefer_cap and 8 in cs) else cs[0]
        p += c << (4 * m)
    return ('Y', p)


def blit(box):
    rl = lambda v: '⟨%d, %d⟩' % (max(v, 0), max(-v, 0))
    (C0, H0), (C1, H1), (C2, H2), (C3, H3), (C4, H4), (C5, H5) = box
    return '⟨%s, %s, %s, %s, %s, %s, %d, %d, %d, %d, %d, %d⟩' % (rl(C0), rl(C1), rl(C2), rl(C3), rl(C4), rl(C5), H0, H1, H2, H3, H4, H5)


def count_nodes(tree):
    if tree[0] == 'S':
        return 1 + count_nodes(tree[2]) + count_nodes(tree[3])
    if tree[0] == 'T':
        return 1 + count_nodes(tree[1])
    return 1
