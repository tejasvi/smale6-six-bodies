"""Exact twin of HE2B.MF.DefsV6, both charts."""
#!/usr/bin/env python3
import sys
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from mf2mirror_v1 import nsub  # noqa: E402
from mf3mirror_v1 import killB3  # noqa: E402
from mf4mirror_v1 import balls4, phaseB  # noqa: E402
from mf5mirror_v1 import coneB5  # noqa: E402


def toX(box):
    c0, c1, c2, c3, c4, c5, h0, h1, h2, h3, h4, h5 = box
    return (c0, (c0[0] + c1[0], c0[1] + c1[1]), c2, c3, c4, c5, h0, h0 + h1, h2, h3, h4, h5)


def tlOfT(box):
    c1, h1 = box[1], box[7]
    return nsub(c1[0] << 8, (c1[1] + h1) << 8)


def qkf(tc, box):
    bx = toX(box) if tc else box
    q, k, f = balls4(bx)
    if tc:
        k = dict(k)
        k['tl'] = tlOfT(box)
    return q, k, f


def mfok6(tc, box, code):
    q, k, f = qkf(tc, box)
    if code <= 10:
        return killB3(k, f, code)
    if code <= 26:
        return phaseB(q, k, f, code)
    return coneB5(q, k, f, code)


ORDER6 = (1, 2, 10, 9, 3, 4, 7, 8, 5, 6) + tuple(range(31, 47))


def first_kill6(tc, box):
    q, k, f = qkf(tc, box)
    for c in ORDER6:
        if c <= 10:
            if killB3(k, f, c):
                return c
        elif coneB5(q, k, f, c):
            return c
    return 0
