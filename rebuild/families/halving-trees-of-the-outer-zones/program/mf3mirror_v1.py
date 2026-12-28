"""Exact twin of the third version of the same test."""
#!/usr/bin/env python3
import sys
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from mf2mirror_v1 import (balls, okL, modHi, modLo, hiOf, loOf, nsub, killB, ONE, box_from)  # noqa: E402


def bnd3(box):
    q = balls(box)
    k = dict(ah=modHi(q['L02']), al=modLo(q['L02']), bh=modHi(q['L12']), bl=modLo(q['L12']),
             ch=modHi(q['L03']), cl=modLo(q['L03']), dh=modHi(q['L13']), dl=modLo(q['L13']),
             eh=modHi(q['L23']), el=modLo(q['L23']),
             d0h=hiOf(q['d0']), d0l=loOf(q['d0']), d1h=hiOf(q['d1']), d1l=loOf(q['d1']),
             d3l=loOf(q['d3']), Bl0=loOf(q['B']), tl=q['tl'], x2h=q['x2h'])
    f = dict(a=okL(q['L02']), b=okL(q['L12']), c=okL(q['L03']), d=okL(q['L13']), e=okL(q['L23']))
    return k, f


def lomax(ul, uh, vl, vh, uok, vok):
    return max(nsub(ul, vh) if vok else 0, nsub(vl, uh) if uok else 0)


def killB3(k, f, code):
    g = lambda n: k[n]
    if code == 1:
        return f['b'] and f['c'] and f['e'] and killB(k, 1)
    if code == 2:
        return f['a'] and f['d'] and f['e'] and killB(k, 2)
    if code == 3:
        return f['b'] and f['d'] and (g('bh') + g('dh')) * g('d0h') < lomax(g('al'), g('ah'), g('cl'), g('ch'), f['a'], f['c']) * g('d1l')
    if code == 4:
        return f['a'] and f['c'] and (g('ah') + g('ch')) * g('d1h') < lomax(g('bl'), g('bh'), g('dl'), g('dh'), f['b'], f['d']) * g('d0l')
    if code == 5:
        return (f['c'] and f['e'] and f['a'] and f['d'] and
                (ONE + g('ch')) * (g('eh') + g('ah')) * g('d1h') <
                nsub(ONE, g('dh')) * lomax(g('el'), g('eh'), g('bl'), g('bh'), f['e'], f['b']) * g('d0l'))
    if code == 6:
        return (f['d'] and f['e'] and f['b'] and f['c'] and
                (ONE + g('dh')) * (g('eh') + g('bh')) * g('d0h') <
                nsub(ONE, g('ch')) * lomax(g('el'), g('eh'), g('al'), g('ah'), f['e'], f['a']) * g('d1l'))
    if code == 7:
        return (f['b'] and f['e'] and f['d'] and f['a'] and
                (ONE + g('bh')) * (g('eh') + g('dh')) * g('d0h') <
                nsub(ONE, g('ah')) * lomax(g('el'), g('eh'), g('cl'), g('ch'), f['e'], f['c']) * g('d1l'))
    if code == 8:
        return (f['a'] and f['e'] and f['c'] and f['b'] and
                (ONE + g('ah')) * (g('eh') + g('ch')) * g('d1h') <
                nsub(ONE, g('bh')) * lomax(g('el'), g('eh'), g('dl'), g('dh'), f['e'], f['d']) * g('d0l'))
    if code in (9, 10):
        return f['a'] and f['b'] and f['c'] and f['d'] and killB(k, code)
    return False


ORDER = (1, 2, 10, 9, 3, 4, 7, 8, 5, 6)


def first_kill3(box):
    k, f = bnd3(box)
    for c in ORDER:
        if killB3(k, f, c):
            return c
    return 0


def all_kills3(box):
    k, f = bnd3(box)
    return [c for c in range(11) if killB3(k, f, c)]


if __name__ == '__main__':
    xh = (0.03125, 0.03125)
    tests = {
        'W3 pole +i (r .02), W2 [2,2.5]x[-1,-.5]': ((2.25, -0.75, 0.0, 1.0), (0.25, 0.25, 0.02, 0.02)),
        'W3 pole +i (r .1), W2 [2,2.5]x[-1,-.5]': ((2.25, -0.75, 0.0, 1.0), (0.25, 0.25, 0.1, 0.1)),
        'W3 pole +i (r .1), W2 [-3,-2]x[2,3]': ((-2.5, 2.5, 0.0, 1.0), (0.5, 0.5, 0.1, 0.1)),
        'same-pole corner W2 ~ W3 ~ i': ((0.15, 1.15, 0.0, 1.0), (0.05, 0.05, 0.02, 0.02)),
        'W2 pole -i (r .02), W3 [1,1.5]x[2,2.5]': ((0.0, -1.0, 1.25, 2.25), (0.02, 0.02, 0.25, 0.25)),
        'W2 pole -i (r .1), W3 [1,1.5]x[2,2.5]': ((0.0, -1.0, 1.25, 2.25), (0.1, 0.1, 0.25, 0.25)),
        'collision W2 ~ W3 ~ 1.5+2i (h .025)': ((1.525, 2.025, 1.525, 2.025), (0.025, 0.025, 0.025, 0.025)),
        'collision W2 ~ W3 ~ -3+0.5i (h .025)': ((-3.0, 0.5, -3.0, 0.5), (0.025, 0.025, 0.025, 0.025)),
        'collision near 0: W2 ~ W3 ~ 0.2+0.1i': ((0.2, 0.1, 0.2, 0.1), (0.02, 0.02, 0.02, 0.02)),
        'Z4-M: W3 pole +i (r .1), W2 [6,8]x[2,4]': ((7.0, 3.0, 0.0, 1.0), (1.0, 1.0, 0.1, 0.1)),
        'Z4-M: W2 pole -i (r .1), W3 [-9,-7]x[5,7]': ((0.0, -1.0, -8.0, 6.0), (0.1, 0.1, 1.0, 1.0)),
        'Z4-M collision W2 ~ W3 ~ 6+3i (h .1)': ((6.0, 3.0, 6.0, 3.0), (0.1, 0.1, 0.1, 0.1)),
    }
    for xx in ((8.03125, 12.03125), (4.03125, 12.03125), (12.03125, 30.03125)):
        print('x =', xx)
        for name, (c, h) in tests.items():
            b = box_from((xx[0], xx[1]) + c, xh + h)
            print('  %-45s %s' % (name, all_kills3(b)))
