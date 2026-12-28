#!/usr/bin/env python3
# text.py: the Lean text of a file of cells = a frame with marks, and the numbers that belong at the marks.
#   mark \x01C  the polynomial centre      mark \x01Y  the polynomial inverse
#   mark \x01D  the affine box of the cell: whole-number function of the centre, the radii, the box and three numbers
import math
import re
import sys
import numpy as np

sys.set_int_max_str_digits(0)
WIDTH, N, NC, NY = 96, 10, 84, 35       # a polynomial is ONE integer, 96 binary digits a coefficient, lowest digit = sign
SC = 2 ** 80
HALF, ROOT3 = SC // 2, math.isqrt(3 * SC * SC // 4)
OMEGA = [(SC, 0, 0), (-HALF, ROOT3, 2), (-HALF, -ROOT3, 2)]
PART = re.compile('(\x01C|\x01Y|\x01D.*\n)')
HEAD = re.compile(r'noncomputable def cx : ℤ × ℤ × ℤ := \((.*?)\)\nnoncomputable def hx : ℤ × ℤ × ℤ := \((.*?)\)\n'
                  r'noncomputable def radN : List ℕ := (\[.*?\])\n')


def number(f):
    """the coefficients f (whole numbers below 2^95, as doubles) as one integer"""
    m, s = np.abs(f), np.signbit(f)
    hi = np.floor(m / 2.0 ** 63)
    lo = ((m - hi * 2.0 ** 63).astype(np.uint64) << np.uint64(1)) | s.astype(np.uint64)
    a = np.empty((len(f), 3), dtype='<u4')
    a[:, 0], a[:, 1], a[:, 2] = lo & np.uint64(0xffffffff), lo >> np.uint64(32), hi.astype(np.uint64)
    return int.from_bytes(a.tobytes(), 'little')


def ints(s):
    return [int(x) for x in re.findall(r'-?\d+', s)]


def listing(xs):
    return '[' + ', '.join('(%d)' % x if x < 0 else '%d' % x for x in xs) + ']'


def centre_text(a):
    return ',\n  '.join('[(%d, %d)]' % (number(a[l, 0]), number(a[l, 1])) for l in range(N)) + ']\n'


def inverse_text(a):
    return ',\n  '.join('[' + ', '.join('[(%d, %d)]' % (number(a[i, j, 0]), number(a[i, j, 1])) for j in range(N)) + ']'
                        for i in range(N)) + ']\n'


def box_text(cen, rad, cx, hx, k0, li):
    """constant parts, linear parts and radii of the unknowns, the parameters, a cube root of one and a ratio"""
    cr, ci, rr, ri, vr, vi = [], [], [], [], [], []
    for j in range(N):
        for p, (c, r, v) in enumerate(((cr, rr, vr), (ci, ri, vi))):
            f = [int(x) for x in cen[j, p]]
            c.append(f[0] << 16)
            v.append([f[1] << 16, f[2] << 16, f[3] << 16])
            r.append((rad[N * p + j] + sum(abs(x) for x in f[4:])) << 16)
    for b in range(3):
        cr.append(cx[b] << 16)
        ci.append(0)
        rr.append(0)
        ri.append(0)
        vr.append([hx[b] << 16 if t == b else 0 for t in range(3)])
        vi.append([0, 0, 0])
    o = OMEGA[k0]
    cr += [o[0], li[0]]
    ci += [o[1], 0]
    rr += [0, li[1]]
    ri += [o[2], 0]
    vr += [[0, 0, 0]] * 2
    vi += [[0, 0, 0]] * 2
    one = '  %s := fun j => (%s : List Int).getD j 0\n'
    return (one % ('cR', listing(cr)) + one % ('cI', listing(ci))
            + '  V := fun a t => ((%s : List (List Int)).getD a []).getD t 0\n' % ('[' + ', '.join(map(listing, vr + vi)) + ']')
            + one % ('rR', listing(rr)) + one % ('rI', listing(ri)))


def join(frame, numbers):
    """frame + numbers (one row a cell: centre, then inverse) -> text"""
    out, k, cen, head = [], -1, None, None
    for s in PART.split(frame):
        if s == '\x01C':
            k += 1
            cen = numbers[k][:2 * N * NC].reshape(N, 2, NC)
            for head in HEAD.finditer(out[-1]):
                pass
            out.append(centre_text(cen))
        elif s == '\x01Y':
            out.append(inverse_text(numbers[k][2 * N * NC:].reshape(N, N, 2, NY)))
        elif s[:2] == '\x01D':
            a = [int(x) for x in s[2:].split()]
            out.append(box_text(cen, ints(head.group(3)), ints(head.group(1)), ints(head.group(2)), a[0], (a[1], a[2])))
        else:
            out.append(s)
    return ''.join(out)
