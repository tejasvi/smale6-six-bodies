"""one of the programs behind write_sides.py; README.md says what they do"""
from prog_v1 import add, sub, mul, neg, inv, cub, SIGNS, NF
import prog_v4 as P4_
from prog_v4 import q_, cub3
INPUTS = ['u', 'iu', 'C', 't', 'a2', 'ia2', 'be', 'ib', 'e1', 'f', 'x23', 'D1', 'D2', 'D3', 'zt']
L = []
for n, e in P4_.L:
    if n == 'hx': continue
    if n == 'kp': continue
    if n == 'Cb3':
        L += [('Chx', neg(add('u', 'ex'))), ('Cb3', mul('Chx', 'ff')), ('ub', mul('ee', sub(mul('Cb3', 'Dy'), mul('u', 'A2')))), ('kb', sub('ub', 'u')), ('ku7', add(mul('ub', add('ee', 1)), mul(mul(mul('Cb3', 'A3'), 'Dy'), mul('ee', 'ff'))))]; continue
    if n == 'rB': L.append(('rB', mul(sub(mul('Chx', 'be2'), mul('ex', 'x25')), '3rd'))); continue
    if n == 'rC': L.append(('rC', mul(neg(add(add(mul('u', mul('C', 'P1')), mul('m', mul('ex', 'x25'))), mul('C', add(mul(2, 'iM'), mul('oC', 'P3'))))), '3rd'))); continue
    if n == 'f7': continue
    if n == 'b7': L.append(('b7', sub(sub(mul(mul('w2', 'w'), 'ku7'), mul('u', 'dv3')), mul(mul('Cb3', 'ff'), 'ddn')))); continue
    L.append((n, e))
OKC, OKA, OKB = P4_.OKC, P4_.OKA, P4_.OKB
