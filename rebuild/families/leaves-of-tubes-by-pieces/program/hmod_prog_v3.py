import hmod_prog_v1 as P1
from hmod_prog_v1 import *
from collections import Counter
PROG = list(P1.PROG); IX = dict(P1.IX); P1_LEN = len(P1.PROG)


def step(name, note, *terms):
    PROG.append((name, note, [(c, [IX[f] for f in t.split()]) for c, t in terms])); IX[name] = 13 + len(PROG)


step('V2', 'N1', (1, 'm2 z2 y7 C3 C3'), (1, 'm3 z3 y8 C2 C2'))
step('a1', 'm1 (1 + d0 d1)', (1, 'm1'), (1, 'c'))
step('A0', '2 (u0^2 + E0)', (2, 'y0 y0'), (3, 'm2 y2'), (3, 'm3 y3'))
step('A2', '2 (u0 (u0 + u1) + E0)', (1, 'A0'), (2, 'c'))
step('A4', '2 d0 (u1^2 + E1)', (2, 'm1 m1 y1 y1 y0'), (3, 'm1 m2 z2'), (3, 'm1 m3 z3'))
step('A3', '2 d0 (u1 (u0 + u1) + E1)', (1, 'A4'), (2, 'c y0'))
step('P0', 'q in Z0', (1, 'e2 y3 X3 W2'), (-1, 'e3 y2 eta W3'))
step('PP', 'q in Z1', (1, 'e2 z3 C3 C3 y7'), (-1, 'e3 z2 C2 C2 y8'))
step('Z4', 'd0^2 (1 + d2 d3)', (1, 'y0 y0'), (1, 'e2 e3'))
step('K3', 'pivot of Z3', (1, 'Z4 E y8 c c'), (1, 'm1 z3 C3 C3 e2 y0 y9'))
B_LEN = len(PROG)
step('DL', 'determinant of the pair x, w1', (9, 'm1 c V0 V2'), (-2, 'A2 W2 W3 y0 C2 C2 C3 C3'))
step('PA', 'q in Z0, mirror', (1, 'e2 y3 W3 eta'), (-1, 'e3 y2 W2 X3'))
step('KA', 'pivot of Z3, mirror', (1, 'Z4 E y9 C3 C3'), (1, 'm1 z3 y8 c c e2 y0'))
step('QA', 'q in Z1, mirror', (1, 'e2 z3 y8 C2 C2'), (-1, 'e3 z2 y7 C3 C3'))
f_ = lambda t: [IX[f] for f in t.split()]


def T_(c, n, d, u):

    a, b = Counter(n.split()), Counter(d.split()); k = a & b; a, b = a - k, b - k; so = lambda q: [f for f in sorted(q.elements(), key=lambda t: IX[t])]; return (c, [IX[f] for f in so(a)], [IX[f] for f in so(b)], UN.index(u))


yy = 'y0 y0 y9 y8 c c'
ROWS = [
    ('S', 3, 0, [T_(3, '', '', 'y'), T_(-3, 'y4 c c', 'G G', 'w0'), T_(3, 'y4 c c', 'G G', 'w1'), T_(2, 'y4 c', 'a1 G', 's')]),
    ('Z0', 3, 2, [T_(-1, 'A0 W2 W3', 'V0', 'x'), T_(-2, 'c W2 W3', 'V0', 'y'), T_(-3, 'm2 m3 P0', 'V0', 'q'), T_(-2, 'y4 c W2 W3', 'V0 G', 's')]),
    ('Z1', 3, 3, [T_(-2, 'c c c y0 y7 y8', 'm1 V1', 'x'), T_(-1, 'c c y7 y8 A4', 'm1 V1', 'y'), T_(-3, 'm2 m3 PP', 'V1', 'q'), T_(2, 'y4 c c c y0 y7 y8', 'm1 V1 G', 's')]),
    ('Z3', 3, 4, [T_(2, 'e3 ' + yy, 'm2 K3', 'x'), T_(-3, 'y3 ' + yy, 'm2 K3', 'x'), T_(2, 'e3 c y9 y8 c c', 'm2 K3', 'y'), T_(-3, 'm1 z3 y0 y9 y8 c c', 'm2 K3', 'y'), T_(-3, 'y3 X3 ' + yy, 'm2 W3 K3', 'w0'), T_(-3, 'm1 z3 C3 C3 y0 y9', 'm2 K3', 'w1'), T_(-3, 'y3 X3 e2 ' + yy, 'W3 K3', 'q')]),
    ('W0', 2, 5, [T_(-3, 'c m2 y2 W2', 'G eta', 'x'), T_(-3, 'c m3 y3 W3', 'G X3', 'x'), T_(-1, 'A0 c', 'G', 'w0'), T_(-2, 'c c', 'G', 'w1'), T_(-3, 'c m2 m3 y2', 'G', 'q'), T_(3, 'c m2 m3 y3', 'G', 'q'), T_(2, 'c', 'G', 'b0')]),
    ('W01', 2, 7, [T_(-2, '', '', 'b0'), T_(1, 'A2', '', 'w0'), T_(3, 'm2 y2 W2', 'eta', 'x'), T_(3, 'm3 y3 W3', 'X3', 'x'), T_(3, 'm1 c c V2', 'y0 C2 C2 C3 C3', 'y'), T_(1, 'A3', 'y0', 'w1'), T_(3, 'm2 m3 y2', '', 'q'), T_(-3, 'm2 m3 y3', '', 'q'), T_(3, 'm1 m2 m3 y2', '', 'q'), T_(-3, 'm1 m2 m3 y3', '', 'q')])]
TA = [(1, 'A0', '', 'w0'), (3, 'm2 m3 y2', '', 'q'), (-3, 'm2 m3 y3', '', 'q'), (2, 'y4 c', 'G', 's'), (-2, '', '', 'b0')]
TB = [(1, 'A3', 'y0', 'y'), (3, 'm2 y2 W2', 'eta', 'w0'), (3, 'm3 y3 W3', 'X3', 'w0'), (3, 'm2 m3 PA', 'eta X3', 'q'), (3, 'm1 m2 m3 c c QA', 'y0 C2 C2 C3 C3', 'q')]
mul = lambda k, n, d, L: [T_(k * c, n + ' ' + a, d + ' ' + b, u) for c, a, b, u in L]
ROWSA = [
    ('AS', 3, 2, [T_(3, '', '', 'w1'), T_(-3, 'y4 c c', 'G G', 'x'), T_(3, 'y4 c c', 'G G', 'y'), T_(2, 'y4 c', 'a1 G', 's')]),
    ('AZ0', 2, 5, [T_(-1, 'A0 c', 'G', 'x'), T_(-2, 'c c', 'G', 'y'), T_(-3, 'c m2 y2 W2', 'G eta', 'w0'), T_(-3, 'c m3 y3 W3', 'G X3', 'w0'), T_(-3, 'c m2 m3 PA', 'G eta X3', 'q')]),
    ('AZ3', 3, 4, [T_(2, 'e3 y0 y0 C3 C3', 'm2 KA', 'x'), T_(-3, 'y3 y0 y0 C3 C3', 'm2 KA', 'x'), T_(2, 'e3 c C3 C3', 'm2 KA', 'y'), T_(-3, 'm1 z3 y0 C3 C3', 'm2 KA', 'y'), T_(-3, 'y3 W3 y0 y0 C3 C3', 'm2 X3 KA', 'w0'), T_(-3, 'm1 z3 y8 c c y0', 'm2 KA', 'w1'), T_(-3, 'y3 W3 e2 y0 y0 C3 C3', 'X3 KA', 'q')]),
    ('AW1', 2, 7, [T_(2, 'c', '', 'w0'), T_(1, 'A4', 'y0', 'w1'), T_(-2, 'y4 c', 'G', 's'), T_(3, 'm1 V1', 'y0 c c y7 y8', 'y'), T_(3, 'm1 m2 m3 y2', '', 'q'), T_(-3, 'm1 m2 m3 y3', '', 'q')]),
    ('AX', 1, 0, mul(-3, 'm1 c V2 W2 W3', 'DL', TA) + mul(2, 'W2 W3 y0 C2 C2 C3 C3', 'DL', TB)),
    ('AY', 1, 3, mul(-3, 'V0 y0 C2 C2 C3 C3', 'c DL', TB) + mul(1, 'A2 W2 W3 y0 C2 C2 C3 C3', 'c DL', TA))]
THA = [('a0', f_('J1'), f_('m1 C2 C3 J0')), ('a2', f_('J1'), f_('c C3 J2')), ('a3', f_('J1'), f_('c C2 J3'))]

if __name__ == '__main__':
    for i, (n, note, t) in enumerate(PROG[P1_LEN:]): print(14 + P1_LEN + i, n, note, t)
    for R in (ROWS, ROWSA): print([(n, len(t)) for n, p, u, t in R])
