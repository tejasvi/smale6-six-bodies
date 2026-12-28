NM = ['y0', 'y1', 'y2', 'y3', 'y4', 'y5', 'y6', 'y7', 'y8', 'y9', 'm1', 'm2', 'm3', 'eta']
PROG = []; IX = {n: i for i, n in enumerate(NM)}


def step(name, note, *terms):
    PROG.append((name, note, [(c, [IX[f] for f in t.split()]) for c, t in terms])); IX[name] = 13 + len(PROG)


def stepc(name, note, of):
    PROG.append((name, note, IX[of])); IX[name] = 13 + len(PROG)


ROOT = [('rs', [(1, [9, 13, 13]), (1, [9, 13]), (1, [5, 13]), (-1, [6, 13]), (1, [5])]), ('dr', [(1, [9]), (1, [5]), (-1, [6]), (2, [9, 13])])]
step('e2', 'd0 d2', (1, 'y2'), (-1, ''))
step('e3', 'd0 d3', (1, 'y3'), (-1, ''))
step('W2', 'W02', (-1, 'y9'), (-1, 'y5'), (1, 'y6'), (-1, 'y9 eta'))
step('W3', 'W03', (1, 'y6'), (-1, 'y5'), (-1, 'y9 eta'))
step('X3', 'X03', (1, ''), (1, 'eta'))
step('c', 'm1 d0 d1', (1, 'm1 y0 y1'))
step('C2', 'c X12', (1, 'm3 e3'), (-1, 'y0 y0 eta'))
step('C3', 'c X13', (-1, 'm2 e2'), (-1, 'y0 y0 X3'))
step('G', 'c W01', (-1, 'm2 e2 W2'), (-1, 'm3 e3 W3'))
step('V0', 'L0 of the note times 2/3 W02 W03', (1, 'm2 y2 eta W3'), (1, 'm3 y3 X3 W2'))
step('z2', 'd0 (1 + d1 d2)', (1, 'y0'), (1, 'y1 e2'))
step('z3', 'd0 (1 + d1 d3)', (1, 'y0'), (1, 'y1 e3'))
step('E', 'd0 (u2 + u3)', (1, 'm2 e2'), (1, 'm3 e3'))
step('V1', 'L1 of the note', (1, 'm2 z2 C2 C2 y8'), (1, 'm3 z3 C3 C3 y7'))
step('H1', 'M X1 e3 c G', (-1, 'e3 y4 c c'), (1, 'y0 y0 y4 c c'), (1, 'm2 y3 C2 G'), (-1, 'm2 y2 C2 G'))
stepc('Hc', 'conjugate of H1', 'H1')
step('SC', 'X01 conj X1 times a positive number', (1, 'y4 c c e3 Hc'))
step('H2', 'M X2 y0 y1', (1, 'y0 y1 m3'), (-1, 'y0 y1 eta'), (-1, 'C2'))
step('H3', '- M X3 y0 y1', (1, 'y0 y1 m2'), (1, 'y0 y1 X3'), (1, 'C3'))
step('J0', 'M W0 y0 y1', (1, 'G'), (1, 'y0 y1 m2 W2'), (1, 'y0 y1 m3 W3'))
step('J1', 'M W1 c C2 C3', (-1, 'G C2 C3'), (1, 'c c m2 y7 C3'), (1, 'c c m3 y8 C2'))
step('J2', 'M W2 C2', (1, 'C2 m3 y9'), (-1, 'C2 W2'), (-1, 'm1 c y7'))
step('J3', '- M W3 C3', (1, 'C3 W3'), (1, 'C3 m2 y9'), (1, 'm1 c y8'))
UN = ['x', 'y', 'w0', 'w1', 'q', 's', 'b0', 'b1']
f_ = lambda t: [IX[f] for f in t.split()]
T_ = lambda c, n, d, u: (c, f_(n), f_(d), UN.index(u))
ROWS = [
    ('S', 3, 0, [T_(-3, 'm1', 'c', 'x'), T_(3, '', '', 'y'), T_(3, 'm1', 'c', 'y'), T_(-3, 'y4 c c', 'G G', 'w0'), T_(-3, 'm1 y4 c', 'G G', 'w0'), T_(3, 'y4 c c', 'G G', 'w1'), T_(3, 'm1 y4 c', 'G G', 'w1'), T_(2, 'y4', 'G', 's')]),
    ('Z0', 3, 2, [T_(-2, 'y0 y0 W2 W3', 'V0', 'x'), T_(-3, 'm2 y2 W2 W3', 'V0', 'x'), T_(-3, 'm3 y3 W2 W3', 'V0', 'x'), T_(-2, 'c W2 W3', 'V0', 'y'), T_(-3, 'm2 m3 e2 y3 X3 W2', 'V0', 'q'), T_(3, 'm2 m3 e3 y2 eta W3', 'V0', 'q'), T_(-2, 'y4 c W2 W3', 'V0 G', 's')]),
    ('Z1', 3, 3, [T_(-2, 'c c c y0 y7 y8', 'm1 V1', 'x'), T_(-2, 'm1 y1 y1 c c y0 y7 y8', 'V1', 'y'), T_(-3, 'c c y7 y8 m2 z2', 'V1', 'y'), T_(-3, 'c c y7 y8 m3 z3', 'V1', 'y'), T_(3, 'm2 m3 e3 z2 C2 C2 y8', 'V1', 'q'), T_(-3, 'm2 m3 e2 z3 C3 C3 y7', 'V1', 'q'), T_(2, 'y4 c c c y0 y7 y8', 'm1 V1 G', 's')]),
    ('Z3', 3, 4, [T_(2, 'e3 y9', 'm2 E', 'x'), T_(-3, 'y3 y9', 'm2 E', 'x'), T_(2, 'e3 c y9', 'm2 y0 y0 E', 'y'), T_(-3, 'm1 z3 y9', 'm2 y0 E', 'y'), T_(-3, 'y3 X3 y9', 'm2 E W3', 'w0'), T_(-3, 'm1 z3 C3 C3 y9', 'm2 y0 E y8 c c', 'w1'), T_(-3, 'y3 X3 e2 y9', 'E W3', 'q'), T_(-3, 'm1 z3 C3 C3 e2 y9', 'y0 E y8 c c', 'q'), T_(-3, 'e2 e3', 'y0 y0', 'q')]),
    ('W0', 2, 5, [T_(-3, 'c m2 y2 W2', 'G eta', 'x'), T_(-3, 'c m3 y3 W3', 'G X3', 'x'), T_(-2, 'y0 y0 c', 'G', 'w0'), T_(-3, 'm2 y2 c', 'G', 'w0'), T_(-3, 'm3 y3 c', 'G', 'w0'), T_(-2, 'c c', 'G', 'w1'), T_(3, 'c m2 m3 e3 y2', 'G', 'q'), T_(-3, 'c m2 m3 e2 y3', 'G', 'q'), T_(2, 'c', 'G', 'b0')]),
    ('W01', 2, 7, [T_(-2, '', '', 'b0'), T_(2, 'y0 y0', '', 'w0'), T_(2, 'c', '', 'w0'), T_(3, 'm2 y2', '', 'w0'), T_(3, 'm3 y3', '', 'w0'), T_(3, 'm2 y2 W2', 'eta', 'x'), T_(3, 'm3 y3 W3', 'X3', 'x'), T_(3, 'm1 c c m2 z2 y7', 'y0 C2 C2', 'y'), T_(3, 'm1 c c m3 z3 y8', 'y0 C3 C3', 'y'),
                   T_(2, 'c', '', 'w1'), T_(2, 'm1 m1 y1 y1', '', 'w1'), T_(3, 'm1 m2 z2', 'y0', 'w1'), T_(3, 'm1 m3 z3', 'y0', 'w1'), T_(3, 'm2 m3 e2 y3', '', 'q'), T_(-3, 'm2 m3 e3 y2', '', 'q'), T_(3, 'm1 m2 m3 e2 z3', 'y0', 'q'), T_(-3, 'm1 m2 m3 e3 z2', 'y0', 'q')])]

TH = [('t2', f_('H1'), f_('m1 e3 G H2')), ('t3', f_('H1'), f_('m1 e3 G H3'))]
PS = [('p0', f_('J3 y0 y1'), f_('C3 J0')), ('p1', f_('J3 c C2'), f_('J1')), ('p2', f_('J3 C2'), f_('J2 C3'))]

if __name__ == '__main__':
    for i, (n, note, t) in enumerate(PROG): print(14 + i, n, note, t)
