"""rest.py: the last small files of a piece: AL2E3XK (its strip holds no solution of a certain kind), E3UH (its place in the escape slot), E3UP80 (lists of pieces with their boxes in units of 2^-80)"""
import os
from fractions import Fraction
SC = 1 << 36; HERE = os.path.dirname(os.path.abspath(__file__)); head = lambda f: open(os.path.join(HERE, 'heads', f + '.txt'), encoding='utf-8').read()
def fill(s, **v):
    for k, x in v.items(): s = s.replace('%' + k + '%', str(x))
    return s
ends = lambda x2, y: dict(zip(('QX0', 'QX1', 'QY0', 'QY1'), (Fraction(v, SC) for v in (*x2, *y))))
ZERO = (('H2E3HSoundV1', 'H2E3HSoundV2'), ('H2E3HKernelV1', 'H2E3HKernelV2'), ('H2E3HK H2E3HSound', 'H2E3HK H2E3HK2 H2E3HSound2'), ('checkE3HTree ', 'checkE3HTree0 '), ('e3h_kill_of_chart ', 'e3h_kill_of_chart0 '))     # where x2 begins at 0 the test has another form
def strip_kill(box, own, x2, y, c):
    s = head('strip_kill')
    for a, b in ZERO if x2[0] == 0 else (): s = s.replace(a, b)
    return fill(s, SET='E3UK' + box if own else 'AL2E3B%sV1' % box, BOX=box, X0=x2[0], X1=x2[1], Y0=y[0], Y1=y[1], C=c, **ends(x2, y))
def slot(box, form, x2, y, c): r = SC // c; E = ends(x2, y); return fill(head('slot%d' % form), BOX=box, R='1 / %d' % r, LEMMA='mem_rect_of_norm' + ('' if r == 256 else str(r)), **E, **{'S' + k[1:]: str(v).replace('/', ' / ') for k, v in E.items()})
def restated(name, nodes, script='e3union1, py/e3u_pf80_emit_v1.py', more=()):
    """nodes: (box, node, curve, x2, y)"""
    M = 'E3UP80_' + name; L = ['import ' + m for m in more] + ['import E3U_' + n[0] for n in nodes] + ['', 'set_option autoImplicit false', '', "/-! %s (%s): consumer-form restatements of %d E3 union nodes (`E3U_<TAG>.pieceFacts`) with the box as" % (M, script, len(nodes)),
        "Int / HpureTM3SoundV3.scR (2^80), the form of p1cls5's `P1CLS5.Esc.E1AsmV1.escOf` hX slot. Standard axioms only. -/", '', 'noncomputable section', '', 'namespace ' + M, '', 'theorem scR80 : HpureTM3SoundV3.scR = (1208925819614629174706176 : ℝ) := by', '  norm_num [HpureTM3SoundV3.scR, L8B.F1.Iv.SC]', '']
    at = lambda v: '(((%d : Int) : ℝ) / HpureTM3SoundV3.scR)' % (v << 44)
    for box, node, curve, x2, y in nodes:
        V = (*x2, *y); q = [Fraction(v, SC) for v in V]
        L += ['/-- node %s (%s): box [%s, %s] x [%s, %s] -/' % (node, curve, *q), 'theorem pf80_%s : HpZ1.StripCellKitV1.PieceFacts %s %s' % (box, at(V[0]), at(V[1])), '    %s %s E3U_%s.piece := by' % (at(V[2]), at(V[3]), box)]
        L += ['  have e%d : %s = (%s : ℝ) := by rw [scR80]; norm_num' % (k, at(v)[1:-1], q[k]) for k, v in enumerate(V)] + ['  rw [e0, e1, e2, e3]', '  exact E3U_%s.pieceFacts' % box, '']
    return '\n'.join(L + ['end ' + M, '', 'end', ''] + ['#print axioms %s.pf80_%s' % (M, n[0]) for n in nodes]) + '\n'
