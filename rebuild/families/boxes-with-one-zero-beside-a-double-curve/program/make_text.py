"""make_text.py LIBRARY OUT MODULE [MODULE ..] : writes the Lean text of every named module EPBT.SK<curve><p or m>.t<number> to OUT/EPBT/SK<curve><p or m>/t<number>.lean
make_text.py --names : prints the names of all modules

data/charts.json            the ten equations of the six charts as straight-line programs
data/tubes_SK<curve><sign>.tsv   one line a file: number, zero, centre of the box, half widths, degrees of the test, the ten coordinates of the zero (real and imaginary parts)
data/head.txt               the comment that stands in every text
"""
import json
import os
import sys
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.dont_write_bytecode = True      # no compiled files beside the program
from certificate import Kernel

sys.set_int_max_str_digits(0)

DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data')
CHARTS = json.load(open(os.path.join(DATA, 'charts.json')))
HEAD = open(os.path.join(DATA, 'head.txt')).read().rstrip('\n')
TABLES, KERNELS = {}, {}
nat = lambda n: 'nat_lit %d' % n
integer = lambda c: 'Int.ofNat (nat_lit %d)' % c if c >= 0 else 'Int.negSucc (nat_lit %d)' % (-c - 1)
pair = lambda q: '[(%s, %s)]' % (nat(q[0]), nat(q[1]))


def line_of(chart, number):
    if chart not in TABLES: TABLES[chart] = {q[0]: q[1:] for q in (l.rstrip('\n').split('\t') for l in open(os.path.join(DATA, 'tubes_%s.tsv' % chart)))}
    return TABLES[chart][number]


def text(module, library):
    top, chart, name = module.split('.'); assert top == 'EPBT' and chart in CHARTS and name[0] == 't', module
    zero, centre, half, setting, root = line_of(chart, name[1:]); centre, half = centre.split(), half.split(); DC, DY, LR, LM = setting = tuple(int(v) for v in setting.split(',')); r = [float(v) for v in root.split()]
    if (chart, setting) not in KERNELS: KERNELS[chart, setting] = Kernel(CHARTS[chart], *setting, library)
    C = KERNELS[chart, setting].cell([float(Fraction(a)) for a in centre], [float(Fraction(a)) for a in half], [complex(r[2 * i], r[2 * i + 1]) for i in range(len(r) // 2)])
    S = ['import EPBK.Ch%sV1' % chart, '', 'set_option autoImplicit false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', '', HEAD.replace('MODULE', module).replace('CURVE', chart[1:-1]).replace('SIGN', '1' if chart[-1] == 'p' else '-1'), '',
         'namespace ' + module, '', 'open EPBX MixTMKitsW192', '', '/-- zero %s, centre %s, half widths %s -/' % (zero, ', '.join(centre), ', '.join(half)),
         'noncomputable def b0 : BC := ⟨[%s], [%s], [%s], [%s], [%s]⟩' % (', '.join('[' + ', '.join('((%d, %d, %d), %s)' % (t[0], t[1], t[2], integer(v)) for t, v in cs) + ']' for cs in C['parameters']),
             ', '.join(nat(a) for a in C['radii']), ', '.join(nat(a) for a in C['sharper']), ', '.join(pair(q) for q in C['centre']), ',\n  '.join('[' + ', '.join(pair(q) for q in row) + ']' for row in C['inverse'])), '',
         'theorem ok0 : chk K%d K%d K%d_lok K%d_lok ts%d ts%d %d %d ch%s b0 = true := by decide +kernel' % (LR, LM, LR, LM, DC, DY, LR, LM, chart), '', 'end ' + module, '', '#print axioms %s.ok0' % module]
    return '\n'.join(S) + '\n'


if __name__ == '__main__':
    if sys.argv[1:] == ['--names']: print('\n'.join('EPBT.%s.t%s' % (c, l.split('\t', 1)[0]) for c in sorted(CHARTS) for l in open(os.path.join(DATA, 'tubes_%s.tsv' % c)))); sys.exit()
    library, out = sys.argv[1], sys.argv[2]
    for module in sys.argv[3:]:
        f = os.path.join(out, *module.split('.')) + '.lean'; os.makedirs(os.path.dirname(f), exist_ok=True); s = text(module, library)
        with open(f, 'w', encoding='utf-8', newline='\n') as h: h.write(s)
