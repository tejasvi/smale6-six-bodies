"""make_text.py MODULE OUT: writes the Lean text of MODULE to OUT/<its path>.lean, and with it the other nine texts of the same box.

The name of a file is all that is needed: NPKSE.<chart><class><c1>x<c2>x<c3>x<h1>x<h2>x<h3>r<root><part>. The six fractions (11o128 is 11/128, m5o32 is -5/32)
are the centre and the half widths of a box of three parameters in one of five charts. Three programs make the texts of the box:
  start/start_values.py            start values: 24 approximate solutions at the centre of the box, 12 beside each of two roots
  records/lp1_gen_box_v12.py       the record: a certified tube around every solution over the whole box, and the tests that tell them apart
  texts/emit_tab_leaf_ns_v5.py     five Lean texts for each root, out of the record
The record stays in OUT/.records, so that the other texts of a box need no second search.

The last digits of the search depend on the order in which sums are taken. data/forms.tsv names for every box one of two orders: a and b have that of a matrix library on a
processor with AVX-512, d the one with AVX2. tubes.c holds both and gives them on every processor. If this machine's compiler changes the arithmetic, the program says so and ends
with code 3."""
import os
import re
import subprocess
import sys
from fractions import Fraction

H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, H)
import steps  # noqa: E402
CHARTS = {'Tk': ('TE', 'te', 'D3PTMTabE2TV1', 'cTE'), 'Vp': ('VpEp', 'vp', 'D3PTMTabE2VppV2', 'cVpEpk78'), 'Vm': ('VpEm', 'vp', 'D3PTMTabE2VpmV2', 'cVpEmk78'),
          'Sp': ('VpSp', 'vps', 'D3PTMTabE2VpSpV1', 'cVpSp'), 'Sm': ('VpSm', 'vps', 'D3PTMTabE2VpSmV1', 'cVpSm')}

ORDER = {'a': '0', 'b': '0', 'd': '1'}


def form_of(stem):
    with open(os.path.join(os.path.dirname(H), 'data', 'forms.tsv')) as f:
        for line in f:
            if line.startswith(stem + '\t'):
                return line.rstrip('\n').split('\t')[1]
    sys.exit('%s: no such box in data/forms.tsv' % stem)


def image(chart, t, a, b):
    """the centre of the box in the parameters of the equations: (t, m2, s)"""
    m = (1 - t ** 3) / 2
    return {'TE': (t, m + b ** 6 * a, b), 'VpEp': (t, m + a ** 6, a * b), 'VpEm': (t, m - a ** 6, a * b),
            'VpSp': (t, m + a ** 6, b), 'VpSm': (t, m - a ** 6, b)}[chart]


def run(program, arguments, **settings):
    env = {k: v for k, v in os.environ.items() if k in ('PATH', 'HOME', 'LANG', 'PYTHONPATH', 'TMPDIR', 'CC', 'TUBES_LIB')}
    env.update(settings)
    r = subprocess.run([sys.executable, '-B', os.path.join(H, program)] + arguments, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if r.returncode:
        sys.exit('%s failed\n%s' % (program, r.stdout[-2000:]))


def main():
    module, out = sys.argv[1], os.path.abspath(sys.argv[2])
    m = re.fullmatch(r'NPKSE\.((Tk|Vp|Vm|Sp|Sm)[UXY]([0-9mox]+))r[12](RecV1|Ch[0-9]+V1|Sep[0-9]+V1|V1)', module)
    if not m:
        sys.exit('%s is not a name of this family' % module)
    stem, chart, table = m.group(1), CHARTS[m.group(2)], CHARTS[m.group(2)][2]
    box = [Fraction(p.replace('m', '-').replace('o', '/')) for p in m.group(3).split('x')]
    folder, work = os.path.join(out, 'NPKSE'), os.path.join(out, '.records')
    os.makedirs(folder, exist_ok=True)
    os.makedirs(work, exist_ok=True)
    # the texts quote the name of the record in their heads, so it has to be this one
    name = 'rec_e_%s_%su46%s' % (m.group(3).replace('x', '_'), chart[3], {'U': '', 'X': 'x', 'Y': 'y'}[stem[2]])
    order = ORDER[form_of(stem)]
    if steps.trial() != steps.TRIAL:
        print('STOP: the C compiler or the C library of this machine changes the last digits of tubes.c; the texts would not have the published sums', file=sys.stderr)
        sys.exit(3)
    record, seeds = os.path.join(work, name + '.json'), os.path.join(work, name + '.start.json')
    if not os.path.exists(record):
        run('start/start_values.py', [str(x) for x in image(chart[0], *box[:3])] + [seeds], ORDER_OF_SUMS=order)
        kind = os.path.join(H, 'charts', chart[1], 'PTMKind%s_spsnh1_v1_' + chart[0] + '.json')
        run('records/lp1_gen_box_v12.py', [kind % 'LP1NsPMU', seeds, '3'] + [str(x) for x in box] + ['8', '4', '12', '1', record + '.part',
            'NAs:NAs:' + kind % 'E2NAxPM', 'NBs:NBs:' + kind % 'E2NBxPM'],
            LABEL='PM', ROOTS='1,2', UTUBE_EXP='46', YBLOCK='1', KILLMENU='t3,t1a,t1b,Sa,Sb,t4,KillK', ORDER_OF_SUMS=order)
        os.rename(record + '.part', record)
    for root in '12':
        if not os.path.exists(os.path.join(folder, '%sr%sV1.lean' % (stem, root))):
            run('texts/emit_tab_leaf_ns_v5.py', [record, root, stem + 'r' + root, 'e2g', 'SPSP1.D3PTML.%s.tab_n3d8' % table, 'SPSP1.' + table,
                'SPSP1.D3PTML.%s.KT' % table, 'LAY_n3d8s184', 'PTMCore1.LayV1', '10', '1', '-', '600'],
                EMIT_PFX='NPKSE', EMIT_BASE=folder + '/')
    if not os.path.exists(os.path.join(out, module.replace('.', '/') + '.lean')):
        sys.exit('%s: the box was made, but it has no such file' % module)


if __name__ == '__main__':
    main()
