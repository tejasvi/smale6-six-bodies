#!/usr/bin/env python3
"""python3 -I -B write_one.py MODULE FILE : writes the Lean text of one module MonoProd1.FPN.<name>.

A module closes one slab of a tight record: the first stage of the record stands in another module (MonoProd1.RY.., RX.., RF.., RC.., RS..), here follow the second stage and the cuts of the slab.
The first stage is made anew (first_stage.py), its balls go to the search (gen_crossings.py), which prints the text.

data/modules.tsv.xz: module TAB module of the first stage TAB lift TAB setting TAB number of the record
data/settings.tsv: number, program, slots, levels of the fine and coarse parts and margin of the first stage; the slab; largest numbers of cuts in the third and in the fourth direction; budget of the search
data/records/<n>.xz: 512 records each, one a line: file TAB line TAB root TAB centre and half width TAB coefficients TAB radii"""
import json
import lzma
import os
import runpy
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), 'data')
sys.path.insert(0, HERE)
import first_stage as S

EX = ((0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0))


def record(n):
    a = lzma.open(os.path.join(DATA, 'records', '%03d.xz' % (n // 512)), 'rt').read().split('\n')[n % 512].split('\t')
    x, c, r = ([int(v) for v in a[k].split(' ')] for k in (3, 4, 5))
    return S.Record(a[0] + '.jsonl', int(a[1]), a[2], x[:2], x[2:], [[(i, j, c[6 * k + m]) for m, (i, j) in enumerate(EX)] for k in range(12)], r[:6], r[6:])


def stored(g, module):
    """the boxes and balls of the first stage in the form that the search reads"""
    def ball(p):
        c, l, Q, e = p
        return [str(c), [str(l[0]), str(l[1])], [str(Q[(0, 0)]), str(Q[(0, 1)]), str(Q[(1, 1)])], str(e)]

    def box(b):
        return [[str(S.getd(b[0], t)) for t in range(4)], [str(S.getd(b[1], t)) for t in range(4)]]
    return {'module': module, 'ns': '%s.G%d' % (module, g.sigma), 'outs_slots': g.outs, 'record': {'sigma': g.sigma}, 'huge': True, 'B0': box(g.B0), 'nC': len(g.LC),
            'F1': g.F1, 'CLEV': g.CLEV, 'margin': g.margin,
            'coarse': [{'box': box(b), 'outs': [[x, ball(L[x][0]), ball(L[x][1])] for x in g.outs]} for b, L in zip(g.LC, g.coarse)]}


def main(mod, out):
    if os.path.exists(out):
        raise SystemExit('the file exists already: ' + out)
    row = next((a for a in (l.rstrip('\n').split('\t') for l in lzma.open(os.path.join(DATA, 'modules.tsv.xz'), 'rt')) if a[0] == mod), None)
    if row is None:
        raise SystemExit('no such module in the table: ' + mod)
    st = next(a for a in (l.rstrip('\n').split('\t') for l in open(os.path.join(DATA, 'settings.tsv'))) if a[0] == row[3])
    prog, outs, F1, CLEV, margin, lo, hi, cuts3, cuts4, budget = st[1:]
    g = S.Stage(record(int(row[4])), int(row[2]), prog, [int(x) for x in outs.split(',')], int(F1), int(CLEV), int(margin))
    with tempfile.TemporaryDirectory() as t:
        side = os.path.join(t, 'stage.json')
        with open(side, 'w') as f:
            json.dump(stored(g, row[1]), f)
        gen = os.path.join(HERE, 'gen_crossings.py')
        sys.argv = [gen, 'none', '0', row[2], os.path.join(DATA, 'r5hkprog_V1.json'), 'R5hkV1', 'atqR5hkV1', lo, hi, '0', cuts3, cuts4, out, mod,
                    '--s1mod=' + side, '--gen', '--split', '--labels=S24', '--qbudget=' + budget, '--compact', '--packed']
        try:
            if os.path.exists(os.path.join(HERE, 'tm2_core')):
                import fast
                fast.run(gen)
            else:
                runpy.run_path(gen, run_name='__main__')
        except SystemExit as e:
            if e.code not in (None, 0):
                raise


if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2])
