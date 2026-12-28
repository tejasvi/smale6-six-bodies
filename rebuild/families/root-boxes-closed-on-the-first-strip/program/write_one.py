#!/usr/bin/env python3
"""python3 -I -B write_one.py MODULE FILE : writes the Lean text of one module B2FRLV<name>: a stored box closed on the first interval of s, 0.2294 to a cut below 0.35, for eight labels.

data/table.tsv: module, file and line of the box, sigma, interval of s, bound T, tree of cuts of the box in its two parameters (null = a piece)
data/rows/<file>: line TAB box (centre, half widths, coefficients, radii, label of the root, chart)"""
import os
import runpy
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), 'data')


def main(mod, out):
    if os.path.exists(out):
        raise SystemExit('the file exists already: ' + out)
    row = next((a for a in (l.rstrip('\n').split('\t') for l in open(os.path.join(DATA, 'table.tsv'))) if a[0] == mod), None)
    if row is None:
        raise SystemExit('no such module in the table: ' + mod)
    _, src, line, sigma, lo, hi, T, tree = row
    lo, hi = lo.rstrip('0'), hi.rstrip('0')
    with tempfile.TemporaryDirectory() as t:
        p = os.path.join(t, 'tree.json')
        with open(p, 'w') as f:
            f.write(tree)
        gen = os.path.join(HERE, 'gen_from_tree.py')
        sys.argv = [gen, os.path.join(DATA, 'rows', src), line, sigma, os.path.join(DATA, 'r5hkYKGcprog_V1.json'), 'R5hkYKGcV1', 'atqR5hkYKGcV1', lo, hi, '0', '10', '26', out, 'B2FR.LV.' + mod[6:],
                    '--t1json=' + p, '--gen', '--s12', '--labels=16,20,24,28,32,36,40,44', '--s12w', '--split', '--compact', '--packed', '--packleaf', '--fast', '--group', '--bd2',
                    '--import=FC1L.AtomsR5hkYKGcV1', '--s4g', '--noise', '--s1fast', '--qmax=12', '--qbudget=3000', '--qbudgetd=20,2', '--failfast', '--tmin=0.005', '--T=' + T, '--failw']
        try:
            if os.path.exists(os.path.join(HERE, 'tm2_core')):
                sys.path.insert(0, HERE)
                import fast
                fast.run(gen)
            else:
                runpy.run_path(gen, run_name='__main__')
        except SystemExit as e:
            if e.code not in (None, 0):
                raise


if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2])
