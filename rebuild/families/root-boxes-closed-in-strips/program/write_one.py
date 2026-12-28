"""python3 -I -B write_one.py MODULE OUT : writes the Lean file of one module of the families X12Q1, FC1B3K and FC1B3Z.

Names: X12Q1.R<record>.W_r<row>_g<g>_s<slab>      slabs 0 to 5
       FC1B3K.T<file>.W_r<row>_g<g>_s<slab>       slabs 0 to 2, all twelve labels
       FC1B3Z.T<file>.W_r<row>_g<g>_s<slab>       slabs 0 to 2, eight labels; s0c<digits> = slab 0 cut at 0.<digits>
"""
import os
import re
import runpy
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), 'data')
PROG = {'X12Q1': 'gen_six_slabs.py', 'FC1B3K': 'gen_all_labels.py', 'FC1B3Z': 'gen_eight_labels.py'}
CUTS = ['0.2294', '0.35', '0.45', '0.55', '0.65', '0.80', '0.9996']
BASE = ('--subbox=0,0 --gen --s12 --s12w --coarsen --split --qmax=6 --qbudget=3000 --tmin=%s --compact --packed --packleaf --fast --group')
ATOMS = ' --import=FC1L.AtomsR5hkYKGcV1'
LABELS = ' --labels=16,20,24,28,32,36,40,44'
OLD = ['r5hkprog_V1.json', 'R5hkV1', 'atqR5hkV1']
NEW = ['r5hkYKGcprog_V1.json', 'R5hkYV1', 'atqR5hkYKGcV1']


def look(table, key, n=1):
    for l in open(os.path.join(DATA, table)):
        p = l.rstrip('\n').split('\t')
        if p[:len(key)] == key:
            return p[len(key)] if n == 1 else p[len(key):len(key) + n]
    raise SystemExit('not in the table %s: %s' % (table, ' '.join(key)))


def arguments(mod, out):
    if os.path.exists(out):
        raise SystemExit('the file exists already: ' + out)
    m = re.fullmatch(r'(X12Q1\.R\d+|FC1B3[KZ]\.T\d+)\.W_r(\d+)_g(\d)_s(\d)(?:c(\d+))?', mod)
    if not m:
        raise SystemExit('no name of these families: ' + mod)
    fam, key = m[1].split('.')
    row, g, s = m[2], m[3], int(m[4])
    lo, hi = CUTS[s], ('0.' + m[5] if m[5] else CUTS[s + 1])
    if fam == 'X12Q1':
        src, prog = look('x12q1_table.tsv', [key, row, g]), NEW
        flags = BASE % '0' + ' --s4g --s1p2 --packtm2' + ATOMS
    else:
        src, name = look('fc1b3_table.tsv', [key], 2)
        prog = OLD if name == OLD[1] else NEW
        flags = BASE % '0.005' + ('' if prog is NEW and s == 0 else ' --s4g') + ' --s1p2' + (ATOMS if prog is NEW else '')
        if fam == 'FC1B3Z':
            flags += LABELS
    return [os.path.join(HERE, PROG[fam]), os.path.join(DATA, 'rows', src), row, g, os.path.join(DATA, prog[0]), prog[1], prog[2], lo, hi, '2', '10', '20', out, mod] + flags.split()


if __name__ == '__main__':
    sys.argv = arguments(sys.argv[1], sys.argv[2])
    if os.path.exists(os.path.join(HERE, 'tm2_core')):
        sys.path.insert(0, HERE)
        import fast
        fast.run(sys.argv[0])
    else:
        runpy.run_path(sys.argv[0], run_name='__main__')
