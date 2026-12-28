#!/usr/bin/env python3
"""cells.py MODULE OUT [--any-digits]     writes all Lean texts of the cell that MODULE belongs to into the folder OUT
cells.py --list                          prints the names of all cells

A cell is a box  w0 <= w <= w1, q0 <= q <= q1, t0 <= t <= t1.  Two curves of double solutions cross it: on each of them two of the 120 solutions of the
system meet.  Near such a curve the two solutions have no tubes of their own; there they get one tube for both together, over a smaller box.

data/cells.tsv has one line for each cell:
  cell | w0 | w1 | q0 | q1 | t0 | t1 | table | pair | w | q | t | pair | w | q | t | last | routines
  table   N1 or N2: which of the two tables of 120 start roots
  pair    two solutions that meet, by group and number (82-PNeP27: number 82 of the group PNb and number 27 of the group PNeP), and then a point near which they meet
  last    how the last file names the smaller boxes: joined (the records of the smaller boxes are joined to one record over the whole box, file K) or listed
  routines  avx2 or avx512: which routines of numpy's linear algebra gave the last digits of the published text

data/trees.tsv has two lines for each cell:  cell | 0 or 1 (first or second pair) | division
  the division of the box into smaller boxes for this pair, one letter after the other: w, q or t halves the box in this direction, and first comes the lower half, then the
  upper one; S is a smaller box with a tube for each of the two solutions, P one with a single tube for both.

Nothing else is stored: the 116 other solutions, all tubes, the tests of the pairs and the numbers of the certificates are found again from the box, always in the same way.

The solutions are followed in double precision, and their last digits depend on the routines that numpy's linear algebra chooses for the processor.  The program sets them;
they need a processor with AVX2 and FMA, and for the cells of the kind avx512 one with AVX-512.  With --any-digits it takes the routines at hand: the texts then have other last digits, and Lean checks them like any other.
The environment variable CELLS_PROCESSES sets the number of processes (otherwise one for each processor, at most 8); the texts do not depend on it."""
import json
import os
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), 'data')
ENV = dict(os.environ, OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1')
ROUTINES = {'avx2': ('Haswell', ('AVX2', 'FMA3'), 'AVX2 and FMA'), 'avx512': ('SkylakeX', ('AVX512_SKX', 'X86_V4'), 'AVX-512')}      # name in OpenBLAS, features of the processor as numpy names them


def table(name):
    return [l.rstrip('\n').split('\t') for l in open(os.path.join(DATA, name)) if not l.startswith('#')]


def run(what, args, log):
    with open(log, 'w') as f:
        r = subprocess.run([sys.executable, '-I', '-B'] + [os.path.join(HERE, x) for x in what] + args, stdout=f, stderr=subprocess.STDOUT, env=ENV).returncode
    if r:
        raise SystemExit('%s failed: %s' % (what[-1], ' '.join(open(log).read().split('\n')[-4:])[-600:]))


def kernel(folder):
    """compile the C programs into folder: Taylor models of order 2 and 4 in whole numbers, and abs and sqrt of complex numbers with fixed last digits"""
    if not os.environ.get('CELLS_KERNEL'):       # a folder that has them already
        cc = os.environ.get('CC') or shutil.which('gcc') or shutil.which('cc') or shutil.which('clang')
        if not cc:
            raise SystemExit('no C compiler (gcc, cc or clang)')
        for so, options in (('tm4k_v2.so', '-O3 -march=x86-64-v3'), ('cb_tm2k_v1.so', '-O3 -march=x86-64-v3'), ('same_digits.so', '-O2 -mfma -ffp-contract=off')):
            subprocess.run([cc] + options.split() + ['-shared', '-fPIC', '-o', os.path.join(folder, so), os.path.join(HERE, 'fast', so[:-3] + '.c'), '-lm'], check=True)
        ENV['CELLS_KERNEL'] = folder
    if set(ENV['CELLS_KERNEL']) & set(' :'):
        raise SystemExit('the folder of the compiled programs must have no space and no colon in its path (set TMPDIR): %s' % ENV['CELLS_KERNEL'])
    ENV['LD_PRELOAD'] = ' '.join([os.path.join(ENV['CELLS_KERNEL'], 'same_digits.so')] + os.environ.get('LD_PRELOAD', '').split())


def division(letters, box):
    """the smaller boxes in their order: the way through the halvings (w0 = lower half in w), the box and its kind"""
    out, todo = [], [('', box)]
    for c in letters:
        tag, b = todo.pop()
        if c in 'SP':
            out.append({'tag': tag, 'box': [str(x) for x in b], 'kind': c})
            continue
        i = 2 * 'wqt'.index(c)
        m = (b[i] + b[i + 1]) / 2
        todo += [(tag + c + '1', b[:i] + [m] + b[i + 1:]), (tag + c + '0', b[:i + 1] + [m] + b[i + 2:])]
    assert not todo, 'a division without an end'
    return out


def cell(row, out):
    name, box, start, last, routines = row[0], row[1:7], row[7], row[16], row[17]
    whole = name[:-2] + '_' + name[-2:]          # the name of the cell as it stands in the texts
    pairs = [([int(p.split('-')[0]), p.split('-')[1].rstrip('0123456789'), int(p.split('-')[1].lstrip('PNabefM'))], [float(x) for x in at]) for p, at in ((row[8], row[9:12]), (row[12], row[13:16]))]
    letters = {r[1]: r[2] for r in table('trees.tsv') if r[0] == name}
    if '--any-digits' not in sys.argv:
        ENV.update(OPENBLAS_CORETYPE=ROUTINES[routines][0], OPENBLAS_L2_SIZE='1024')     # the routines that gave the published digits
    module = 'MACX1.' + name
    with tempfile.TemporaryDirectory() as T:
        kernel(T)
        at = lambda f: os.path.join(T, f)
        ENV['CELLS_ROW'] = at('row')
        with open(at('row'), 'w') as f:
            f.write('|'.join([whole, start] + box))
        with open(at('pairs.json'), 'w') as f:
            json.dump({'box': box, 'pairs': [{'pair': p, 'fold': x} for p, x in pairs]}, f)
        for i in (0, 1):
            with open(at('cover%d.json' % i), 'w') as f:
                json.dump({'cell': whole, 'resid': [], 'pair': pairs[i][0], 'leaves': division(letters[str(i)], [F(x) for x in box])}, f)
        n = os.environ.get('CELLS_PROCESSES') or str(min(8, len(os.sched_getaffinity(0))))
        run(['fast/kt4run_v1.py', 'cells/mx_data_v1.py'], [whole, at('pairs.json'), at('data.json'), at('cover0.json'), at('cover1.json'), '--np=' + n], at('log'))
        run(['cells/mx_text_v1.py'], [at('data.json'), at('gen'), module], at('log'))
        if last == 'joined':
            run(['cells/mx_hull_v1.py'], [at('data.json'), at('gen'), module, at('joined')], at('log'))
        new, to = os.path.join(at('gen'), *module.split('.')), os.path.join(out, *module.split('.'))
        os.makedirs(to, exist_ok=True)
        for f in os.listdir(new):
            if f.endswith('.lean'):
                part = os.path.join(to, '%s.%d.part' % (f, os.getpid()))      # the text gets its name when it is whole, also when two calls write the same cell
                shutil.move(os.path.join(new, f), part)
                os.replace(part, os.path.join(to, f))


def main():
    arg = [a for a in sys.argv[1:] if not a.startswith('--')]
    rows = table('cells.tsv')
    if '--list' in sys.argv:
        for r in rows:
            print('MACX1.' + r[0])
        return
    if len(arg) < 2:
        raise SystemExit(__doc__)
    name = (arg[0].split('.') + [''])[1]
    row = next((r for r in rows if r[0] == name), None)
    if not arg[0].startswith('MACX1.') or row is None:
        raise SystemExit('%s is not a module of a cell in data/cells.tsv' % arg[0])
    q = subprocess.run([sys.executable, '-I', '-c', "from numpy._core._multiarray_umath import __cpu_features__ as f; print(*[k for k in f if f[k]])"], capture_output=True, text=True)
    if q.returncode:
        raise SystemExit('%s has no numpy; it is needed (README.md names the version)' % sys.executable)
    _, features, words = ROUTINES[row[17]]
    has = [k in q.stdout.split() for k in features]
    if '--any-digits' not in sys.argv and not (all(has) if row[17] == 'avx2' else any(has)):
        raise SystemExit('the same last digits need a processor with %s for this cell; --any-digits writes the texts with other last digits' % words)
    if not os.path.exists(os.path.join(arg[1], *arg[0].split('.')) + '.lean'):
        cell(row, arg[1])


if __name__ == '__main__':
    main()
