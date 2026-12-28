#!/usr/bin/env python3
"""cells.py MODULE OUT [--any-digits]     writes all Lean texts of the cell that MODULE belongs to into the folder OUT
cells.py --list                          prints the names of all cells

A cell is a box  w0 <= w <= w1, q0 <= q <= q1, t0 <= t <= t1.  Its line in data/cells.tsv has these fields:
  cell | w0 | w1 | q0 | q1 | t0 | t1 | table | way | steps | radius | piece
  table   N1 or N2: which of the two tables of 120 start roots
  way     which search and which emitter (WAYS below)
  steps   the options of the search ("-" = none); behind a sign | the solutions that get no tube over the whole box, only over smaller ones;
          behind a second | the word finished: boxes that the search leaves open are left out (cells/finished.py).
          For the ways first-..: how pairs of solutions that come close to each other are treated (PAIRS below)
  radius  the smallest radius that is tried for the tube around the root u
  piece   256 or 128: how the long sums are cut, as on the processor that wrote the text first (cells/digits.py)

Nothing else is stored: the 120 roots, the tubes around them, the tests of the pairs and the division into smaller
boxes are found again from the box, always in the same way.

The roots are followed in double precision, and their last digits depend on the routines that numpy's linear algebra chooses
for the processor.  The program sets them; they need a processor with AVX-512.  With --any-digits it takes the routines at hand:
the texts then have other last digits, and Lean checks them like any other."""
import os
import re
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
START = os.path.join(os.path.dirname(HERE), 'data', 'start')
P = os.path.join(HERE, 'cells')
WAYS = {'plain': ('root_v1', 'maw_emit_v6'), 'split': ('root_v2', 'maw_emit_v6'), 'pairs': ('w2_root_v1', 'maw_emit_w2_v1'), 'pairs-2': ('w2_root_v2', 'maw_emit_w2_v1'), 'chart-b': ('rootb_v1', 'maw_emit_b_v1'), 'chart-bx': ('rootb_v1', 'maw_emit_x_v1'),
        'charts': ('rootx_v1', 'maw_emit_x_v1'), 'charts-b': ('rootx_v1', 'maw_emit_b_v1'), 'order': ('rooto_v1', 'maw_emit_o_v1'),
        'first-0': (None, 'maw_emit_v1'), 'first-1': (None, 'maw_emit_v1'), 'first-2': (None, 'maw_emit_v2'), 'first-3': (None, 'maw_emit_v3'), 'first-4': (None, 'maw_emit_v4')}
ENV = dict(os.environ, OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1')
OLD = {'PLAN_DEGS': 'old', 'PLAN_PARTNER': '0'}
PAIRS = {'-': ({}, {}), 'two': ({}, {'PLAN_DEGS': 'two'}), 'look': ({}, {'SUB_LOOK': '1'}), 'look7': ({}, {'SUB_LOOK': '1', 'SUB_OWN': '7'}), 'old': (OLD, {}), 'old+': ({'PLAN_DEGS': 'old'}, {}), 'old-': (dict(OLD, PAIRS_RATIO='0'), {})}
# How two solutions that come close to each other are treated over the whole box (first dictionary, plan_v2.py) and over smaller boxes (second, subplan_v1.py).  The programs grew while the cells were made; so there are switches:
# PLAN_DEGS which degrees are tried for a common tube, PLAN_PARTNER whether the known partners go first, PAIRS_RATIO whether two solutions may be told apart by a ratio,
# SUB_LOOK whether a box is halved first when both halves need no common tube, SUB_OWN which chart is not offered to the solutions of the group PNb
CACHE = {'256': '1024', '128': '2048'}


def run(program, args, log, env=None):
    with open(log, 'w') as fo:
        r = subprocess.run([sys.executable, '-I', '-B', os.path.join(P, program + '.py')] + args, stdout=fo, stderr=subprocess.STDOUT, env=dict(ENV, **(env or {})))
    return r.returncode


def avx512():
    return subprocess.run([sys.executable, '-I', '-c', "from numpy._core._multiarray_umath import __cpu_features__ as f; raise SystemExit(0 if f.get('AVX512_SKX') or f.get('X86_V4') else 1)"]).returncode == 0


def tail(log):
    return ' '.join(open(log).read().split('\n')[-3:])[-400:]


def first(way, name, box, table, steps, radius, job, gen, log):
    """the ways first-0 .. first-4: the 120 roots, the records of the five groups, the pairs, the plan, the texts"""
    env = {'B2U_PLAIN_PATH': 'straight', 'WBC_NOKT4': '1', 'WBC_SAVE': '-1', 'WBC_ALL': '1', 'KT4RUN': '0'}
    s = lambda *a: os.path.join(START, *a)
    seeds, conv = os.path.join(job, 'seeds120.json'), s('bulk', 'seeds', 'conv_%s_M.json' % table)
    mid = [str((F(box[2 * i]) + F(box[2 * i + 1])) / 2) for i in range(3)]
    if way != 'first-0':          # there the emitter follows the roots itself
        run('seeds120_v1', [conv] + mid + [seeds], log)
        env['SEEDS120'] = seeds
    os.makedirs(os.path.join(job, 'wbc'))
    for k in ('PNb', 'PNf', 'PNeM', 'PNeP', 'PNa'):
        run('wbc_tl_v2', [os.path.join(job, 'wbc'), os.path.join(P, 'npamh_emit_b2u_v%s.py' % (3 if way == 'first-0' else 4)), 'recs', s('bulk', 'in', 'gen_NR_MM_K.json'), s('bulk', 'trees', 'INV23LX_PNa_v1.json'), s('out', 'cchart', 'red_PNeP.json'),
                          s('out', 'cchart', 'red_PNf.json'), s('bulk', 'in', 'gen_NR_MM_B2U_v1.json'), conv] + box + [k, os.path.join(job, 'recs_%s.jsonl' % k), 'all3'], log + k, env)
    for p in {'first-0': ['pairs9_v2'], 'first-1': ['pairs9_v2'], 'first-4': ['plan_v2', 'subplan_v1']}.get(way, ['plan_v2']):
        run(p, [job] + box, log, dict(env, **PAIRS[steps][p == 'subplan_v1']))
    env['SUB_PARTIAL'] = '1'
    return run(WAYS[way][1], ['sub' if way == 'first-4' else 'root', gen, job, name] + box + [radius], log, env)


def kernel(folder):
    """compile the C programs into folder: the tube test (whole numbers), a matrix product with a fixed order of the sums, and abs and sqrt of complex numbers as the C library glibc 2.43 computes them"""
    if not os.environ.get('CELLS_KERNEL'):       # a folder that has them already
        cc = os.environ.get('CC') or shutil.which('gcc') or shutil.which('cc') or shutil.which('clang')
        if not cc:
            raise SystemExit('no C compiler (gcc, cc or clang)')
        for so, names, options in (('pk2k_v3.so', ['pk2k_v3.c', 'product.c'], '-O3 -march=x86-64-v3 -ffp-contract=off -fcx-limited-range'), ('same_digits.so', ['same_digits.c'], '-O2 -mfma -ffp-contract=off')):
            subprocess.run([cc] + options.split() + ['-shared', '-fPIC', '-o', os.path.join(folder, so)] + [os.path.join(P, n) for n in names] + ['-lm'], check=True)
        ENV['CELLS_KERNEL'] = folder
    ENV['LD_PRELOAD'] = ' '.join([os.path.join(ENV['CELLS_KERNEL'], 'same_digits.so')] + os.environ.get('LD_PRELOAD', '').split())


def cell(row, out):
    name, box, (table, way, steps, radius, piece) = row[0], row[1:7], row[7:12]
    ENV['CELLS_PIECE'] = piece
    if '--any-digits' not in sys.argv:
        ENV.update(OPENBLAS_CORETYPE='SkylakeX', OPENBLAS_L2_SIZE=CACHE[piece])     # the routines that gave the published digits
    with tempfile.TemporaryDirectory() as T:
        kernel(T)
        job, gen, log = os.path.join(T, 'w', name), os.path.join(T, 'gen'), os.path.join(T, 'log')
        os.makedirs(job)
        os.makedirs(gen)
        search, emitter = WAYS[way]
        if search is None:
            r = first(way, name, box, table, steps, radius, job, gen, log)
        else:
            options, near, end = (steps.split('|') + ['', ''])[:3]
            run(search, [name] + box + [table, os.path.join(T, 'w')] + ([] if options == '-' else options.split(',')), log, {'NEAR': near} if near else None)
            if not re.search(r'JOB \S+ (OK|OPEN)', open(log).read()):       # OPEN: some smaller boxes are left, and other cells cover them
                raise SystemExit('%s: the search ended without a result: %s' % (name, tail(log)))
            if end == 'finished':
                run('finished', [job], log)
            r = run(emitter, ['root', gen, job, name, radius], log, {'SUB_PARTIAL': '1'})
        new = os.path.join(gen, 'MACWR', name)
        texts = [os.path.join(d, f) for d, _, fs in os.walk(new) for f in fs if f.endswith('.lean')]
        if r or not texts:
            raise SystemExit('%s: the emitter failed: %s' % (name, tail(log)))
        for f in texts:
            g = os.path.join(out, 'MACWR', name, os.path.relpath(f, new))
            os.makedirs(os.path.dirname(g), exist_ok=True)
            part = '%s.%d.part' % (g, os.getpid())      # the text gets its name when it is whole, also when two calls write the same cell
            shutil.move(f, part)
            os.replace(part, g)


def main():
    arg = [a for a in sys.argv[1:] if not a.startswith('--')]
    rows = (l.rstrip('\n').split('\t') for l in open(os.path.join(os.path.dirname(HERE), 'data', 'cells.tsv')) if not l.startswith('#'))
    if '--list' in sys.argv:
        for r in rows:
            print('MACWR.' + r[0])
        return
    if len(arg) < 2:
        raise SystemExit(__doc__)
    if subprocess.run([sys.executable, '-I', '-c', 'import numpy'], capture_output=True).returncode:
        raise SystemExit('%s has no numpy; it is needed (README.md names the version)' % sys.executable)
    if '--any-digits' not in sys.argv and not avx512():
        raise SystemExit('the same last digits need a processor with AVX-512; --any-digits writes the texts with other last digits')
    name = (arg[0].split('.') + [''])[1]
    row = next((r for r in rows if r[0] == name), None)
    if not arg[0].startswith('MACWR.') or row is None:
        raise SystemExit('%s is not a module of a cell in data/cells.tsv' % arg[0])
    if not os.path.exists(os.path.join(arg[1], *arg[0].split('.')) + '.lean'):
        cell(row, arg[1])


if __name__ == '__main__':
    main()
