#!/usr/bin/env python3
"""cells.py MODULE OUT [--plain] [--steps N] [--any-digits]     writes the eight Lean texts of the cell that MODULE belongs to into the folder OUT
cells.py --list                               prints the names of all cells

A cell is a box  w0 <= w <= w1, q0 <= q <= q1, t0 <= t <= t1.  Its line in data/cells.tsv has these fields:
  cell | w0 | w1 | q0 | q1 | t0 | t1 | table | digits | start | way | radius
  table   N1 or N2: which of the two tables of 120 start roots
  digits  avx512 or avx2: the kind of processor on which the cell was computed first.  The roots are followed in double precision,
          and their last digits depend on the routines that numpy and its linear algebra choose for the processor.  The program
          sets them; a cell with avx512 needs such a processor for the same text.  With --any-digits it takes what is there:
          the text then has other last digits, and Lean checks it like any other.
  start   letter of the start file and number of steps from its point to the centre of the cell (O16, P200, ..),
          for the ways pole and root M150 or M30: 150 steps in q and t and 60 in w, or 30 and 30;
          or near1 / near2: the path beside the pole of one chart (npamh_seeds_wall_v1.py, npamh_seeds_wall_v2.py)
  way     which form of the emitter writes the texts (WAYS below)
  radius  the smallest radius that is tried for the tube around the root u

Three steps: the 120 roots are followed to the centre of the cell (numpy, double precision); around each root a record with
exact integers is built (five groups, side by side); the emitter puts the records into Lean texts.  The slow integer parts run in
two small C programs when a C compiler is there; without one, or with --plain, Python does the same with the same integers.
A third one, same_digits.c, computes the absolute value of a complex number as the C library glibc 2.43 does; without it a cell can
come out with other last digits on a system with an older C library.

Several calls may run side by side into one OUT, also for modules of the same cell.

Code 0: written under conditions under which every cell that we tried had the published sums.  Code 3: written, but other last digits than
the published sums are possible here; one sentence says why.  Any other code: not written."""
import concurrent.futures as cf
import fcntl
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), 'data')
GROUPS = ['PNa', 'PNb', 'PNeP', 'PNeM', 'PNf']
FILES = ['UD', 'B0', 'B1', 'B2', 'B3', 'B4', 'B5', 'Piece']
A = 'npamh_emit_v5c.py'
WAYS = {'u4': (A, ['--u4']), 'sign': (A, ['--u4', '--crossL', '--ysign']), 'cubic': (A, ['--u4', '--crossL', '--ysign', '--cubic', '--twin-dir=' + HERE, '--twin-ext=' + HERE]),
        'pole': ('npamh_emit_b2_v1.py', {}), 'root': ('npamh_emit_b2u_v2.py', {}), 'root-straight': ('npamh_emit_b2u_v2.py', {'B2U_PLAIN_PATH': 'straight'})}
ENV = dict(os.environ, OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1')
DIGITS = {'avx512': {'OPENBLAS_CORETYPE': 'SkylakeX'}, 'avx2': {'OPENBLAS_CORETYPE': 'Haswell', 'NPY_DISABLE_CPU_FEATURES': 'X86_V4 AVX512_ICL AVX512_SPR'}}


def d(name):
    return os.path.join(DATA, name)


def preload(so):
    """same_digits.c in front of the C library: the absolute value of a complex number is rounded as glibc 2.43 does it, on every system"""
    if os.path.exists(so):
        ENV['LD_PRELOAD'] = ':'.join(x for x in (so, ENV.get('LD_PRELOAD')) if x)


def helper(folder):
    """compile the C programs into folder; the list to put before a program's name, or [] when there is no compiler"""
    if os.environ.get('CELLS_FAST'):       # a folder that has the compiled programs already
        preload(os.path.join(os.environ['CELLS_FAST'], 'same_digits.so'))
        return [os.path.join(os.environ['CELLS_FAST'], 'kt4run_v1.py')]
    cc = os.environ.get('CC') or shutil.which('gcc') or shutil.which('cc') or shutil.which('clang')
    if not cc:
        return []
    src = os.path.join(HERE, 'fast')
    for c in ('cb_tm2k_v1', 'tm4k_v2'):
        r = subprocess.run([cc, '-O3', '-shared', '-fPIC', '-o', os.path.join(folder, c + '.so'), os.path.join(src, c + '.c')], capture_output=True)
        if r.returncode:
            return []
    so = os.path.join(folder, 'same_digits.so')
    if not subprocess.run([cc, '-O2', '-march=x86-64', '-mtune=generic', '-ffp-contract=off', '-shared', '-fPIC', '-o', so, os.path.join(src, 'same_digits.c'), '-lm'], capture_output=True).returncode:
        preload(so)
    for f in ('kt4run_v1.py', 'gk_tm2_v3.py'):
        shutil.copy(os.path.join(src, f), folder)
    return [os.path.join(folder, 'kt4run_v1.py')]


def doubts(numpy_version):
    """why the last digits could be others than those of the published texts; [] when there is no reason"""
    why = []
    if '--any-digits' in sys.argv:
        why.append('--any-digits takes the routines at hand')
    if 'same_digits.so' not in ENV.get('LD_PRELOAD', ''):
        libc = platform.libc_ver()[1]
        if not re.fullmatch(r'\d+\.\d+.*', libc) or tuple(int(x) for x in libc.split('.')[:2]) < (2, 43):
            why.append('same_digits.c is not in use (no C compiler, or --plain) and the C library is %s, not glibc 2.43' % (libc or 'another one'))
    if numpy_version != '2.5.3':
        why.append('numpy is %s, tried is 2.5.3' % numpy_version)
    return why


def run(fast, program, args, log, env=None):
    with open(log, 'w') as fo:
        r = subprocess.run([sys.executable, '-I', '-B'] + fast + [os.path.join(HERE, program)] + args, stdout=fo, stderr=subprocess.STDOUT, env=dict(ENV, **(env or {})))
    return r.returncode


def avx512():
    return subprocess.run([sys.executable, '-I', '-c', "from numpy._core._multiarray_umath import __cpu_features__ as f; raise SystemExit(0 if f.get('AVX512_SKX') or f.get('X86_V4') else 1)"]).returncode == 0


def tail(log):
    return ' '.join(open(log).read().split('\n')[-3:])[-300:]


def cell(row, out, fast, steps):
    name, box, (table, digits, start, way, radius) = row[0], row[1:7], row[7:12]
    gen, inv, red = d('gen_NR_MM_K.json'), d('INV23LX_PNa_v1.json'), [d('red_PNeP.json'), d('red_PNf.json')]
    program, how = WAYS[way]
    if '--any-digits' not in sys.argv:
        if digits == 'avx512' and not avx512():
            raise SystemExit('%s: the same last digits need a processor with AVX-512; --any-digits writes the text with other last digits' % name)
        ENV.update(DIGITS[digits])
    with tempfile.TemporaryDirectory() as T:
        rec = {k: os.path.join(T, 'recs_%s.jsonl' % k) for k in GROUPS}
        log = lambda k: os.path.join(T, 'log_' + k)
        if isinstance(how, list):
            mid = [str((F(box[2 * i]) + F(box[2 * i + 1])) / 2) for i in range(3)]
            seeds = os.path.join(T, 'seeds.json')
            if start.startswith('near'):
                r = run([], 'npamh_seeds_wall_v%s.py' % start[4:], [gen] + red + [d('conv_%s_M.json' % table)] + mid + [seeds], log('seeds'))
            else:
                r = run(fast, A, ['seeds', gen, d('conv_%s_%s.json' % (table, start[0]))] + mid + [seeds, start[1:]], log('seeds'))
            if r:
                raise SystemExit('%s: no start roots: %s' % (name, tail(log('seeds'))))
            pre, env, tables = ['--cross', '--canon', '--rect2'], None, [gen, inv]
            args = lambda k: pre + ['recs', gen, inv, seeds] + box + [k, rec[k]]
        else:
            env = dict(how, **({'QT_STEPS': '30', 'W_STEPS': '30'} if start[1:] == '30' else {}))
            pre, how, tables = [], [], [gen, inv] + red + ([d('gen_NR_MM_B2U_v1.json')] if way != 'pole' else [])
            args = lambda k: ['recs'] + tables + [d('conv_%s_%s.json' % (table, start[0]))] + box + [k, rec[k]] + (['auto'] if way != 'pole' else [])
        with cf.ThreadPoolExecutor(steps) as ex:
            bad = [k for k, r in zip(GROUPS, ex.map(lambda k: run(fast, program, args(k), log(k), env), GROUPS)) if r or not re.search(r'^DONE %s good (\d+) / \1\b' % k, open(log(k)).read(), re.M)]
        if bad:
            raise SystemExit('%s: records of %s failed: %s' % (name, bad, tail(log(bad[0]))))
        if run(fast, program, pre + how + ['emit'] + tables + box + [T, name, radius, '20'] + [rec[k] for k in GROUPS], log('emit'), env):
            raise SystemExit('%s: the emitter failed: %s' % (name, tail(log('emit'))))
        sub = name.replace('.', os.sep)
        os.makedirs(os.path.join(out, sub), exist_ok=True)
        for f in FILES:        # each file comes to its place in one step, so that nobody reads a half of it
            part = os.path.join(out, sub, '.%s.part%d' % (f, os.getpid()))
            shutil.copyfile(os.path.join(T, sub, f + '.lean'), part)
            os.replace(part, os.path.join(out, sub, f + '.lean'))


def main():
    arg = [a for a in sys.argv[1:] if not a.startswith('--')]
    rows = (l.rstrip('\n').split('\t') for l in open(d('cells.tsv')) if not l.startswith('#'))
    if '--list' in sys.argv:
        for r in rows:
            print(r[0])
        return
    if len(arg) < 2:
        raise SystemExit(__doc__)
    r = subprocess.run([sys.executable, '-I', '-c', 'import numpy; print(numpy.__version__)'], capture_output=True, text=True)
    if r.returncode:
        raise SystemExit('%s has no numpy; it is needed (README.md names the version)' % sys.executable)
    numpy_version = r.stdout.strip()
    steps = int(sys.argv[sys.argv.index('--steps') + 1]) if '--steps' in sys.argv else min(4, os.cpu_count() or 1)
    module, out = arg[0], arg[1]
    name = re.sub(r'\.(UD|B[0-5]|Piece)$', '', module)
    row = next((r for r in rows if r[0] == name), None)
    if row is None:
        raise SystemExit('%s is not a cell of data/cells.tsv' % name)
    place = os.path.join(out, name.replace('.', os.sep))
    os.makedirs(place, exist_ok=True)
    lock = os.open(place, os.O_RDONLY)        # calls for one cell side by side: the first one writes it, the others wait here and find its files
    try:
        fcntl.flock(lock, fcntl.LOCK_EX)
    except OSError:
        pass                                  # a file system without locks: every call writes the cell, with the same bytes
    if all(os.path.exists(os.path.join(place, f + '.lean')) for f in FILES):
        return
    with tempfile.TemporaryDirectory() as T:
        fast = [] if '--plain' in sys.argv else helper(T)
        why = doubts(numpy_version)
        cell(row, out, fast, steps)
    if why:
        print('%s is written, but other last digits than the published sums are possible here: %s. Lean checks such a text like any other.' % (name, '; '.join(why)), file=sys.stderr)
        raise SystemExit(3)


if __name__ == '__main__':
    main()
