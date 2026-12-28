#!/usr/bin/env python3
"""Writes the Lean files of one whole box of the far roots.

    python3 make_box.py MODULE OUT      the files of the box to which MODULE belongs, below the folder OUT
    python3 make_box.py --list          the names of all boxes

A box has three parameters w, q, s (T = s^6) and a sign. The 120 classes of solutions of the equations over it are followed
from a start point to the middle of the box. For each class the program finds a certificate on the box; where one fails, the
box is halved for this class alone, and so on. Every certificate is tested here with the whole numbers that the Lean checker
computes. Then the files are written: UD, LU, L0, L1, .. (24 certificates each) and Piece.

data/boxes.tsv has one line a box:
    name | w0 w1 | q0 q1 | s0 s1 | sign | start | tube | parts | depth | needs | pairs | digits
start: the start point (a file of data/start). tube: U4 (order 4) or FU (linear) around U.
parts, depth: a class may have at most this many parts, and no side is halved more often than depth allows.
needs: the table of radii that the files above the box ask for (data/needs_*.json), or none = the largest radius that passes.
pairs: M1 or M3, which test tells two classes apart. digits: d or h, which numerical library made the last digits (README.md)."""
import contextlib
import io
import os
import sys
import tempfile
from fractions import Fraction
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), 'data')
sys.path.insert(0, HERE)
import digits_check


def boxes():
    with open(os.path.join(DATA, 'boxes.tsv')) as f:
        for l in f:
            if l.strip() and not l.startswith('#'):
                yield l.rstrip('\n').split('\t')


def main():
    if len(sys.argv) == 2 and sys.argv[1] == '--list':
        for r in boxes():
            print(r[0])
        return
    if len(sys.argv) != 3:
        raise SystemExit(__doc__)
    module, out = sys.argv[1], os.path.abspath(sys.argv[2])
    row = next((r for r in boxes() if module == r[0] or module.startswith(r[0] + '.')), None)
    if row is None:
        raise SystemExit('no box for ' + module)
    name, sign, start, tube, parts, depth, needs, pairs, digits = [row[0]] + row[7:15]
    want = dict(digits_check.settings(digits), OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1', MKL_NUM_THREADS='1', MODE=tube, MAXLEAF=parts, MINLOG=depth, PAIRTEST=pairs,
                MAXJUMP='0.01', WALKFIRST='256', WALKSTEPS='64')
    if needs != 'none':
        want['LEAF_ROUTER'] = os.path.join(DATA, 'needs_%s.json' % needs)
    if any(os.environ.get(k) != v for k, v in want.items()):      # these settings count only when Python starts
        env = {k: v for k, v in os.environ.items() if k not in ('OPENBLAS_CORETYPE', 'NPY_DISABLE_CPU_FEATURES', 'DIGITS', 'LEAF_ROUTER')}
        os.execve(sys.executable, [sys.executable, '-I', '-B', os.path.abspath(__file__), module, out], dict(env, **want))
    sys.set_int_max_str_digits(0)
    digits_check.before(digits)
    if os.path.isfile(os.path.join(os.environ.get('KERNELS', HERE), 'tm4k_v2.so')):
        import kt4run_v1
        kt4run_v1.on()
    else:
        print('no compiled kernels: the same result, but some sixty times slower', file=sys.stderr)
    import npa_wbox_pmf_m3_v1 as whole
    talk = io.StringIO()
    with tempfile.TemporaryDirectory() as work:
        lean = os.path.join(work, 'lean')
        with contextlib.redirect_stdout(talk):
            W = whole.tile_box(sign, start, tuple(Fraction(x) for x in row[1:7]), os.path.join(DATA, 'start', '%s_%s.json' % (sign, start)), os.path.join(work, 'box'))
            if 'WALKFAIL' in talk.getvalue():
                raise SystemExit('npa_seedwalk_v1 ended with a fault: ' + talk.getvalue().split('WALKFAIL', 1)[1][:300])
            if W['cert'] or W['open']:
                raise SystemExit('the box does not close: %d classes' % (len(W['cert']) + len(W['open'])))
            whole.emit([os.path.join(work, 'box'), name, lean])
        for d, _, fs in os.walk(lean):
            for f in fs:
                if f.endswith('.lean'):
                    t = os.path.join(out, os.path.relpath(os.path.join(d, f), lean))
                    os.makedirs(os.path.dirname(t), exist_ok=True)
                    with open(os.path.join(d, f), 'rb') as x, open(t, 'wb') as y:
                        y.write(x.read())
    print(name, 'written')
    note = digits_check.after(digits)
    if note:
        print(note, file=sys.stderr)
        sys.exit(3)


if __name__ == '__main__':
    main()
