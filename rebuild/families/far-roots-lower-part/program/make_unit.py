#!/usr/bin/env python3
"""Writes the Lean files of one box of the far roots, lower part (T = s^6, most of it below 1/4).

    python3 make_unit.py MODULE OUT      the files of the box to which MODULE belongs, below the folder OUT
    python3 make_unit.py --list          the names of all boxes

A box has three parameters w, q, s and a sign. The 120 classes of solutions of the equations over it are followed
from a start point to the middle of the box, and for each class the program finds a certificate. There are three kinds:
whole    where the certificate of a class fails, the box is halved for this class alone, and so on;
single   one certificate a class serves the whole box. These boxes came out of a grid: a box of the grid on which some class
         failed was halved along its relatively widest side, and the halves took the solutions followed so far as their start.
         Therefore the program goes down the same way from the box of the grid;
order2   one certificate of order 2 a class, on a small box (the files UD, R0 .. R3, Piece).
Every certificate is tested here with the whole numbers that the Lean checker computes. Then the files are written.

data/units.tsv has one line a box of the first two kinds:
    name | w0 w1 | q0 q1 | s0 s1 | sign | start | kind | grid | sides | parts | depth | needs | pairs | margin | piece | jump first steps | digits
start: the start point (a file of data/start). grid: the six ends of the box of the grid (kind single), sides: the lengths
with which the sides are compared. parts, depth: a class may have at most this many parts, and no side is halved more often
than depth allows (kind whole). needs: a table of radii that the files above ask for (data/needs_*.json), or none.
pairs: M1 or M3, which test tells two classes apart. margin: 1 = a part counts as closed only if its excluding expression
also passes in the light form. piece: 1 or 2, two wordings of the file Piece. jump, first, steps: how the solutions are
followed. digits: d or h (see README.md).
data/order2.tsv has one line a box of the third kind:
    name | w0 w1 | q0 q1 | s0 s1 | sign | start | writer | shift | walk | digits
writer: PMF6 (the centre of U is linear in T), PMF6ST (linear in two parameters) or PMF6STa0 (the same for w0 = 0). shift: 1 = middle
and half width of a box get a few odd units in the last place, so that no two numbers of the Lean text agree in their low 64 bits.
walk: with this many steps the solutions are followed from the start point to the middle; 0 = the start point is near enough."""
import contextlib
import io
import os
import subprocess
import sys
import tempfile
from fractions import Fraction
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), 'data')
sys.path.insert(0, HERE)
import digits_check


def units():
    for name in ('units.tsv', 'order2.tsv'):
        with open(os.path.join(DATA, name)) as f:
            for l in f:
                if l.strip() and not l.startswith('#'):
                    yield l.rstrip('\n').split('\t')


def settings(row):
    """the environment of one row"""
    one = {'OPENBLAS_NUM_THREADS': '1', 'OMP_NUM_THREADS': '1', 'MKL_NUM_THREADS': '1'}
    if len(row) == 13:
        return dict(digits_check.settings(row[12]), JITTER=row[10], **one)
    sides, parts, depth, needs, pairs, margin, piece, jump, first, steps, digits = row[11:22]
    e = dict(digits_check.settings(digits), **one, MODE='U4', MAXLEAF=parts, MINLOG=depth, PAIRTEST=pairs, KILLAWARE=margin, PIECEFORM=piece,
             MAXJUMP=jump, WALKFIRST=first, WALKSTEPS=steps, REF=sides.replace(',', ' '))
    if needs != 'none':
        e['LEAF_ROUTER'] = os.path.join(DATA, 'needs_%s.json' % needs)
    return e


def whole(row, work, lean, start):
    import npa_wbox_pmf_m3_v1 as B
    W = B.tile_box(row[7], row[8], tuple(Fraction(x) for x in row[1:7]), start, os.path.join(work, 'box'))
    if W['cert'] or W['open']:
        raise SystemExit('the box does not close: %d classes' % (len(W['cert']) + len(W['open'])))
    B.emit([os.path.join(work, 'box'), row[0], lean])


def single(row, work, lean, start):
    import npa_lighttiler_v2 as LT
    aim = [Fraction(x) for x in row[1:7]]
    box = [Fraction(x) for x in row[10].split()]
    fams, src, steps = ('A', 'B', 'E'), {}, '32'
    while True:
        got = {}
        for f in fams:
            dst = os.path.join(work, 'w%d_%s.json' % (len(os.listdir(work)), f))
            ok, msg = LT.walk(f, tuple(box), src.get(f, start), dst, steps)
            if ok:
                got[f] = dst
            elif box == aim:
                raise SystemExit('npa_seedwalk_v1 ended with a fault: %s' % msg)
        if box == aim:
            break
        if len(got) == 3:
            src, steps = got, row[20]
        rel = [(box[2 * t + 1] - box[2 * t]) / LT.REF[t] for t in range(3)]
        t = max(range(3), key=lambda k: rel[k])
        m = (box[2 * t] + box[2 * t + 1]) / 2
        if aim[2 * t + 1] <= m:
            box[2 * t + 1] = m
        else:
            assert aim[2 * t] >= m
            box[2 * t] = m
    recs = []
    for f in fams:
        o = os.path.join(work, 'rec_%s.jsonl' % f)
        LT.EM.mode_recs([LT.GX, got[f]] + [str(x) for x in box] + [f, o])
        recs.append(o)
    bad = [l[:80] for o in recs for l in open(o) if '"good": true' not in l]
    if bad:
        raise SystemExit('%d certificates do not pass, first: %s' % (len(bad), bad[0]))
    LT.EM4.mode_emitLU4([LT.GX] + [str(x) for x in box] + [lean, row[0], '0.004', '24'] + recs)


def number(s):
    a = s.split('/')
    return float(a[0]) / float(a[1]) if len(a) == 2 else float(s)


def order2(row, work, lean, start):
    import npa_lighttiler_v2 as LT
    import npa_tm2_gen_jit_v1 as G
    import npa_emit_s6f_pm_v3 as W
    a, b, c, d, e, f = [number(x) for x in row[1:7]]
    one = 1 << 20
    side = lambda x, y: '%d/%d:%d/%d' % (int(x * one) - 1, one, int(y * one) + 2, one)
    qs = ',' + side(c ** 3, d ** 3) + ',' + side(e, f)
    eq, eqe = os.path.join(DATA, 'equations_s.json'), os.path.join(DATA, 'equations_s_e.json')
    recs = []
    for fam, keys, table, box in (('A', LT.ONLY['A'], eq, side(a ** 6, b ** 6) + qs), ('B', LT.ONLY['B'], eq, side(a ** 2, b ** 2) + qs),
                                  ('R', LT.ONLY['E'], eqe, side(a ** 6, b ** 6) + qs + ',' + side(d ** -12, c ** -12))):
        seeds, o = start, os.path.join(work, fam + '.jsonl')
        if row[11] != '0':
            seeds = os.path.join(work, 'walk_%s.json' % fam)
            r = subprocess.run([sys.executable, '-I', os.path.join(HERE, 'npa_seedwalk_v1.py'), table, start, box, seeds, row[11]], env=dict(os.environ, ONLY=keys),
                               stdin=subprocess.DEVNULL, capture_output=True, text=True)
            if r.returncode or not os.path.isfile(seeds):
                raise SystemExit('npa_seedwalk_v1 ended with a fault: ' + (r.stdout + r.stderr)[-300:])
        os.environ['ONLY'] = keys
        sys.argv = ['records', table, seeds, box, o]
        G.main()
        recs.append(o)
    sys.argv = ['writer', row[9], eq, eqe] + recs + row[1:7] + [lean, row[0], '30', '1.5', '0.02']
    W.main()


def main():
    if len(sys.argv) == 2 and sys.argv[1] == '--list':
        for r in units():
            print(r[0])
        return
    if len(sys.argv) != 3:
        raise SystemExit(__doc__)
    module, out = sys.argv[1], os.path.abspath(sys.argv[2])
    row = next((r for r in units() if module == r[0] or module.startswith(r[0] + '.')), None)
    if row is None:
        raise SystemExit('no box for ' + module)
    want = settings(row)
    if any(os.environ.get(k) != v for k, v in want.items()):      # these settings count only when Python starts
        env = {k: v for k, v in os.environ.items() if k not in ('OPENBLAS_CORETYPE', 'NPY_DISABLE_CPU_FEATURES', 'DIGITS', 'LEAF_ROUTER', 'REF')}
        os.execve(sys.executable, [sys.executable, '-I', '-B', os.path.abspath(__file__), module, out], dict(env, **want))
    sys.set_int_max_str_digits(0)
    digits_check.before(row[-1])
    if os.path.isfile(os.path.join(os.environ.get('KERNELS', HERE), 'tm4k_v2.so')):
        import kt4run_v1
        kt4run_v1.on()
    else:
        print('no compiled kernels: the same result, but some sixty times slower', file=sys.stderr)
    talk = io.StringIO()
    with tempfile.TemporaryDirectory() as work:
        lean = os.path.join(work, 'lean')
        os.makedirs(lean)
        with contextlib.redirect_stdout(talk):
            (order2 if len(row) == 13 else whole if row[9] == 'whole' else single)(row, work, lean, os.path.join(DATA, 'start', '%s_%s.json' % (row[7], row[8])))
        if 'WALKFAIL' in talk.getvalue():
            raise SystemExit('npa_seedwalk_v1 ended with a fault: ' + talk.getvalue().split('WALKFAIL', 1)[1][:300])
        for d, _, fs in os.walk(lean):
            for f in fs:
                if f.endswith('.lean'):
                    t = os.path.join(out, os.path.relpath(os.path.join(d, f), lean))
                    os.makedirs(os.path.dirname(t), exist_ok=True)
                    with open(os.path.join(d, f), 'rb') as x, open(t, 'wb') as y:
                        y.write(x.read())
    print(row[0], 'written')
    note = digits_check.after(row[-1])
    if note:
        print(note, file=sys.stderr)
        sys.exit(3)


if __name__ == '__main__':
    main()
