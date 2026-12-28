#!/usr/bin/env python3
"""Writes the Lean files of one cell of the far roots.

    python3 make_cell.py MODULE OUT      the files of the cell to which MODULE belongs, below the folder OUT
    python3 make_cell.py --list          the names of all cells

A cell is a box of three parameters and a sign. For each of the 120 roots of the equations over that box the program
finds a certificate: the root at the middle of the box by Newton's method, a polynomial that follows it over the box, an
approximate inverse and radii. Every certificate is tested here with the whole numbers that the Lean checker computes.
Then the files are written, six to nine for a cell.

data/cells.tsv has one line a cell:
    name | w0 w1 | q0 q1 | a0 a1 | sign | start | form | limit | digits
w and q are two of the parameters. The third runs from a0 to a1: it is t with T = t^3, or s with T = s^6 in form R.
form: L (light certificates), v1, v2f, v3, v4 (written out), v1f (U with a linear centre), R (certificates of order 2).
start: the start point of form R and of some cells of form v1f; the other forms take the nearest of sixteen.
limit: the largest radius that is tried for the tube around U (forms L, v1, v2f, v3, v4), or the first one (v1f, R).
digits: d or h, which numerical library made the last digits (see README.md)."""
import contextlib
import importlib
import io
import json
import os
import sys
import tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), 'data')
sys.path.insert(0, HERE)
import digits_check
WRITER = {'L': 'npa_kt4_emit_pmf_u4_v6', 'v1': 'npa_kt4_emit_pmf_u4_v1', 'v2f': 'npa_kt4_emit_pmf_u4_v2f', 'v3': 'npa_kt4_emit_pmf_u4_v3',
          'v4': 'npa_kt4_emit_pmf_u4_v4', 'v1f': 'npa_kt4_emit_pmf_v1f'}
E20 = 1 << 20


def cells():
    with open(os.path.join(DATA, 'cells.tsv')) as f:
        for l in f:
            if l.strip() and not l.startswith('#'):
                yield l.rstrip('\n').split('\t')


def number(s):
    a = s.split('/')
    return float(a[0]) / float(a[1]) if len(a) == 2 else float(s)


def down(x):
    return int(x * E20)


def up(x):
    v = int(x * E20)
    return v + 1 if v < x * E20 else v


def order4(row, work, out):
    """forms with t: start values by continuation, 120 certificates of order 4, then the writer"""
    name, w0, w1, q0, q1, t0, t1, sign, start, form, limit = row[:11]
    import npa_track_seeds_f_v1 as follow
    import npa_kt4_emit_pmf_v1 as E
    a, b, c, d, e, f = [number(x) for x in row[1:7]]
    side = '%d/' + str(E20) + ':%d/' + str(E20)
    rest = ',' + side % (down(c ** 3), up(d ** 3)) + ',' + side % (down(e), up(f))
    box = [side % (down(a ** n), up(b ** n)) + rest for n in (6, 2)]
    eq = os.path.join(DATA, 'equations_t.json')
    sa, sb = os.path.join(work, 'a.json'), os.path.join(work, 'b.json')
    if start != '-':
        folder = os.path.join(DATA, 'start-one')
        follow.TGT = {start: (0, 0, 0)}
    else:
        folder = os.path.join(DATA, 'start')
    sys.argv = ['follow', eq, folder, sign, box[0], box[1], sa, sb]
    follow.main()
    E.CANON = True
    recs = []
    for k in E.KEYS:
        o = os.path.join(work, 'rec_%s.jsonl' % k)
        E.mode_recs([eq, sb if E.KEYS.index(k) in E.FAMB else sa, w0, w1, q0, q1, t0, t1, k, o])
        recs.append(o)
    bad = [l[:80] for o in recs for l in open(o) if '"good": true' not in l]
    if bad:
        raise SystemExit('%d certificates of %s do not pass, first: %s' % (len(bad), name, bad[0]))
    os.environ['U4RHI'] = limit
    W = importlib.import_module(WRITER[form])
    if form == 'L':
        W.LIGHT = True
    if form == 'v1f':
        W.CANON, W.U2D = True, True
        W.mode_emit([eq, w0, w1, q0, q1, t0, t1, out, name, limit, '30'] + recs)
    else:
        W.mode_emit_u4([eq, w0, w1, q0, q1, t0, t1, out, name, '0.006', '30'] + recs)


def order2(row, work, out):
    """form R: certificates of order 2 over (w, q, s), then the writer"""
    name, w0, w1, q0, q1, s0, s1, sign, start, form, limit = row[:11]
    import npa_tm2_gen_jit_v1 as G
    import npa_emit_s6f_pm_v3 as W
    a, b, c, d, e, f = [number(x) for x in row[1:7]]
    side = lambda x, y: '%d/%d:%d/%d' % (int(x * E20) - 1, E20, int(y * E20) + 2, E20)
    qs = ',' + side(c ** 3, d ** 3) + ',' + side(e, f)
    eq, eqe = os.path.join(DATA, 'equations_s.json'), os.path.join(DATA, 'equations_s_e.json')
    seeds = os.path.join(DATA, 'start-s', '%s_%s.json' % (sign, start))
    os.environ['JITTER'] = '1'
    recs = []
    for fam, keys, table, box in (('A', 'PFcP,PFcM,PFf,PFcTPM,PFcTMP', eq, side(a ** 6, b ** 6) + qs), ('B', 'PFdP,PFdM,PFdTPM,PFdTMP', eq, side(a ** 2, b ** 2) + qs),
                                  ('R', 'PFe', eqe, side(a ** 6, b ** 6) + qs + ',' + side(d ** -12, c ** -12))):
        o = os.path.join(work, fam + '.jsonl')
        os.environ['ONLY'] = keys
        sys.argv = ['records', table, seeds, box, o]
        G.main()
        recs.append(o)
    sys.argv = ['writer', 'PMF6ST', eq, eqe] + recs + [w0, w1, q0, q1, s0, s1, out, name, '30', '1.5', limit]
    W.main()


def main():
    if len(sys.argv) == 2 and sys.argv[1] == '--list':
        for r in cells():
            print(r[0])
        return
    if len(sys.argv) != 3:
        raise SystemExit(__doc__)
    module, out = sys.argv[1], os.path.abspath(sys.argv[2])
    row = next((r for r in cells() if module == r[0] or module.startswith(r[0] + '.')), None)
    if row is None:
        raise SystemExit('no cell for ' + module)
    want = dict(digits_check.settings(row[11]), OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1', MKL_NUM_THREADS='1')
    if any(os.environ.get(k) != v for k, v in want.items()):      # these settings count only when Python starts
        env = {k: v for k, v in os.environ.items() if k not in ('OPENBLAS_CORETYPE', 'NPY_DISABLE_CPU_FEATURES', 'DIGITS')}
        os.execve(sys.executable, [sys.executable, '-I', '-B', os.path.abspath(__file__), module, out], dict(env, **want))
    sys.set_int_max_str_digits(0)
    digits_check.before(row[11])
    if os.path.isfile(os.path.join(os.environ.get('KERNELS', HERE), 'tm4k_v2.so')):
        import kt4run_v1
        kt4run_v1.on()
    else:
        print('no compiled kernels: the same result, but some sixty times slower', file=sys.stderr)
    os.makedirs(out, exist_ok=True)
    talk = io.StringIO()
    with tempfile.TemporaryDirectory() as work:
        with contextlib.redirect_stdout(talk):
            (order2 if row[9] == 'R' else order4)(row, work, work)
        for d, _, fs in os.walk(work):
            for f in fs:
                if f.endswith('.lean'):
                    t = os.path.join(out, os.path.relpath(os.path.join(d, f), work))
                    os.makedirs(os.path.dirname(t), exist_ok=True)
                    with open(os.path.join(d, f), 'rb') as x, open(t, 'wb') as y:
                        y.write(x.read())
    print(row[0], 'written')
    note = digits_check.after(row[11])
    if note:
        print(note, file=sys.stderr)
        sys.exit(3)


if __name__ == '__main__':
    main()
