"""make_texts.py NAME|@LIST|all OUT [LANES]: writes the Lean files of the boxes at the singular curves and holds each against its SHA-256."""
import hashlib
import multiprocessing
import os
import sys
import time

import boxes
import first_curve
import lean_text
import lean_text_first
import second_curve

TABLE, CURVE = {}, {}


def table(name):
    if name not in TABLE:
        TABLE[name] = boxes.Table(name)
        CURVE[name] = boxes.Curve(first_curve if name == 'first' else second_curve, name)
    return TABLE[name], CURVE[name]


def sums():
    with open(os.path.join(boxes.DATA, 'sums.tsv')) as f:
        return dict(line.split() for line in f)


JOB = {}


def one_class(i):
    return JOB['one'](JOB['starts'][i])


def spread(lanes):
    """a map over the classes of one box in several processes"""
    def run(one, starts):
        JOB.update(one=one, starts=starts)
        with multiprocessing.get_context('fork').Pool(lanes) as pool:
            return pool.map(one_class, range(len(starts)), 1)
    return run if lanes > 1 else map


def curve_of(name):
    return 'first' if name.startswith('CSR.') else 'second'


def write(name, lanes=1):
    t0 = time.time()
    t, c = table(curve_of(name))
    box, starts = t.box(name)
    try:
        s = (lean_text_first if box.curve is first_curve else lean_text).text(boxes.compute(c, box, starts, spread(lanes)))
    except ArithmeticError as x:
        return name, 'FAILED ' + str(x), time.time() - t0
    p = os.path.join(OUT, *name.split('.')) + '.lean'
    os.makedirs(os.path.dirname(p), exist_ok=True)
    part = '%s.part%d' % (p, os.getpid())
    with open(part, 'w', encoding='utf-8') as f:
        f.write(s)
    os.replace(part, p)
    good = hashlib.sha256(s.encode()).hexdigest() == SUMS[name]
    return name, 'right' if good else 'OTHER TEXT', time.time() - t0


if __name__ == '__main__':
    what, OUT, lanes = sys.argv[1], sys.argv[2], int(sys.argv[3]) if len(sys.argv) > 3 else 1
    SUMS = sums()
    curves = [k for k in ('first', 'second') if os.path.exists(os.path.join(boxes.DATA, k + '_boxes.tsv'))]
    rows = {n for k in curves for n in table(k)[0].rows}
    names = sorted(rows) if what == 'all' else open(what[1:]).read().split() if what[0] == '@' else [what]
    unknown = [n for n in names if n not in rows]
    if unknown:
        sys.exit('no such text in this program: %s' % ' '.join(unknown[:5]))
    for k in sorted({curve_of(n) for n in names}):
        table(k)[0].load()
    bad = 0
    if len(names) == 1:
        results = [write(names[0], lanes)]
    else:
        pool = multiprocessing.get_context('fork').Pool(lanes)
        results = pool.imap_unordered(write, names)
    for name, state, seconds in results:
        bad += state != 'right'
        print(name, state, '%.0f s' % seconds, flush=True)
    print('%d texts, %d right' % (len(names), len(names) - bad))
    sys.exit(bad > 0)
