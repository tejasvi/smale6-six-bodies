#!/usr/bin/env python3
"""certificates.py MODULE OUT              writes the Lean text of one module to OUT/<its path>.lean
certificates.py --many NAMES OUT LANES     the same for many modules (NAMES: a file with one name a line, or the word all), LANES processes

A batch of 100 certificates gives four modules (Cert, Slot, Fin, Real).  The records of the batch are read out of data/ (cells.py), the numbers that are not stored are
worked out again, and the printer that wrote the files of the proof (printer.py) writes the four texts.  A text goes out only with its sum of data/new_sums.tsv.xz."""
import contextlib, hashlib, io, json, lzma, os, re, runpy, shutil, sys, tempfile
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
DATA = os.path.join(os.path.dirname(HERE), 'data')
NAME = re.compile(r'HoTMP1\.Prod\.(Cert|Slot|Fin|Real)(\w+)V1')
_chunk = [None, None]


def table(name):
    with (lzma.open if name.endswith('.xz') else open)(os.path.join(DATA, name), 'rt', encoding='utf-8') as f:
        return [l.rstrip('\n').split('\t') for l in f if not l.startswith('#')]


def records(batch, place):
    """the records of a batch; the chunk that was read last is kept"""
    import cells
    k, a, n = place
    if _chunk[0] != k:
        with lzma.open(os.path.join(DATA, 'cells_%02d.xz' % k)) as f: _chunk[:] = [k, f.read()]
    return [dict(r, cid='%s.%d' % (batch, i)) for i, r in enumerate(cells.unpack(_chunk[1][a:a + n]))]


def write(batch, place, wanted, out):
    """wanted: module -> sum of its text; returns the modules whose text has another sum"""
    d = tempfile.mkdtemp(prefix='certificates-')
    try:
        with open(d + '/records.jsonl', 'w') as f:
            for r in records(batch, place): f.write(json.dumps(r) + '\n')
        a = sys.argv
        sys.argv = ['printer.py', d + '/records.jsonl', batch, d + '/src', d + '/list.tsv', d + '/lines.json']
        try:
            with contextlib.redirect_stdout(io.StringIO()): runpy.run_path(os.path.join(HERE, 'printer.py'), run_name='__main__')
        finally:
            sys.argv = a
        bad = []
        for m, s in sorted(wanted.items()):
            p = m.replace('.', '/') + '.lean'
            with open(d + '/src/' + p, 'rb') as f: t = f.read()
            if hashlib.sha256(t).hexdigest() != s: bad.append(m); continue
            q = os.path.join(out, p); os.makedirs(os.path.dirname(q), exist_ok=True)
            with open('%s.%d' % (q, os.getpid()), 'wb') as f: f.write(t)
            os.replace('%s.%d' % (q, os.getpid()), q)
        return bad
    finally:
        shutil.rmtree(d, ignore_errors=True)


def job(x):
    try:
        bad = write(*x); return '%s: %d texts do not have the published sum and were not written, the first is %s' % (x[0], len(bad), bad[0]) if bad else ''
    except Exception as e:
        return '%s: %s: %s' % (x[0], type(e).__name__, e)


def main(a):
    if len(a) == 2 and a[0] != '--many': names, out, lanes = [a[0]], a[1], 1
    elif len(a) == 4 and a[0] == '--many': names, out, lanes = None if a[1] == 'all' else open(a[1], encoding='utf-8').read().split(), a[2], int(a[3])
    else: print(__doc__, file=sys.stderr); return 2
    try:
        import mpmath
    except ImportError:
        print('Python needs the package mpmath: python3 -m pip install mpmath', file=sys.stderr); return 3
    sums = {m: new for m, _, new in table('new_sums.tsv.xz')}; names = sorted(sums) if names is None else names
    unknown = [n for n in names if n not in sums]
    if unknown: print('not a module of this folder: ' + unknown[0], file=sys.stderr); return 2
    place = {b: tuple(map(int, x)) for b, *x in table('batches.tsv')}; todo = {}
    for n in names: todo.setdefault(NAME.fullmatch(n).group(2), {})[n] = sums[n]
    jobs = sorted(((b, place[b], w, out) for b, w in todo.items()), key=lambda x: x[1]); os.makedirs(out, exist_ok=True)
    if lanes > 1 and len(jobs) > 1:
        from multiprocessing import Pool
        with Pool(min(lanes, len(jobs))) as p: why = [w for w in p.imap_unordered(job, jobs, chunksize=max(1, min(8, len(jobs) // lanes))) if w]
    else: why = [w for w in map(job, jobs) if w]
    for w in why: print(w, file=sys.stderr)
    return 3 if why else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
