#!/usr/bin/env python3
"""Writes the Lean texts of the first stages of tight records, of the slabs beside the face s = 0, and of the covers of a parent by its records.

  python3 -I -B write_one.py MODULE OUT                  one text, at OUT/<path of the module>.lean
  python3 -I -B write_one.py --all SUMS LANES [RAW]      every text is made and held against SUMS (module TAB SHA-256); nothing is kept; RAW gets the lines  module TAB SHA-256 of the text as made

data/modules.tsv.xz: module TAB setting TAB number of the record TAB module of the first stage (only for slabs)
data/covers.tsv.xz: module TAB form (four, refined) TAB heading TAB source or family TAB line of the parent TAB name of the parent in the library TAB link of the four quarters TAB rectangle of the parent TAB parts;
   a part is: id, module of its first stage, module and number of the packed record, module and line of the link, 1 when it was cut again, number of the record
data/settings.tsv: number, kind (s1: first stage; s1face: first stage with the slab [0, 0.1] tried; slab: another slab), program, slots kept, levels of the fine and the coarse parts, margin, lifts,
   the slab as printed and as whole numbers (centre and half width at scale 2^80), for each lift whether the slab closes
data/records/<n>.xz: 512 records each, one a line: file TAB line TAB root TAB centre and half width TAB coefficients (twelve polynomials, exponents 00 01 02 10 11 20) TAB radii"""
import hashlib
import lzma
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cover as C
import first_stage as S

DATA = S.DATA
PER = 512
EX = ((0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0))
DEPTH = 12


def settings():
    out = {}
    for l in open(os.path.join(DATA, 'settings.tsv')):
        a = l.rstrip('\n').split('\t')
        out[a[0]] = a[1:]
    return out


def modules():
    with lzma.open(os.path.join(DATA, 'modules.tsv.xz'), 'rt') as f:
        for l in f:
            yield l.rstrip('\n').split('\t')


_BLOCK = {}


def record(n):
    b = n // PER
    if b not in _BLOCK:
        _BLOCK.clear()
        _BLOCK[b] = lzma.open(os.path.join(DATA, 'records', '%03d.xz' % b), 'rt').read().split('\n')
    a = _BLOCK[b][n % PER].split('\t')
    x = [int(v) for v in a[3].split(' ')]
    c = [int(v) for v in a[4].split(' ')]
    r = [int(v) for v in a[5].split(' ')]
    P = [[(i, j, c[6 * k + m]) for m, (i, j) in enumerate(EX)] for k in range(12)]
    return S.Record(a[0] + '.jsonl', int(a[1]), a[2], x[:2], x[2:], P, r[:6], r[6:])


_STAGE = {}


def stage(n, sigma, prog, outs, F1, CLEV, margin):
    k = (n, sigma, prog, outs, F1, CLEV, margin)
    if k not in _STAGE:
        if any(q[0] != n for q in _STAGE):
            _STAGE.clear()
        _STAGE[k] = S.Stage(record(n), sigma, prog, [int(x) for x in outs.split(',')], int(F1), int(CLEV), int(margin))
    return _STAGE[k]


def text(row, first, SET):
    """row: line of the table; first: setting of the module that holds the first stage (slabs)"""
    mod, st, n, up = row[0], SET[row[1]], int(row[2]), row[3]
    kind, prog, outs, F1, CLEV, margin, lifts, lo, hi, cs, sr, closed = st[:12]
    if kind == 'slab':
        _, prog, outs, F1, CLEV, margin = SET[first][:6]
        g = stage(n, int(lifts), prog, outs, F1, CLEV, margin)
        trees, pieces, bad = g.face(int(cs), int(sr), DEPTH)
        if bad:
            raise SystemExit('the slab does not close: ' + mod)
        return S.slab_text(g, mod, '%s.G%s' % (up, lifts), up, lo, hi, int(cs), int(sr), trees, pieces)
    parts = []
    for i, x in enumerate(lifts):
        g = stage(n, int(x), prog, outs, F1, CLEV, margin)
        face = None
        if closed[i] == '1':
            trees, pieces, bad = g.face(int(cs), int(sr), DEPTH)
            if bad:
                raise SystemExit('the slab does not close: ' + mod)
            face = (lo, hi, int(cs), int(sr), trees, pieces)
        parts.append(S.stage_text(g, '%s.G%s' % (mod, x), prog, kind, face, prog == 'r5htf3hs_V1'))
    return S.module_text(parts)


def covers():
    with lzma.open(os.path.join(DATA, 'covers.tsv.xz'), 'rt') as f:
        for l in f:
            yield l.rstrip('\n').split('\t')


def cover_text(a):
    parts = []
    for p in a[8].split(';'):
        w = p.split(' ')
        parts.append(C.Part(w[0], w[1], w[2], w[3], w[4], w[5], record(int(w[7])), w[6] == '1'))
    if a[1] == 'four':
        return C.four(a[0], a[2], a[3], a[4], a[5], parts)
    edition, kind, whose = a[2].split('|')
    return C.refined(a[0], edition, kind, whose, a[3], a[4], a[5], a[6].split(' '), [int(x) for x in a[7].split(' ')], parts)


def _share(job):
    SET = settings()
    out = []
    for row, first in job:
        try:
            h = hashlib.sha256((cover_text(row) if first == 'cover' else text(row, first, SET)).encode()).hexdigest()
        except (SystemExit, Exception) as e:
            h = 'no text: %s' % str(e).replace('\n', ' ')[:200]
        out.append((row[0], h))
    return out


def every(sums, lanes, raw):
    import multiprocessing as mp
    want = dict(l.rstrip('\n').split('\t')[:2] for l in open(sums))
    R = [r for r in modules() if r[0] in want]
    setting = {r[0]: r[1] for r in modules()}
    R.sort(key=lambda r: (int(r[2]), r[0]))
    jobs, last = [], None
    for r in R:
        if not jobs or (len(jobs[-1]) >= 24 and r[2] != last):
            jobs.append([])
        jobs[-1].append((r, setting.get(r[3])))
        last = r[2]
    V = [r for r in covers() if r[0] in want]
    jobs += [[(r, 'cover') for r in V[i:i + 24]] for i in range(0, len(V), 24)]
    ok = bad = 0
    out = open(raw, 'w') if raw else None
    with mp.Pool(lanes) as p:
        for z in p.imap_unordered(_share, jobs, 1):
            for m, h in z:
                if h == want[m]:
                    ok += 1
                else:
                    bad += 1
                    print('OTHER', m, h, flush=True)
                if out:
                    out.write('%s\t%s\n' % (m, h))
            if out:
                out.flush()
    print('texts with the sum of the list %d, others %d, names of the list that are not in the table %d' % (ok, bad, len(want) - len(R) - len(V)))
    raise SystemExit(1 if bad else 0)


def main():
    if sys.argv[1] == '--all':
        every(sys.argv[2], int(sys.argv[3]), sys.argv[4] if len(sys.argv) > 4 else '')
    mod, out = sys.argv[1:3]
    row = None
    setting = {}
    for r in modules():
        setting[r[0]] = r[1]
        if r[0] == mod:
            row = r
    if row is not None:
        t = text(row, setting.get(row[3]), settings())
    else:
        t = next((cover_text(r) for r in covers() if r[0] == mod), None)
        if t is None:
            raise SystemExit('no such module in the tables: ' + mod)
    p = os.path.join(out, *mod.split('.')) + '.lean'
    os.makedirs(os.path.dirname(p), exist_ok=True)
    q = '%s.%d' % (p, os.getpid())
    with open(q, 'w', encoding='utf-8') as f:
        f.write(t)
    os.replace(q, p)


if __name__ == '__main__':
    main()
