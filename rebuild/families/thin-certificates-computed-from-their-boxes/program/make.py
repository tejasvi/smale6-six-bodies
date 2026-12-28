#!/usr/bin/env python3
"""make.py MODULE OUT                  writes the Lean text of one module of this folder to OUT/<path>.lean
make.py --all OUT [PROCESSES]       writes all of them
make.py --names                     all names, one a line
make.py --check SUMS [PROCESSES]    writes nothing: computes every module named in the file SUMS (name TAB SHA-256) and compares

Plain Python is enough, and every machine gives the same digits."""
import hashlib, json, lzma, os, re, sys
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.dont_write_bytecode = True
import bounds, taylor, texts
DATA = os.path.join(os.path.dirname(HERE), 'data'); ONE = 1 << 64; NAME = re.compile(r'RK1S9P\.E6F(\d+)WP7([COK])(\d+)'); T = {}


def tables():
    """steps of the 32 programs, the families (program, set of leaves, place in the set, sign of s), the leaves of the nine sets"""
    if not T:
        read = lambda name: lzma.open(os.path.join(DATA, name), 'rt').read(); T['steps'] = json.loads(read('steps.json.xz')); T['leaves'], T['families'], places = {}, {}, {}
        for l in read('leaves.tsv.xz').splitlines(): r = l.split('\t'); T['leaves'].setdefault(r[0], []).append(r)
        for l in open(os.path.join(DATA, 'families.tsv')).read().splitlines()[1:]: n, p, s, sign = l.split('\t'); k = places[s] = places.get(s, -1) + 1; T['families'][int(n)] = p, s, k, int(sign)
    return T


def leaf(row, place, sign):
    """a line of the table as (cell, r13 from, r13 to, source, nine models, two scales): what a leaf is, for the family with this place in its set"""
    x, y, w = (int(v * ONE) for v in json.loads(row[1])); v = row[5].split(' '); a = list(map(int, v[18:24])); s, t = map(int, row[6].split(' ')[place].split(',')); models = [(x, [w]), (y, [0, w])]; free = 3
    for k in range(6):
        c, along, h = v[3 * k:3 * k + 3]; p, q = a[k // 2 * 2:k // 2 * 2 + 2]; l = [q, p, int(along)] if k % 2 else [p, -q, int(along)]
        if h != '-': l += [0] * (free - 3) + [int(h)]; free += 1                                          # each coordinate but one has a noise symbol of its own
        models.append((int(c), l))
    return (*row[1:5], models + [(sign * ONE, [0] * 8 + [int(v[24])])], (1 << 64 - s, 1 << 64 - t))


def three(job):
    """the texts C, O, K with one family and number"""
    n, i = job; t = tables(); p, s, place, sign = t['families'][n]; g = t['steps'][p]; L = []
    for row in t['leaves'][s][8 * i:8 * i + 8]:
        l = leaf(row, place, sign); R = taylor.run(g['steps'], [taylor.affine(*m) for m in l[4]] + [taylor.affine(c) for c in l[5]])
        q = {name: (*taylor.interval(R[r][0])[:2], *taylor.interval(R[r][1])[:2]) for name, r in g['rectangles']}; L.append((*l, [(r, q[name]) for name, r in g['rectangles']], bounds.bounds(q)))
    return texts.three(n, int(p), g['sign'], i, 8 * i, L)


def names(): t = tables(); return [(n, i) for n, (p, s, k, sign) in sorted(t['families'].items()) for i in range((len(t['leaves'][s]) + 7) // 8)]


def write(out, job, kinds='COK'):
    for k, text in zip('COK', three(job)):
        if k in kinds:
            p = os.path.join(out, 'RK1S9P', 'E6F%dWP7%s%d.lean' % (job[0], k, job[1])); os.makedirs(os.path.dirname(p), exist_ok=True); q = '%s.%d' % (p, os.getpid())
            with open(q, 'w', encoding='utf-8', newline='') as f: f.write(text)
            os.replace(q, p)


def write_one(a): write(*a); return 3
def sums(job): return [('RK1S9P.E6F%dWP7%s%d' % (job[0], k, job[1]), hashlib.sha256(t.encode()).hexdigest()) for k, t in zip('COK', three(job))]


def main():
    a = sys.argv[1:]; lanes = int(a[2]) if len(a) > 2 else 4
    if a[:1] == ['--names']: print('\n'.join('RK1S9P.E6F%dWP7%s%d' % (n, k, i) for n, i in names() for k in 'COK')); return
    if len(a) < 2: sys.exit(__doc__)
    if a[0] == '--all':
        with Pool(lanes) as P: print(sum(P.imap_unordered(write_one, [(a[1], j) for j in names()], 4)), 'texts written')
        return
    if a[0] == '--check':
        want = dict(l.split('\t')[:2] for l in open(a[1]).read().splitlines()); jobs = sorted({(int(m[1]), int(m[3])) for m in map(NAME.fullmatch, want)}); right = 0; other = []
        with Pool(lanes) as P:
            for r in P.imap_unordered(sums, jobs, 4):
                for name, s in r:
                    if name in want: right += want[name] == s; other += [name] * (want[name] != s)
        print(right, 'of', len(want), 'the same'); sys.exit('other: ' + ' '.join(sorted(other)[:20]) if other or right != len(want) else 0)
    m = NAME.fullmatch(a[0])
    if not m or (int(m[1]), int(m[3])) not in names(): sys.exit('%s is not a module of this folder' % a[0])
    write(a[1], (int(m[1]), int(m[3])), m[2])


if __name__ == '__main__': main()
