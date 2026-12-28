#!/usr/bin/env python3
"""write_text.py MODULE OUT              writes the Lean text of one module to OUT/<its path>.lean
write_text.py --all LIST OUT [JOBS]   the same for every module named in LIST, one name a line, JOBS cells at a time

The files S<k> are computed (tiles.py), the other files stand in data/texts as they are. Every text is held against its SHA-256 in data/sums.tsv.xz before it is written."""
import hashlib, lzma, multiprocessing, os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(HERE, '..', 'data'); sys.path.insert(0, HERE)
NAME = re.compile(r'HSHP\.(C[0-9]+)\.(S[0-9]+|T[0-9]+|L|Cell)')
def cell_of(mod):
    m = NAME.fullmatch(mod)
    if not m: sys.exit('no module of this folder: ' + mod)
    return m.group(1)
def texts(cell, want):
    """the module names of want with their texts"""
    a = {m for m in want if '.S' in m}; b = set(want) - a
    if a:
        import tiles
        with lzma.open(os.path.join(DATA, 'tiles', cell + '.xz'), 'rt', encoding='ascii') as f:
            for z in f:                              # the kind of processor of the first computation, then the line
                kind, line = z.split('\t', 1); m = line.split('\t', 1)[0]
                if m in a: a.discard(m); yield m, tiles.decode(line, kind == 'S').encode()
                if not a: break
    if b:
        with lzma.open(os.path.join(DATA, 'texts', cell + '.xz')) as f:
            for h in f:                              # name TAB number of bytes, then the text
                m, n = h.decode().split('\t'); t = f.read(int(n))
                if m in b: b.discard(m); yield m, t
                if not b: break
    if a or b: sys.exit('not in the tables: ' + sorted(a | b)[0])
def sums():
    with lzma.open(os.path.join(DATA, 'sums.tsv.xz'), 'rt', encoding='ascii') as f: return dict(l.split() for l in f)
def write(job):
    cell, want, out, S = job; n = 0
    for m, t in texts(cell, want):
        if hashlib.sha256(t).hexdigest() != S[m]: sys.exit('the text of %s has another sum than the table' % m)
        p = os.path.join(out, *m.split('.')) + '.lean'; os.makedirs(os.path.dirname(p), exist_ok=True); n += 1
        q = '%s.part%d' % (p, os.getpid())
        with open(q, 'wb') as f: f.write(t)
        os.replace(q, p)
    return n
def told(job):
    """write(job) for the pool: (number of texts, None), or (0, the sentence with which it gave up). A process of a pool that ends by itself never answers, and the call would wait for it for ever"""
    try: return write(job), None
    except SystemExit as e: return 0, str(e)
    except Exception as e: return 0, '%s: %s' % (type(e).__name__, e)
def main(a):
    if a[:1] == ['--all'] and len(a) > 2: L = sorted({l.strip() for l in open(a[1]) if l.strip()}); out = a[2]; jobs = int(a[3]) if len(a) > 3 else 1
    elif len(a) == 2 and a[0][:1] != '-': L = [a[0]]; out = a[1]; jobs = 1
    else: sys.exit(__doc__)
    g = {}
    for m in L: g.setdefault(cell_of(m), []).append(m)
    S = sums(); J = [(c, w, out, {m: S[m] for m in w}) for c, w in sorted(g.items(), key=lambda t: -len(t[1]))]
    if jobs > 1:
        with multiprocessing.Pool(jobs) as p: got = list(p.imap_unordered(told, J))
        said = sorted({x for k, x in got if x})
        if said: sys.exit('\n'.join(said[:3] + (['and %d more such sentences' % (len(said) - 3)] if len(said) > 3 else [])))
        n = sum(k for k, x in got)
    else: n = sum(map(write, J))
    print('%d texts written, every one with the sum of the table' % n)
if __name__ == '__main__': main(sys.argv[1:])
