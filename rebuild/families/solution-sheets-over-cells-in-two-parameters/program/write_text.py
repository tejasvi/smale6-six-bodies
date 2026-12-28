#!/usr/bin/env python3
"""write_text.py MODULE OUT              writes the Lean text of one module to OUT/<its path>.lean
write_text.py --all LIST OUT [JOBS]   the same for every module named in LIST, one name a line, JOBS cells at a time

Python alone, no other library. The files S<k> are computed from the tables (tiles.py), the other files stand in data/texts as they are. Every text is held against its SHA-256 in
data/sums.tsv.xz; if one differs, its name is printed and the program ends with 1."""
import hashlib, lzma, os, re, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(HERE, '..', 'data')
NAME = re.compile(r'HpG354P\.(C[0-9q]+|E)\.(.+)')
def parts(mod):
    m = NAME.fullmatch(mod)
    if not m: sys.exit('no module of this folder: ' + mod)
    return m.group(1), m.group(2)
def stored(cell, want):
    """texts that are kept as they are: a line 'name TAB bytes', then the text"""
    for kind in ('F', 'rest'):
        w = {m for m in want if (re.fullmatch(r'F[0-9]+', parts(m)[1]) is not None) == (kind == 'F')}
        if not w: continue
        with lzma.open(os.path.join(DATA, 'texts', '%s.%s.xz' % (cell, kind))) as f:
            while w:
                h = f.readline()
                if not h: sys.exit('not in the tables: ' + sorted(w)[0])
                m, n = h.decode().split('\t'); b = f.read(int(n))
                if m in w: w.discard(m); yield m, b
def tiles(cell, want):
    """the files S<k>: a line of the table begins with the kind of processor instructions with which the file was first computed, S (with AVX-512) or H (without)"""
    import tiles as T
    w = set(want)
    with lzma.open(os.path.join(DATA, 'tiles', cell + '.xz'), 'rt', encoding='ascii') as f:
        for z in f:
            if not w: return
            form, line = z.split('\t', 1); m = line[:line.index('\t')]
            if m in w: w.discard(m); yield m, T.decode(line, form == 'S').encode()
    if w: sys.exit('not in the tables: ' + sorted(w)[0])
def cell_job(cell, want, out):
    s = {}; q = set(want); bad = 0
    with lzma.open(os.path.join(DATA, 'sums.tsv.xz'), 'rt') as f:
        for z in f:
            m, h = z.rstrip('\n').split('\t')
            if m in q: s[m] = h
    a = [m for m in want if cell != 'E' and re.fullmatch(r'S[0-9]+', parts(m)[1])]; b = [m for m in want if m not in set(a)]
    for part in ([tiles(cell, a)] if a else []) + ([stored(cell, b)] if b else []):
        for m, t in part:
            p = os.path.join(out, *m.split('.')) + '.lean'; os.makedirs(os.path.dirname(p), exist_ok=True)
            q = os.path.join(os.path.dirname(p), '.%s.part%d' % (os.path.basename(p), os.getpid()))
            with open(q, 'wb') as f: f.write(t)
            os.replace(q, p)                                                      # a text appears in one step
            if hashlib.sha256(t).hexdigest() != s.get(m): bad = 1; print('NOT THE PUBLISHED TEXT:', m, file=sys.stderr)
    return bad
def main(a):
    if a[:1] == ['--cell']: sys.exit(cell_job(a[1], [l.strip() for l in open(a[2]) if l.strip()], a[3]))
    if a[:1] == ['--all'] and len(a) > 2:
        g = {}
        for l in open(a[1]):
            if l.strip(): g.setdefault(parts(l.strip())[0], []).append(l.strip())
        jobs = int(a[3]) if len(a) > 3 else 1; run = []; bad = 0
        with tempfile.TemporaryDirectory() as d:
            for c in sorted(g):
                p = os.path.join(d, c)
                with open(p, 'w') as f: f.write('\n'.join(g[c]) + '\n')
                run.append(subprocess.Popen([sys.executable, '-B', os.path.abspath(__file__), '--cell', c, p, a[2]]))
                while len(run) >= jobs: bad |= run.pop(0).wait()
            for r in run: bad |= r.wait()
        sys.exit(1 if bad else 0)
    if len(a) == 2: sys.exit(cell_job(parts(a[0])[0], [a[0]], a[1]))
    sys.exit(__doc__)
if __name__ == '__main__': main(sys.argv[1:])
