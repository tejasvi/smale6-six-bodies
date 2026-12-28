#!/usr/bin/env python3
"""make.py MODULE OUT              the Lean text of one module of this folder, at OUT/<path of the module>.lean
make.py --all OUT LANES         all 24,113 texts (3.5 GB), LANES processes side by side
make.py --list FILE OUT LANES   the modules named in FILE, one a line
With --sums FILE (lines MODULE TAB SHA-256) nothing is kept: every text is held against its sum, and the names of the texts that differ are printed.
With --sums - the sums themselves are printed, one line a text.

Three kinds of modules: PK2.<box> (one small box of three parameters with its certificate; boxes.py), KSL3K.L.<box> (what is said about the solution of that box;
layK_emit_v2, v3, v5, T1) and the joins KSL3K.G.., GS.., GSL.., GC.., KL.. (stored texts, data/joins.tar.xz).
Needed: Python 3.8 or newer without packages, and a C compiler (cc, or CC=...).  The digits do not depend on the machine."""
import hashlib, lzma, os, subprocess, sys, tarfile, tempfile
from concurrent.futures import ThreadPoolExecutor

PROG = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(PROG), 'data')
path = lambda m: m.replace('.', '/') + '.lean'


def table():
    """box -> (set of groups, group, writer), line for the writer"""
    t = {}
    for l in lzma.open(DATA + '/table.tsv.xz', 'rt'):
        f = l.rstrip('\n').split('\t')
        t[f[0]] = (f[1], f[0].rsplit('C', 1)[0], f[2]), ' '.join([f[0]] + f[3:])
    return t


def libraries(d):
    """the two C programs, compiled once; BOX_LIBS = a folder that holds numbers.so and row_test.so already"""
    if 'BOX_LIBS' in os.environ: return
    for n in ('numbers', 'row_test'):
        for own in (['-march=native'], []):                            # the processor's own instructions: speed, not digits
            r = subprocess.run([os.environ.get('CC', 'cc'), '-O3', '-ffp-contract=off'] + own + ['-shared', '-fPIC', '-o', '%s/%s.so' % (d, n), '%s/%s.c' % (PROG, n), '-lm'],
                               stderr=subprocess.PIPE, universal_newlines=True)
            if r.returncode == 0: break
        else: sys.exit(r.stderr)
    os.environ['BOX_LIBS'] = d


def call(program, *a):
    r = subprocess.run([sys.executable, '-I', '-B', os.path.join(PROG, program)] + list(a), stdout=subprocess.PIPE, stderr=subprocess.PIPE, universal_newlines=True)
    if r.returncode:
        print(r.stderr[-2000:], file=sys.stderr)
        sys.exit(r.returncode)
    return r.stdout


def lot(key, boxes, cells, want, done):
    """the wanted texts of some boxes of one group"""
    with tempfile.TemporaryDirectory() as d:
        call('boxes.py', d, key[1], cells[key[:2]], *[n for n, _ in boxes])
        lines = [l for n, l in boxes if 'KSL3K.L.' + n in want]
        if lines:
            with open(d + '/table', 'w') as f: f.write('\n'.join(lines) + '\n')
            s = call(key[2] + '.py', PROG, PROG + '/lean/KSL3', d + '/KSL3K/L', 'L', d + '/table', d)
            if s.count('OK ') != len(lines): sys.exit(s)
        for n, _ in boxes:
            for m in ('PK2.' + n, 'KSL3K.L.' + n):
                if m in want: done(m, '%s/%s' % (d, path(m)))


def main(a):
    sums, show, lanes = None, False, 1
    if '--sums' in a:
        i = a.index('--sums')
        show = a[i + 1] == '-'
        sums = {} if show else dict(l.split('\t')[:2] for l in open(a[i + 1]).read().split('\n') if l)
        del a[i:i + 2]
    t = table()
    with tarfile.open(DATA + '/joins.tar.xz') as f: joins = {m.name[:-5].replace('/', '.'): f.extractfile(m).read() for m in f if m.isfile()}
    every = list(joins) + [k + n for n in t for k in ('PK2.', 'KSL3K.L.')]
    if a[0] == '--all': want, out, lanes = every, a[1], int(a[2])
    elif a[0] == '--list': want, out, lanes = [m for m in open(a[1]).read().split('\n') if m], a[2], int(a[3])
    else: want, out = a[:1], a[1]
    want, other = set(want), []
    unknown = want - set(every)
    if unknown: sys.exit('not in this folder: ' + ' '.join(sorted(unknown)[:10]))

    def done(m, file, text=None):
        if text is None:
            with open(file, 'rb') as f: text = f.read()
        if sums is None:
            p = os.path.join(os.path.abspath(out), path(m))
            q = '%s.%d.part' % (p, os.getpid())                        # renamed at the end: several calls may write into one folder
            os.makedirs(os.path.dirname(p), exist_ok=True)
            with open(q, 'wb') as f: f.write(text)
            os.replace(q, p)
            return
        s = hashlib.sha256(text).hexdigest()
        if show: sys.stdout.write('%s\t%s\n' % (m, s))
        elif s != sums.get(m):
            other.append(m)
            sys.stdout.write('%s\t%s\n' % ('OTHER' if m in sums else 'NO SUM GIVEN', m))

    for m in joins:
        if m in want: done(m, None, joins[m])
    groups = {}
    for n, (key, line) in t.items():
        if 'PK2.' + n in want or 'KSL3K.L.' + n in want: groups.setdefault(key, []).append((n, line))
    if groups:
        with tempfile.TemporaryDirectory() as d, ThreadPoolExecutor(lanes) as pool:
            libraries(d)
            cells, files = {}, {'%s.%s.jsonl' % k[:2]: k[:2] for k in groups}                  # middle, half-widths and start value of the boxes, one file for a group
            with tarfile.open(DATA + '/cells.tar.xz') as f:
                for m in f:
                    if m.name in files:
                        cells[files[m.name]] = '%s/%s' % (d, m.name)
                        with open(cells[files[m.name]], 'wb') as g: g.write(f.extractfile(m).read())
            lots = [(k, v[i:i + 8]) for k, v in groups.items() for i in range(0, len(v), 8)]
            list(pool.map(lambda x: lot(x[0], x[1], cells, want, done), lots))
    if sums: print('texts %d, other %d' % (len(want), len(other)))
    return 1 if other else 0


if __name__ == '__main__':
    if len(sys.argv) < 3: sys.exit(__doc__)
    sys.exit(main(sys.argv[1:]))
