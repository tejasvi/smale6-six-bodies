#!/usr/bin/env python3
"""write.py: the files of windows with paired labels that hold sentences and no numbers, out of the tables in data/.
  write.py MODULE OUT          one text, written to OUT/<path of the module>.lean
  write.py --all OUT LANES     all texts
  write.py --sums LANES        no texts, only the SHA-256 of each (module TAB sum), to standard output
  write.py --list              the names of all modules
Plain Python 3 and the program zstd, nothing else."""
import sys, os, re, subprocess, hashlib, json, multiprocessing
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.dont_write_bytecode = True
import sentences
DATA = os.path.join(HERE, '..', 'data', ''); WHERE = {}


def unpacked(p):
    r = subprocess.run(['zstd', '-dcq', '--long=27', DATA + p], stdout=subprocess.PIPE)
    if r.returncode: sys.exit('cannot unpack data/' + p)
    return r.stdout.decode()


def index():
    """the table that holds each window (the common beginning of its module names)"""
    if not WHERE: WHERE.update(l.split('\t') for l in unpacked('index.zst').split('\n') if l)
    return WHERE


def table(k):
    """the windows of one table: (name, [(rest of the module name, state, text), ..])"""
    L = unpacked('books/%s.zst' % k).split('\n'); i = 0; w = None
    while i < len(L) and L[i]:
        if L[i][0] == '=':
            if w: yield w
            w = (L[i][1:], []); i += 1; continue
        m, s, n = L[i].split('\t'); n = int(n); w[1].append((m, s, '\n'.join(L[i + 1:i + 1 + n]))); i += 1 + n
    if w: yield w


def texts(window, only=None):
    """the texts of a window, or the one text of the module only.  Its entries: N = the counts of a part of the window and the module of its first stage, C and H = a row of sentences.py
    for the files C<n> and for Hok2 of the part before it, T = a whole text with a mark in the place of the window's name"""
    W, L = window; E = S = counts = None
    for m, s, t in L:
        if s == 'N': E = W + m; S, *counts = json.loads(t); S = W + S if S[0] == '.' else S
        elif s == 'C':
            if not only or re.fullmatch(re.escape(E) + r'\.C\d+', only): yield from ((n, x) for n, x in sentences.c_files(E, S, counts, t) if only in (None, n))
        elif only and only != W + m: continue
        elif s == 'H': yield W + m, sentences.hok_file(E, S, counts, t)
        else: yield W + m, t.replace('«W»', W)


def names(window):
    W, L = window
    for m, s, t in L:
        if s == 'C': yield from (W + m + str(n) for n in range(sum(int((x.split('x') + ['1'])[1]) for x in t.split())))
        elif s != 'N': yield W + m


def write(out, module, t):
    p = out + '/' + module.replace('.', '/') + '.lean'; os.makedirs(os.path.dirname(p), exist_ok=True); q = '%s.part%d' % (p, os.getpid())
    with open(q, 'w', encoding='utf-8', newline='\n') as f: f.write(t)
    os.replace(q, p)


def job(a):
    window, out = a; r = []
    for m, t in texts(window):
        if out: write(out, m, t); r.append(m)
        else: r.append(m + '\t' + hashlib.sha256(t.encode()).hexdigest())
    return r


def main(a):
    if not a or a[0] in ('-h', '--help'): sys.exit(__doc__)
    tables = sorted(set(index().values()))
    if a[0] == '--list':
        for k in tables: print('\n'.join(m for w in table(k) for m in names(w)))
        return 0
    if a[0] in ('--all', '--sums'):
        out = a[1] if a[0] == '--all' else None; n = 0; sentences.forms()
        with multiprocessing.get_context('fork').Pool(int(a[-1])) as P:
            for r in P.imap_unordered(job, ((w, out) for k in tables for w in table(k)), 4):
                n += len(r)
                if not out and r: print('\n'.join(r))
        print(n, 'texts', file=sys.stderr); return 0
    if len(a) != 2: sys.exit(__doc__)
    m = a[0]
    for x in (m.rsplit('.', 1)[0], m.rsplit('.', 2)[0]):
        for v in table(index()[x]) if x in index() else ():
            if v[0] == x:
                for n, t in texts(v, m): write(a[1], n, t); return 0
    print('no such module here: ' + m, file=sys.stderr); return 2


if __name__ == '__main__': sys.exit(main(sys.argv[1:]))
