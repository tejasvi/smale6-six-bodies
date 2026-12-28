"""print_texts.py MODULE OUT        writes the Lean text of one module at OUT/<its path>.lean
   print_texts.py all OUT [LANES]   writes all texts, book after book, LANES side by side
Every text is held against its SHA-256 (data/index.tsv.xz) before it is written.  Reads only ../data beside this file.  Standard library only."""
import hashlib, lzma, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); import tables
DATA = os.path.join(os.path.dirname(HERE), 'data')


def index():
    """module -> (book, sha256)"""
    d = {}
    for l in lzma.open(os.path.join(DATA, 'index.tsv.xz'), 'rt'):
        m, b, h = l.rstrip('\n').split('\t'); d[m] = (b, h)
    return d


def write(module, text, want, out):
    b = text.encode('utf-8')
    if hashlib.sha256(b).hexdigest() != want: raise SystemExit('the text of %s has another sum' % module)
    p = os.path.join(out, *module.split('.')) + '.lean'; os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, 'wb') as f: f.write(b)


def _told(f):
    """a stop inside a worker reaches the main process: a pool passes on errors, but not SystemExit"""
    def g(*a):
        try: return f(*a)
        except SystemExit as e: raise RuntimeError(e.code) from None
    g.__name__, g.__qualname__, g.__module__, g.__doc__ = f.__name__, f.__qualname__, f.__module__, f.__doc__; return g


@_told
def book(a):
    b, sums, out = a; n = 0
    for m, t in tables.read_book(os.path.join(DATA, b)): write(m, t, sums[m], out); n += 1
    if n != len(sums): raise SystemExit('%s: %d texts of %d' % (b, n, len(sums)))
    return n


def main():
    if len(sys.argv) < 3: raise SystemExit(__doc__)
    what, out = sys.argv[1:3]; I = index()
    if what != 'all':
        if what not in I: raise SystemExit('no such module here: ' + what)
        b, h = I[what]
        for m, t in tables.read_book(os.path.join(DATA, b), what): write(m, t, h, out); return
        raise SystemExit('%s does not stand in %s' % (what, b))
    B = {}
    for m, (b, h) in I.items(): B.setdefault(b, {})[m] = h
    J = [(b, s, out) for b, s in sorted(B.items())]; lanes = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    if lanes > 1:
        import multiprocessing as mp
        with mp.Pool(lanes) as p: n = sum(p.imap_unordered(book, J, chunksize=1))
    else: n = sum(map(book, J))
    print('texts written', n)


if __name__ == '__main__': main()
