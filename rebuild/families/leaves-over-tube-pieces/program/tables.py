"""tables.py: how the tables lie in DATA.  tables_NN.xz: packed blocks (streams of xz) one behind the other; blocks.tsv: block, file, first byte, length of the templates, length of the coefficients (they follow at once);
index.tsv.xz: module and block.  Python 3, standard library only."""
import os, lzma
import tube_text as Q
def blocks(D): return {int(b): (f, int(o), int(p), int(q)) for b, f, o, p, q in (l.split('\t') for l in open(D + '/blocks.tsv').read().split('\n') if l)}
def index(D): return dict(l.split('\t') for l in lzma.open(D + '/index.tsv.xz', 'rt').read().split('\n') if l)
def texts(D, row, want=None):
    f, o, p, q = row
    with open(D + '/' + f, 'rb') as h: h.seek(o); a = h.read(p); b = h.read(q)
    assert len(a) == p and len(b) == q, 'the table is shorter than its list says: ' + f
    return Q.open_block(a, b, want)
def join(D, L, size=500_000_000):
    """L = [(block, file of its templates, file of its coefficients)]: writes tables_NN.xz and blocks.tsv"""
    rows = []; n = at = 0; h = open('%s/tables_%02d.xz' % (D, n), 'wb')
    for k, x, y in sorted(L):
        a, b = open(x, 'rb').read(), open(y, 'rb').read()
        if at and at + len(a) + len(b) > size: h.close(); n += 1; at = 0; h = open('%s/tables_%02d.xz' % (D, n), 'wb')
        h.write(a); h.write(b); rows.append('%d\ttables_%02d.xz\t%d\t%d\t%d\n' % (k, n, at, len(a), len(b))); at += len(a) + len(b)
    h.close(); open(D + '/blocks.tsv', 'w').writelines(rows); return n + 1
