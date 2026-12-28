"""make_tables.py TEXTS SUMS WORK DATA PROCESSES: the tables out of the texts.
TEXTS/<package>/<name>.lean; SUMS: module TAB SHA-256 of its text; WORK gets one file of templates and one of coefficients for each block, DATA the joined tables, blocks.tsv and index.tsv.xz.
Every text is held against its sum, taken apart, put together again and compared; after a block is written it is read back from its files and every text is held against its sum once more."""
import sys, os, hashlib, lzma; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); sys.dont_write_bytecode = True
import tube_text as Q, tables
from multiprocessing import Pool
def one(job):
    k, names = job; t = []
    for m, s in names:
        b = open('%s/%s.lean' % (TEXTS, m.replace('.', '/')), 'rb').read(); assert hashlib.sha256(b).hexdigest() == s, 'sum of ' + m; t.append((m, b.decode()))
    a, b = Q.pack(t); f = '%s/b%04d' % (WORK, k); open(f + '.tpl.xz', 'wb').write(a); open(f + '.num.xz', 'wb').write(b); R = Q.open_block(open(f + '.tpl.xz', 'rb').read(), open(f + '.num.xz', 'rb').read())
    assert len(R) == len(names) and all(hashlib.sha256(R[m].encode()).hexdigest() == s for m, s in names), 'block %d read back' % k
    return k, [m for m, _ in names], len(a), len(b)
if __name__ == '__main__':
    TEXTS, SUMS, WORK, DATA, P = sys.argv[1:5] + [int(sys.argv[5])]; os.makedirs(WORK, exist_ok=True); os.makedirs(DATA, exist_ok=True); path = lambda m: '%s/%s.lean' % (TEXTS, m.replace('.', '/'))
    L = sorted(tuple(l.rstrip('\n').split('\t')[:2]) for l in open(SUMS)); no = {m for m, _ in L if not os.path.exists(path(m))}; print('names %d, without a text %d: %s' % (len(L), len(no), ' '.join(sorted(no)[:40])), flush=True)
    assert len(no) <= int(os.environ.get('MISSING', '0')), 'texts are missing'; L = [x for x in L if x[0] not in no]; J = []; cur = []; size = 0
    for m, s in L:        # a block: neighbours by name, some 150 MB of texts
        z = os.path.getsize(path(m))
        if cur and size + z > float(os.environ.get('BLOCK', '150e6')): J.append(cur); cur = []; size = 0
        cur.append((m, s)); size += z
    if cur: J.append(cur)
    ix = []; ta = tb = 0; K = []
    with Pool(P) as p:
        for n, (k, names, a, b) in enumerate(p.imap_unordered(one, list(enumerate(J)), chunksize=1)): ix += [(m, k) for m in names]; ta += a; tb += b; K.append((k, '%s/b%04d.tpl.xz' % (WORK, k), '%s/b%04d.num.xz' % (WORK, k))); print('block %d: %d texts, %d + %d bytes; %d of %d blocks' % (k, len(names), a, b, n + 1, len(J)), flush=True)
    open(DATA + '/index.tsv.xz', 'wb').write(lzma.compress(''.join('%s\t%d\n' % x for x in sorted(ix)).encode(), preset=9)); n = tables.join(DATA, K); print('ALL %d texts in %d blocks, %d tables, templates %.1f MB, numbers %.1f MB, every text byte for byte' % (len(ix), len(J), n, ta / 1e6, tb / 1e6))
