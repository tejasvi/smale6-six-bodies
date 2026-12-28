"""all_sums.py DATA PROCESSES [LIST]: writes every text of the tables in memory and prints  module TAB SHA-256.  With LIST (module TAB SHA-256, may be packed as .xz) nothing is printed but the count of equal sums, and every name that differs"""
import sys, os, hashlib, lzma; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); sys.dont_write_bytecode = True
import tables
from multiprocessing import Pool
def one(row): return [(m, hashlib.sha256(t.encode()).hexdigest()) for m, t in tables.texts(sys.argv[1], row).items()]
if __name__ == '__main__':
    B = tables.blocks(sys.argv[1]); X = tables.index(sys.argv[1]); L = dict(l.split('\t')[:2] for l in (lzma.open if sys.argv[3].endswith('.xz') else open)(sys.argv[3], 'rt').read().split('\n') if l) if len(sys.argv) > 3 else None; seen = set(); ok = bad = 0
    with Pool(int(sys.argv[2])) as p:
        for r in p.imap_unordered(one, [B[k] for k in sorted(B)]):
            for m, s in r:
                seen.add(m)
                if L is None: print(m + '\t' + s)
                elif L.get(m) == s: ok += 1
                else: bad += 1; print('OTHER ' + m)
    assert seen == set(X), 'index and tables name other modules'
    if L is not None: print('texts written %d, same sum as in the list %d, other %d; names of the list without a text here %d' % (len(seen), ok, bad, len(set(L) - seen))); sys.exit(bad > 0)
