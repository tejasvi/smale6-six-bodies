"""make.py MODULE OUT | --all OUT [PROCESSES] | --list : see make.sh and README.md.
data/index.tsv.zst has one line a file: module, number of the table, first byte, number of bytes; data/texts-<n>.zst holds the saved texts one behind the other, with @mid@ in the place of every list that midlist.py computes again."""
import sys, os, subprocess, multiprocessing
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, HERE + '/program'); import midlist
LAST = [None, b'']
def unpacked(name): return subprocess.run(['zstd', '-dcq', '--long=27', HERE + '/data/' + name], stdout=subprocess.PIPE, check=True).stdout
def index(): return [l.split('\t') for l in unpacked('index.tsv.zst').decode().split('\n') if l]
def make(out, module, table, first, size):
    if LAST[0] != table: LAST[:] = [table, unpacked('texts-%s.zst' % table)]
    t = midlist.whole(LAST[1][int(first):int(first) + int(size)].decode()); f = '%s/%s.lean' % (out, module.replace('.', '/')); os.makedirs(os.path.dirname(f), exist_ok=True)
    with open(f + '.part', 'w', encoding='utf-8') as o: o.write(t)
    os.replace(f + '.part', f)
def some(x):
    for l in x[1]: make(x[0], *l)
    return len(x[1])
if __name__ == '__main__':
    I = index()
    if sys.argv[1] == '--list': print('\n'.join(l[0] for l in I))
    elif sys.argv[1] == '--all':
        P = {}
        for l in I: P.setdefault(l[1], []).append(l)
        J = [(sys.argv[2], v[i:i + 40]) for v in P.values() for i in range(0, len(v), 40)]
        with multiprocessing.Pool(int(sys.argv[3]) if len(sys.argv) > 3 else 1) as pool: print(sum(pool.imap_unordered(some, J)), 'files written')
    else:
        l = next((l for l in I if l[0] == sys.argv[1]), None)
        if l is None: raise SystemExit('no such file here: ' + sys.argv[1])
        make(sys.argv[2], *l)
