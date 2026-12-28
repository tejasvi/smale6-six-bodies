"""make.py OUT MODULE .. : writes the Lean texts of the modules to OUT/<module>.lean.   MODULE may be  all:<beginning>  for every module whose name begins so.   make.py --list : the names of all modules
make.py --sums NUMBER .. : for every text of these tables one line, module and SHA-256 of the text; nothing is written to a file.
data/index.tsv: number of the table, number of its files, first and last module (in the order of their letters).   End: 0 all written, 1 a name is not known."""
import gzip, hashlib, os, sys
sys.path[:0] = [os.path.dirname(os.path.abspath(__file__))]
import table
DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data')
def index(): return [l.rstrip('\n').split('\t') for l in open(DATA + '/index.tsv') if l[0] != '#']
def read(k): return bytes.fromhex(gzip.open('%s/tables/%s.tab.gz' % (DATA, k), 'rt').read())
def write(out, m, s):
    p = '%s/%s.lean' % (out, m.replace('.', '/')); os.makedirs(os.path.dirname(p), exist_ok=True); q = '%s.part%d' % (p, os.getpid())
    with open(q, 'w', encoding='utf-8', newline='\n') as f: f.write(s)
    os.replace(q, p)
def main(out, names):
    left = {n for n in names if not n.startswith('all:')}; beg = tuple(sorted({n[4:] for n in names if n.startswith('all:')})); used = set()
    for k, n, a, z in index():
        if not any(a <= m <= z for m in left) and not any(a[:len(b)] <= b <= z[:len(b)] for b in beg): continue
        b = read(k)
        if not beg and not left & set(table.names(b)): continue
        for m, s in table.texts(b, lambda m: m in left or beg and m.startswith(beg)): write(out, m, s); left.discard(m); used |= {b for b in beg if m.startswith(b)}
    for n in sorted(left | {'all:' + b for b in beg if b not in used}): print('not a module of this folder: ' + n, file=sys.stderr)
    return int(bool(left) or len(used) < len(beg))
if __name__ == '__main__':
    a = sys.argv[1:]
    if a == ['--list']:
        for r in index(): print('\n'.join(table.names(read(r[0]))))
    elif a[:1] == ['--sums']:
        for k in a[1:]:
            for m, s in table.texts(read(k)): print(m + '\t' + hashlib.sha256(s.encode()).hexdigest())
    elif len(a) >= 2: sys.exit(main(a[0], a[1:]))
    else: raise SystemExit(__doc__)
