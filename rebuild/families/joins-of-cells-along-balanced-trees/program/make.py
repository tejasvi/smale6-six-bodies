"""make.py OUT MODULE .. : writes the Lean texts of the modules to OUT/<module>.lean.   MODULE may be  all:<beginning>  for every module whose name begins so.   make.py --list : the names of all modules
make.py --sums NUMBER .. : for every text of these tables one line, module and SHA-256 of the text; nothing is written to a file.
data/index.tsv: one line for every form of names (digits as #) in a table: number of the table, number of its files of this form, the first and the last one in the order of their numbers.
End: 0 all written, 1 a name is not known."""
import gzip, hashlib, os, re, sys
sys.path[:0] = [os.path.dirname(os.path.abspath(__file__))]
import table
DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data')
def index(): return [l.rstrip('\n').split('\t') for l in open(DATA + '/index.tsv') if l[0] != '#']
def tables(): return sorted({r[0] for r in index()})
def read(k): return bytes.fromhex(gzip.open('%s/tables/%s.tab.gz' % (DATA, k), 'rt').read())
def form(n): return re.sub(r'\d+', '#', n)
def key(n): return [(0, int(x), '') if x.isdigit() else (1, 0, x) for x in re.split(r'(\d+)', n) if x]
def write(out, m, s):
    p = '%s/%s.lean' % (out, m.replace('.', '/')); os.makedirs(os.path.dirname(p), exist_ok=True); q = '%s.part%d' % (p, os.getpid())
    with open(q, 'w', encoding='utf-8', newline='\n') as f: f.write(s)
    os.replace(q, p)
def main(out, names):
    left = {n for n in names if not n.startswith('all:')}; beg = tuple(sorted({n[4:] for n in names if n.startswith('all:')})); used = set(); F = {}
    for m in left: F.setdefault(form(m), []).append(m)
    for k in sorted({k for k, n, a, z in index() if beg or any(key(a) <= key(m) <= key(z) for m in F.get(form(a), []))}):
        b = read(k); N = [m for m in table.names(b) if m in left or beg and m.startswith(beg)]
        if not N: continue
        last = N[-1]
        for m, s in table.texts(b, set(N).__contains__):
            write(out, m, s); left.discard(m); used |= {b for b in beg if m.startswith(b)}
            if m == last: break
    for n in sorted(left | {'all:' + b for b in beg if b not in used}): print('not a module of this folder: ' + n, file=sys.stderr)
    return int(bool(left) or len(used) < len(beg))
if __name__ == '__main__':
    a = sys.argv[1:]
    if a == ['--list']:
        for k in tables(): print('\n'.join(table.names(read(k))))
    elif a[:1] == ['--sums']:
        for k in a[1:]:
            for m, s in table.texts(read(k)): print(m + '\t' + hashlib.sha256(s.encode()).hexdigest())
    elif len(a) >= 2: sys.exit(main(a[0], a[1:]))
    else: raise SystemExit(__doc__)
