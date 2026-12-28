"""make.py OUT MODULE .. : writes the Lean texts of the modules to OUT/<path>.lean.   MODULE may be  all:<beginning>  for every module whose name begins so.   make.py --list : the names of all modules
make.py --sums KIND NUMBER .. : for every text of these tables (KIND = covers or closings) one line, module and SHA-256 of the text; nothing is written to a file.
data/index.tsv: number of the table, number of its covers, first and last unit (in the order of their letters), number of its closings.  A closing HVRKM.CoreKill.CoreP<unit>V<n> stands in the table of its unit.
End: 0 all written, 1 a name is not known."""
import gzip, hashlib, os, re, sys
sys.path[:0] = [os.path.dirname(os.path.abspath(__file__))]
import table
DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data'); A, B = 'M1LACore.', 'HVRKM.CoreKill.CoreP'
def index(): return [l.rstrip('\n').split('\t') for l in open(DATA + '/index.tsv') if l[0] != '#']
def read(kind, k): return bytes.fromhex(gzip.open('%s/%s/%s.tab.gz' % (DATA, kind, k), 'rt').read())
def pairs(kind, k): c = read('covers', k); return table.texts(c) if kind == 'covers' else table.closings(c, read('closings', k))
def write(out, m, s):
    p = '%s/%s.lean' % (out, m.replace('.', '/')); os.makedirs(os.path.dirname(p), exist_ok=True); q = '%s.part%d' % (p, os.getpid())
    with open(q, 'w', encoding='utf-8', newline='\n') as f: f.write(s)
    os.replace(q, p)
def main(out, names):
    left = {n for n in names if not n.startswith('all:')}; beg = tuple(n[4:] for n in names if n.startswith('all:')); used = set(); R = index()
    for kind, w in (('covers', A), ('closings', B)):
        one = {n: n[len(w):] if kind == 'covers' else n[len(w):].rsplit('V', 1)[0] for n in left if n.startswith(w)}; many = [b[len(w):] if b.startswith(w) else '' for b in beg if b.startswith(w) or w.startswith(b)]
        for k, n, a, z, c in R:
            want = {m for m, u in one.items() if a <= u <= z}; cut = [b.rsplit('V', 1)[0] if kind == 'closings' and re.search(r'V\d*$', b) else b for b in many]
            if not want and not any(a[:len(b)] <= b <= z[:len(b)] for b in cut): continue
            here = {m[len(A):] for m in table.names(read('covers', k))}; want = {m for m in want if one[m] in here}
            if not want and not any(u.startswith(b) for b in cut for u in here): continue
            for m, s in pairs(kind, k):
                if m in want or beg and m.startswith(beg): write(out, m, s); want.discard(m); left.discard(m); used |= {b for b in beg if m.startswith(b)}
                if not want and not many: break
    for n in sorted(left | {'all:' + b for b in beg if b not in used}): print('not a module of this folder: ' + n, file=sys.stderr)
    return int(bool(left) or len(used) < len(set(beg)))


if __name__ == '__main__':
    a = sys.argv[1:]
    if a == ['--list']:
        for r in index():
            for kind in ('covers', 'closings'):
                for m in table.names(read('covers', r[0])) if kind == 'covers' else (m for m, s in pairs(kind, r[0])): print(m)
    elif a[:1] == ['--sums']:
        for k in a[2:]:
            for m, s in pairs(a[1], k): print(m + '\t' + hashlib.sha256(s.encode()).hexdigest())
    elif len(a) >= 2: sys.exit(main(a[0], a[1:]))
    else: raise SystemExit(__doc__)
