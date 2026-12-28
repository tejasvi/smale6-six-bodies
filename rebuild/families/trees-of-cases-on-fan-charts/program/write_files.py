"""write_files.py MODULE OUT [LANES]: writes the Lean text of MODULE to OUT/MODULE.lean. MODULE = the name of a chart (R34EQhR1M1_c8): all its files; all: every file of this folder; sums: no texts, only OUT/sums.tsv
(module TAB SHA-256). Every text is compared with its published sum in data/sums.tsv.xz; the end code is 3 when one differs.
data/charts.tsv: chart; place and bytes in codes.xz; place and bytes in plans.xz; place and bytes in sums.tsv.xz; number of list files, of kill lists, of pieces; open labels of the first box; its ten ends; place and bytes in joins.xz;
number of joining files.
data/codes.xz: one xz stream a chart: the upper tree, then the pieces one after the other, each code ended by byte 147; byte 128 + digit, 144 = x.
data/plans.xz: one xz stream a chart, one line for each list file and then for each kill list: number of its form in forms.json; for a list file the numbers of pieces of its ranges, for a kill list its number of nodes (3*8 = eight times 3).
data/joins.xz: one xz stream a chart: first line: the places of the theorems in the upper tree (fans.py, marks); second line: the first number of each level; then one line for each joining file (fans.py, join_file).
Chart Q_c8 has the modules NSFanK8Q_c8_<number> (list files), NSFanKM8Q_c8_<number> (kill lists), NSFanG8Q_c8 and, in larger charts, NSFanG8Q_c8_P<number> (joining files)."""
import hashlib, json, lzma, os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
H = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, H + '/program'); import fans as F
T = [l.rstrip('\n').split('\t') for l in open(H + '/data/charts.tsv') if l[0] != '#']; FORMS = json.load(open(H + '/data/forms.json')); LETTER = bytes.maketrans(bytes(range(128, 148)), b'0123456789abcdefx  \n')


def part(name, at, size):
    with open(H + '/data/' + name, 'rb') as f: f.seek(int(at)); return lzma.decompress(f.read(int(size)))


def chart(row):
    """first box, its open labels, upper tree, codes of the pieces, list files and kill lists, each as (form, sizes)"""
    tree, *codes = part('codes.xz', row[1], row[2]).translate(LETTER).decode().split('\n')[:-1]; plan = []
    for l in part('plans.xz', row[3], row[4]).decode().splitlines():
        f, _, s = l.partition(' '); sizes = []
        for x in s.split(','): a, _, b = x.partition('*'); sizes += [int(a)] * int(b or 1)
        plan.append((FORMS[int(f)], sizes))
    n = int(row[7]); return tuple([int(x) for x in row[11].split()]), int(row[10]), tree, codes, plan[:n], plan[n:]


def files(row, want=None):
    """the list files and kill lists of a chart, or only the one with this name: (module, text)"""
    q = row[0]; name = q.rpartition('_c')[0]; box, mask, tree, codes, L, K = chart(row); P, V = [], []; i = j = a = c = 0               # P, V: pieces and nodes that wait for their file
    for kind, b, m in F.upper(tree, box, mask):
        if kind == 'x':
            P.append((b, m))
            if len(P) == sum(L[i][1]):
                m = 'K8%s_%d' % (q, i)
                if want in (None, 'NSFan' + m): yield 'NSFan' + m, F.list_file(m, name, L[i][0], [(*p, codes[a + k]) for k, p in enumerate(P)], L[i][1], a)
                a += len(P); P = []; i += 1
        else:
            V.append((b, m))
            if len(V) == K[j][1][0]:
                m = 'KM8%s_%d' % (q, j)
                if want in (None, 'NSFan' + m): yield 'NSFan' + m, F.kill_file(m, name, K[j][0], V, c)
                c += len(V); V = []; j += 1
    if P or V or i != len(L) or j != len(K): raise ValueError('pieces are left')


def joins(row, want=None):
    """the joining files of a chart, or only the one with this name: (module, text)"""
    q = row[0]; box, mask, tree, _, L, K = chart(row); at, starts, *J = part('joins.xz', row[12], row[13]).decode().splitlines()
    X = F.theorems(q, tree, box, mask, [(s, f['merged']) for f, s in L], [(s[0], f['merged']) for f, s in K], F.marks(at, json.loads(starts)))
    for l in J:
        f = json.loads(l); m = 'NSFanG8%s' % q + ('_P%d' % f[0] if f[0] >= 0 else '')
        if want in (None, m): yield m, F.join_file(q, f, X)


def put(out, row, want, texts):
    sums = dict([l.split('\t') for l in part('sums.tsv.xz', row[5], row[6]).decode().split('\n') if l]); bad = 0
    if want and want not in sums: sys.exit('no module of this folder: ' + want)
    for write in (files, joins) if not want else (joins,) if want.startswith('NSFanG8') else (files,):
        for m, t in write(row, want):
            b = t.encode(); h = hashlib.sha256(b).hexdigest()
            if h != sums.get(m): bad += 1; print(m + ': this text differs from the published one', file=sys.stderr)
            if texts: p = '%s/%s.lean' % (out, m); r = '%s.part%d' % (p, os.getpid()); open(r, 'wb').write(b); os.replace(r, p)
            else: print(m + '\t' + h)
            if want: break
    return bad


def main(module, out, lanes='1', first=None):
    if module in ('all', 'sums'):
        if first is not None: sys.exit(3 if sum([put(out, r, None, module == 'all') for r in sorted(T, key=lambda r: -int(r[2]))[int(first)::int(lanes)]]) else 0)
        P = [subprocess.Popen([sys.executable, '-I', '-B', os.path.abspath(__file__), module, out, lanes, str(k)], stdout=subprocess.PIPE) for k in range(int(lanes))]
        with ThreadPoolExecutor(len(P)) as e: S = list(e.map(lambda p: p.communicate()[0].decode(), P))
        if module == 'sums': open(out + '/sums.tsv', 'w').write(''.join(sorted([l for s in S for l in s.splitlines(True)])))
        c = [p.returncode for p in P]; sys.exit('a process ended with a fault' if any([x not in (0, 3) for x in c]) else 3 if any(c) else 0)
    rows = {r[0]: r for r in T}; m = re.fullmatch(r'NSFan(?:KM?8(\w+_c\d+)_\d+|G8(\w+_c\d+?)(?:_P\d+)?)', module); q = module if module in rows else (m.group(1) or m.group(2)) if m else ''
    if q not in rows: sys.exit('no module of this folder: ' + module)
    sys.exit(3 if put(out, rows[q], None if module in rows else module, True) else 0)


main(*sys.argv[1:])
