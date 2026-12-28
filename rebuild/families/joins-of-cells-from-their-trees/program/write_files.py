"""write_files.py MODULE OUT [PROCESSES]: writes the Lean text of MODULE to OUT/MODULE.lean. MODULE = a series (UYZp48GlueS, W0FYC0B1AGlueU, X29R, SQ3H): all its files; @FILE: the modules and series named in FILE, one a line; all: every file
of this folder; sums: no texts, only OUT/sums.tsv (module TAB SHA-256). Every text is compared with its sum in data/sums.tsv.xz before it is written; the end code is 3 when one differs.
A series are the joining files of one tree: <series>_<n>, <series><n> for GlueS, or <series> alone.
data/series.tsv.xz: series; tree; what stands before the number of a file (- = there is no number, one file); number of its frame in forms.json; order (d, p), see numbered.py; certificates in a file; cells; files; place and bytes in counts.xz;
place and bytes in roots.xz (- for one file); cells with more than 60 children (cell:children, or -). Cells at the top of a tree that stand in no file of the series have counts that only keep the numbering right.
data/counts.xz: one xz stream a tree: for every cell one byte, 48 + the number of its children. data/roots.xz: one stream a tree, one line a file: its first cells.
data/forms.json: the parts of a file that are the same for all trees of a kind (numbered.py). data/packed.tsv.xz: for the files X29R.. and SQ3H.. the numbers that packed.py takes.
data/sums.tsv.xz, data/sums_places.tsv.xz: one xz stream a series with module and SHA-256; series, place, bytes, files."""
import hashlib, json, lzma, os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
H = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, H + '/program'); import numbered as N, packed as Q
table = lambda n: [l.split('\t') for l in lzma.open(H + '/data/' + n, 'rt').read().split('\n') if l and l[0] != '#']
ROW = {r[0]: r for r in table('series.tsv.xz')}; PLACE = {r[0]: r for r in table('sums_places.tsv.xz')}; FORMS = json.load(open(H + '/data/forms.json', encoding='utf-8')); LISTS = {'X29R': Q.x29, 'SQ3H': Q.sq3}


def part(name, at, size):
    with open(H + '/data/' + name, 'rb') as f: f.seek(int(at)); return lzma.decompress(f.read(int(size)))


def split(m):
    """a module -> its series, the number of the file"""
    if m[:4] in LISTS: return m[:4], m
    a = re.fullmatch(r'(.*?(?:GlueU|GlueS|Glue))_?(\d*)', m); return (a.group(1), int(a.group(2) or 0)) if a else (m, 0)


def texts(name, modules):
    if name in LISTS:
        D = {r[0]: json.loads(r[1]) for r in table('packed.tsv.xz') if r[0].startswith(name)}
        for m in modules: yield m, LISTS[name](m, *D[m])
        return
    r = ROW[name]; counts = [x - 48 for x in part('counts.xz', r[8], r[9])]
    for x in r[12].split(',') if r[12] != '-' else (): c, k = x.split(':'); counts[int(c)] = int(k)
    t = N.Tree(counts, int(r[5])); roots = None if r[2] == '-' else [[int(x) for x in l.split(',')] for l in part('roots.xz', r[10], r[11]).decode().split('\n')]
    for m in modules: yield m, N.text(FORMS[int(r[3])], r[1], t, roots and roots[split(m)[1]], r[4])


def put(out, name, only, write):
    want = dict([l.split('\t') for l in part('sums.tsv.xz', *PLACE[name][1:3]).decode().split('\n') if l]); bad = 0
    for m in only or ():
        if m not in want: sys.exit('no module of this folder: ' + m)
    for m, t in texts(name, list(want) if only is None else only):
        b = t.encode(); h = hashlib.sha256(b).hexdigest()
        if h != want[m]: bad += 1; print(m + ': this text differs from the published one', file=sys.stderr); continue
        if write: q = '%s/%s.lean' % (out, m); r = '%s.part%d' % (q, os.getpid()); open(r, 'wb').write(b); os.replace(r, q)
        else: print(m + '\t' + h)
    return bad


def ask(names):
    want = {}
    for m in names:
        s = split(m)[0]
        if s not in PLACE: sys.exit('no module of this folder: ' + m)
        if m == s: want[s] = None
        elif want.get(s, ()) is not None: want.setdefault(s, []).append(m)
    return want


def main(module, out, processes='1', first=None):
    J = [(s, None) for s in PLACE if s not in LISTS] if module in ('all', 'sums') else list(ask([l.strip() for l in open(module[1:]) if l.strip()] if module[0] == '@' else [module]).items()); write = module != 'sums'; n = int(processes)
    for s in LISTS:          # the two long series are divided among the processes
        whole = module in ('all', 'sums') or (s, None) in J
        if whole and n > 1: names = [r[0] for r in table('packed.tsv.xz') if r[0].startswith(s)]; J = [j for j in J if j[0] != s] + [(s, names[k::4 * n]) for k in range(4 * n) if names[k::4 * n]]
        elif whole and (s, None) not in J: J.append((s, None))
    J.sort(key=lambda j: (-int(ROW[j[0]][6]) if j[0] in ROW else -1, j[0])); n = min(n, len(J))
    if first is not None or n < 2:
        if not write and first is None: sys.stdout = open(out + '/sums.tsv', 'w')
        sys.exit(3 if sum([put(out, s, only, write) for s, only in (J if first is None else J[int(first)::n])]) else 0)
    P = [subprocess.Popen([sys.executable, '-I', '-B', os.path.abspath(__file__), module, out, str(n), str(k)], stdout=subprocess.PIPE) for k in range(n)]
    with ThreadPoolExecutor(n) as e: S = list(e.map(lambda p: p.communicate()[0].decode(), P))
    if not write: open(out + '/sums.tsv', 'w').write(''.join(sorted([l for s in S for l in s.splitlines(True)])))
    c = [p.returncode for p in P]; sys.exit('a process ended with a fault' if any([x not in (0, 3) for x in c]) else 3 if any(c) else 0)


main(*sys.argv[1:])
