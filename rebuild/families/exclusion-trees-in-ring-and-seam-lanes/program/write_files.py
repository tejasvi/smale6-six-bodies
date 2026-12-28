"""write_files.py MODULE OUT [PROCESSES]: writes the Lean text of MODULE to OUT/MODULE.lean. MODULE = a part (W0AL_a_p_z_s22): all its files; @FILE: the modules and parts named in FILE, one a line; all: every file of this folder; sums: no
texts, only OUT/sums.tsv (module TAB SHA-256). Every text is compared with its sum in data/sums.tsv.xz before it is written; the end code is 3 when one differs.
data/parts.tsv.xz: lane; part; the name of its form in lanes.json; its box; the limit and the dear region tests where they are not those of the lane (else -); place and bytes in trees.xz, discs.xz and sums.tsv.xz; number of certificates; number of files. The last line, with - for
the lane, stands for the files that no rule writes: they are in data/texts.tar.xz.
data/trees.xz: one xz stream a part, its tree in the letters that lanes.py describes. data/discs.xz: one stream a part, one line for each box with one more cut: its discs, x y radius, separated by ;
data/lanes.json: for each lane the numbers of the rule and the fixed lines of its files. Marks in them: @ the lane; signs with the numbers 1 number of the certificate (or box), 2 box, 3 tree, 4 mask, 5 what is left over, 6 number of the file (or
disc), 7 and 8 first and last certificate, 11 how many, 12 the part, 14 the chain of the parts of a proof, 15 the discs (or their number), 16 17 18 centre and radius of a disc."""
import hashlib, io, json, lzma, os, subprocess, sys, tarfile
from concurrent.futures import ThreadPoolExecutor
H = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, H + '/program'); import lanes as L
T = [l.split('\t') for l in lzma.open(H + '/data/parts.tsv.xz', 'rt').read().split('\n') if l and l[0] != '#']; FORMS = json.load(open(H + '/data/lanes.json', encoding='utf-8')); TEXTS = next(r for r in T if r[0] == '-'); T.remove(TEXTS)


def piece(name, at, size):
    with open(H + '/data/' + name, 'rb') as f: f.seek(int(at)); return lzma.decompress(f.read(int(size))).decode()


def sums(row): return dict([l.split('\t') for l in piece('sums.tsv.xz', row[9], row[10]).split('\n') if l])


def by_rule(row, only):
    """the files of a part (or some of them): (module, text)"""
    form = dict(FORMS[row[2]]); name = '%s_s%s_' % (row[0], row[1])
    if row[4] != '-': form['limit'], form['dear'], form['warm'] = json.loads(row[4])
    discs = [[tuple(map(int, d.split(' '))) for d in l.split(';')] for l in piece('discs.xz', row[7], row[8]).split('\n')[:-1]] if row[8] != '0' else []
    p = L.Part(row[0], row[1], form, piece('trees.xz', row[5], row[6]), tuple(map(int, row[3].split(' '))), discs); there = p.files()
    for f in there if only is None else only: yield name + f, p.text(f).encode()


def as_texts(only):
    with tarfile.open(fileobj=io.BytesIO(lzma.open(H + '/data/texts.tar.xz').read())) as t:
        for m in only: yield m, t.extractfile(m + '.lean').read()


def put(out, row, only, texts):
    want = sums(row); bad = 0; name = '' if row is TEXTS else '%s_s%s_' % (row[0], row[1])
    if only is not None:
        for f in only:
            if name + f not in want: sys.exit('no module of this folder: ' + name + f)
    elif row is not TEXTS: only = [m[len(name):] for m in want]
    for m, b in (as_texts(want if only is None else only) if row is TEXTS else by_rule(row, only)):
        h = hashlib.sha256(b).hexdigest()
        if h != want[m]: bad += 1; print(m + ': this text differs from the published one', file=sys.stderr); continue
        if texts: q = '%s/%s.lean' % (out, m); r = '%s.part%d' % (q, os.getpid()); open(r, 'wb').write(b); os.replace(r, q)
        else: print(m + '\t' + h)
    return bad


def ask(names):
    """names of modules and of parts -> {number of the row: None (all its files) or its files}; row -1: the texts"""
    rows = {'%s_s%s' % (r[0], r[1]): i for i, r in enumerate(T)}; plain = None; want = {}
    for m in names:
        if m in rows: want[rows[m]] = None; continue
        p, _, f = m.rpartition('_')
        if p in rows and want.get(rows[p], ()) is not None:
            if plain is None: plain = sums(TEXTS)
            if m not in plain: want.setdefault(rows[p], []).append(f); continue
        if plain is None: plain = sums(TEXTS)
        if m not in plain: sys.exit('no module of this folder: ' + m)
        want.setdefault(-1, []).append(m)
    return want


def main(module, out, processes='1', first=None):
    if module in ('all', 'sums'): want = {i: None for i in range(-1, len(T))}
    else: want = ask([l.strip() for l in open(module[1:]) if l.strip()] if module[0] == '@' else [module])
    texts = module != 'sums'; R = sorted(want, key=lambda i: -int((T[i] if i >= 0 else TEXTS)[11])); n = min(int(processes), len(R))
    if first is not None or n < 2:
        if not texts and first is None: sys.stdout = open(out + '/sums.tsv', 'w')
        sys.exit(3 if sum([put(out, T[i] if i >= 0 else TEXTS, want[i], texts) for i in (R if first is None else R[int(first)::n])]) else 0)
    P = [subprocess.Popen([sys.executable, '-I', '-B', os.path.abspath(__file__), module, out, processes, str(k)], stdout=subprocess.PIPE) for k in range(n)]
    with ThreadPoolExecutor(n) as e: S = list(e.map(lambda p: p.communicate()[0].decode(), P))
    if not texts: open(out + '/sums.tsv', 'w').write(''.join(sorted([l for s in S for l in s.splitlines(True)])))
    c = [p.returncode for p in P]; sys.exit('a process ended with a fault' if any([x not in (0, 3) for x in c]) else 3 if any(c) else 0)


main(*sys.argv[1:])
