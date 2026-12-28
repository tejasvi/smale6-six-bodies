"""write_files.py MODULE OUT [PROCESSES]: writes the Lean text of MODULE to OUT/MODULE.lean. MODULE = X29R<r>N<n>_m<k>, or X29R<r>N<n>: all files of this group; @FILE: the modules and groups named in FILE, one a line; all: every file of this
folder; sums: no texts, only OUT/sums.tsv (module TAB SHA-256). Every text is compared with its sum in data/sums.tsv.xz before it is written; the end code is 3 when one differs.
data/groups.tsv.xz: group X29R<r>N<n>; the box U (ten numbers) and its tree T, one digit a node, or - and - where every file has its own box; place and bytes in trees.xz; place and bytes in sums.tsv.xz; files.
data/trees.xz: one xz stream a group: first one line a file: number k, a number for the comment, the tree T0, and the box R where the group has none; then an empty line; then one line a file: the numbers TR in base 16.
data/sums.tsv.xz: one xz stream a group: module and SHA-256."""
import hashlib, lzma, os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
H = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, H + '/program'); import certificates as C
ROW = {l.split('\t')[0]: l.split('\t') for l in lzma.open(H + '/data/groups.tsv.xz', 'rt').read().split('\n') if l and l[0] != '#'}


def part(name, at, size):
    with open(H + '/data/' + name, 'rb') as f: f.seek(int(at)); return lzma.decompress(f.read(int(size))).decode()


def put(out, group, only, write):
    r = ROW[group]; want = dict([l.split('\t') for l in part('sums.tsv.xz', r[5], r[6]).split('\n') if l]); bad = 0; R = C.boxes(tuple(map(int, r[1].split())), r[2]) if r[1] != '-' else None; a, b = part('trees.xz', r[3], r[4]).split('\n\n')
    for m in only or ():
        if m not in want: sys.exit('no module of this folder: ' + m)
    for l, TR in zip(a.split('\n'), b.split('\n')):
        x = l.split('\t'); m = '%s_m%03d' % (group, int(x[0]))
        if only is not None and m not in only: continue
        t = C.text(m, R[int(x[0])] if R else tuple(map(int, x[3].split())), x[2], TR.split(' '), int(x[1])).encode(); h = hashlib.sha256(t).hexdigest()
        if h != want[m]: bad += 1; print(m + ': this text differs from the published one', file=sys.stderr); continue
        if write: q = '%s/%s.lean' % (out, m); p = '%s.part%d' % (q, os.getpid()); open(p, 'wb').write(t); os.replace(p, q)
        else: print(m + '\t' + h)
    return bad


def ask(names):
    want = {}
    for m in names:
        g = m.partition('_')[0]
        if g not in ROW: sys.exit('no module of this folder: ' + m)
        if m == g: want[g] = None
        elif want.get(g, ()) is not None: want.setdefault(g, set()).add(m)
    return want


def main(module, out, processes='1', first=None):
    want = {g: None for g in ROW} if module in ('all', 'sums') else ask([l.strip() for l in open(module[1:]) if l.strip()] if module[0] == '@' else [module]); write = module != 'sums'
    J = sorted(want, key=lambda g: (-int(ROW[g][4]), g)); n = min(int(processes), len(J))
    if first is not None or n < 2:
        if not write and first is None: sys.stdout = open(out + '/sums.tsv', 'w')
        sys.exit(3 if sum([put(out, g, want[g], write) for g in (J if first is None else J[int(first)::n])]) else 0)
    P = [subprocess.Popen([sys.executable, '-I', '-B', os.path.abspath(__file__), module, out, processes, str(k)], stdout=subprocess.PIPE) for k in range(n)]
    with ThreadPoolExecutor(n) as e: S = list(e.map(lambda p: p.communicate()[0].decode(), P))
    if not write: open(out + '/sums.tsv', 'w').write(''.join(sorted([l for s in S for l in s.splitlines(True)])))
    c = [p.returncode for p in P]; sys.exit('a process ended with a fault' if any([x not in (0, 3) for x in c]) else 3 if any(c) else 0)


main(*sys.argv[1:])
