"""write_files.py MODULE OUT [LANES]: writes the Lean text of MODULE to OUT/MODULE.lean. MODULE = the name of a tree (without _number): all its files; all: every file of this folder; sums: no texts, only OUT/sums.tsv
(module TAB SHA-256). Every text is compared with its published sum in data/sums.tsv.xz; the end code is 3 when one differs.
data/trees.tsv: tree, place and bytes in codes.xz, place and bytes in sums.tsv.xz, files, pieces, pieces a file, number of the fixed lines in forms.json, the three whole numbers of the test, the root box.
data/codes.xz: one xz stream a tree: the digits of all pieces one after the other, every byte 128 + digit."""
import hashlib, json, lzma, os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
H = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, H + '/program'); import certificates as C
T = [l.rstrip('\n').split('\t') for l in open(H + '/data/trees.tsv') if l[0] != '#']; FORMS = json.load(open(H + '/data/forms.json')); DIGIT = bytes.maketrans(bytes(range(128, 144)), b'0123456789abcdef')


def part(name, at, size):
    with open(H + '/data/' + name, 'rb') as f: f.seek(int(at)); return lzma.decompress(f.read(int(size)))


def cut(digits):
    """the digits of all pieces -> one code for each piece, without the zeros at its end (a number does not keep them)"""
    out, at, n = [], 0, len(digits)
    while at < n:
        a, need = at, 1
        while need:
            d = digits[at]; at += 1
            if d < '5': need += 1
            elif d == '5': at += 1 + int(digits[at], 16)
            elif d == '7': at += 1 + int(digits[at], 16); need -= 1
            else: need -= 1
        out.append(digits[a:at].rstrip('0'))
    return out


def files(row, only=None):
    """the files of a tree, all or one: (module, text)"""
    name = row[0]; n, size, form = int(row[5]), int(row[7]), FORMS[int(row[8])]; test = 'treeCheck 0 %s' % ' '.join([C.lit(int(x)) for x in row[9].split()]); P = []
    for p in C.pieces([int(x) for x in row[10].split()], cut(part('codes.xz', row[1], row[2]).translate(DIGIT).decode())):
        P.append(p)
        if only is not None and len(P) == (only + 1) * size: break
    for i in range(n):
        if only in (None, i): yield '%s_%d' % (name, i), C.file_text(name, i, i * size, P[i * size:(i + 1) * size], test, form, C.head)


def put(out, row, only, texts):
    want = dict([l.split('\t') for l in part('sums.tsv.xz', row[3], row[4]).decode().split('\n') if l]); bad = n = 0
    for m, t in files(row, only):
        b = t.encode(); h = hashlib.sha256(b).hexdigest(); n += 1
        if h != want.get(m): bad += 1; print(m + ': this text differs from the published one', file=sys.stderr)
        if texts: q = '%s/%s.lean' % (out, m); r = '%s.part%d' % (q, os.getpid()); open(r, 'wb').write(b); os.replace(r, q)
        else: print(m + '\t' + h)
    if n == 0: sys.exit('no such file in the tree ' + row[0])
    return bad


def main(module, out, lanes='1', first=None):
    if module in ('all', 'sums'):
        if first is not None: sys.exit(3 if sum([put(out, r, None, module == 'all') for r in T[int(first)::int(lanes)]]) else 0)
        P = [subprocess.Popen([sys.executable, '-I', '-B', os.path.abspath(__file__), module, out, lanes, str(k)], stdout=subprocess.PIPE) for k in range(int(lanes))]
        with ThreadPoolExecutor(len(P)) as e: S = list(e.map(lambda p: p.communicate()[0].decode(), P))
        if module == 'sums': open(out + '/sums.tsv', 'w').write(''.join(sorted([l for s in S for l in s.splitlines(True)])))
        c = [p.returncode for p in P]; sys.exit('a process ended with a fault' if any([x not in (0, 3) for x in c]) else 3 if any(c) else 0)
    tree, _, i = module.partition('_'); row = [r for r in T if r[0] == tree]
    if not row or not (i == '' or i.isdigit()): sys.exit('no module of this folder: ' + module)
    sys.exit(3 if put(out, row[0], int(i) if i else None, True) else 0)


main(*sys.argv[1:])
