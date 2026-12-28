"""regions.py: the Lean texts of the family WT1L.FQ.RG (roots over the parts of the regions, and the modules into which large ones are cut), written from tables.

A line of data/regions_NN.zst is one root with all its modules, JSON:   [name, [[end of the module name, text], ..], {certificate file: rows}]
In a text every list of certificate numbers is cut out ('Ps : List Nat := [@]').  A certificate belongs to one leaf of the search tree that stands in the same root (t, cf);
the box of the leaf follows from the tree and the box of the region (data/cells.tsv), and the program facecert computes the numbers from that box.
A row says how, one entry a leaf, ';' between them:
    .            the zero follows from the leaf before, no correction
    s b m m ..   a start of its own: twelve whole numbers m (six complex ones), each times 2^-b
    i=v          correction v, in units of the last place, of number i (0 to 11 centre, 12 to 23 radii)
    i/v          the same for slope i (0 to 35);  from 36 on: v is the packed value of entry i - 36 of the inverse (entries that are zero but for roundings)
    x 0x..       the finished number as it stands in the text (the arithmetic of facecert does not give it);  alone, or behind the entry that leads on to the next leaf
The first word of a row is the rule by which the radii were grown.
use:  python3 regions.py MODULE OUT
      python3 regions.py --all OUT LANES         every text at its place below OUT
      python3 regions.py --sums OUT LANES        writes no text, only OUT/sums.tsv: module TAB SHA-256 of its text
FACECERT = the compiled program (see make.sh)."""
import glob
import hashlib
import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import boxes  # noqa: E402

DATA = os.path.join(HERE, '..', 'data')
CUT = 'noncomputable def Ps : List Nat := [@]'
LEAF = re.compile(r'\((\S+)\.Ws\.getD (\d+) 0\)')
CHART = re.compile(r'\S+\.Ch\.(\S+?)\.F\b')


def cells():
    r = {}
    for l in open(os.path.join(DATA, 'cells.tsv')):
        n, a, b = l.rstrip('\n').split('\t')
        r[n] = tuple(int(x) for x in a.split(',')), tuple(int(x) for x in b.split(','))
    return r


def tree(s):
    st = []
    for x in reversed(re.findall(r'\.node|\.cert|\.drop|-?\d+', s)):
        if x == '.node':
            st.append(('node', st.pop(), st.pop(), st.pop(), st.pop()))
        elif x in ('.cert', '.drop'):
            st.append((x[1:], st.pop()))
        else:
            st.append(int(x))
    return st[0]


def scan(text, blocks, trees):
    """what the certificates need: blocks {certificate file: [chart, widths, mantissas]}, trees [(tree, leaves, box of the region)]"""
    ns = cb = ''
    cur = sec = None
    for l in text.split('\n'):
        if l.startswith('import ') and '.F.CB.c' in l:
            cb = l[7:].strip()
        elif l.startswith('namespace '):
            ns = l[10:].strip()
            k = ns.split('.')[2] if ns.count('.') >= 3 else ''
            cur, sec = None, None
            if k == 'LK':
                cur = blocks[ns] = ['', None, None]
            elif k == 'Rt':
                cur = dict(t='', cf={}, cb=cb)
                trees.append(cur)
        elif type(cur) is list:
            if l.startswith('noncomputable def Ws : List Nat := ['):
                cur[1] = [int(x) for x in l[l.index('[') + 1:-1].split(',')]
            elif l.startswith('noncomputable def Ms : List Nat := ['):
                cur[2] = [int(x) for x in l[l.index('[') + 1:-1].split(',')]
            elif not cur[0] and '.Ch.' in l:
                m = CHART.search(l)
                if m:
                    cur[0] = m.group(1)
        elif cur is not None:
            if l.startswith('noncomputable def '):
                sec = l.split()[2]
                if sec == 't':
                    cur['t'] = l.split(':= ', 1)[1]
            elif sec == 'cf' and l.startswith('  | ') and not l.startswith('  | _'):
                m = LEAF.search(l)
                cur['cf'][int(l[4:].split(' => ', 1)[0])] = m.group(1), int(m.group(2))


def leaf_boxes(trees, cell):
    """{(certificate file, place): (lo, hi)}"""
    r = {}
    for x in trees:
        if x['t'] and x['cf']:
            sp = boxes.spans(tree(x['t']), *cell[x['cb']])
            for i, k in x['cf'].items():
                r.setdefault(k, sp.get(i))
    return r


def job(name, chart, M, row, box):
    """(input of facecert, finished numbers {place: text}, places that facecert computes)"""
    w = row.split(' ', 1)
    out, done, places = [], {}, []
    for j, e in enumerate(w[1].split(';')):
        f = e.split(' ')
        if 'x' in f:
            i = f.index('x')
            done[j] = f[i + 1]
            f = f[:i]
            if not f:
                continue
        c, k, start = [0] * 24, [], []
        for q in f[1:]:
            if '=' in q:
                a, b = q.split('=')
                c[int(a)] = int(b)
            elif '/' in q:
                k += q.split('/')
            else:
                start.append(int(q))
        lo, hi = box[name, j]
        start = [str(v << (80 - start[0])) for v in start[1:]]
        out.append(' '.join([str(M[j] if M else 0), *map(str, lo + hi), f[0], *start, *map(str, c), str(len(k) // 2), *k]))
        places.append(j)
    return 'F %s %s %s %d\n%s\n' % (name, chart.split('_S')[0], w[0], len(out), '\n'.join(out)) if out else '', done, places


def root_texts(line, cell, want=None):
    """[(module, text)] of one root"""
    base, texts, rows = json.loads(line)
    B, T = {}, []
    for _, t in texts:
        scan(t, B, T)
    use = [(e, t) for e, t in texts if want is None or base + e in want]
    need = [n for n in rows if want is None or any('namespace ' + n + '\n' in t for _, t in use)]
    P = {}
    if need:
        box = leaf_boxes(T, cell)
        jobs = {n: job(n, B[n][0], B[n][2], rows[n], box) for n in need}
        r = subprocess.run([os.environ['FACECERT'], os.path.join(DATA, 'dag')], input=''.join(jobs[n][0] for n in need), stdout=subprocess.PIPE, text=True, check=True)
        got, cur = {}, None
        for l in r.stdout.split('\n'):
            if l.startswith('F '):
                cur = got[l.split()[1]] = []
            elif l:
                cur.append(l.split(' ')[1] if ' ' in l else '')
        for n in need:
            p = dict(jobs[n][1])
            for j, x in zip(jobs[n][2], got.get(n, [])):
                p.setdefault(j, '0x' + x)
            P[n] = '[' + ', '.join(p[j] for j in range(len(B[n][1]))) + ']'
    out = []
    for e, t in use:
        o, ns = [], ''
        for l in t.split('\n'):
            if l.startswith('namespace '):
                ns = l[10:].strip()
            elif l == CUT:
                l = CUT[:-3] + P[ns]
            o.append(l)
        out.append((base + e, '\n'.join(o)))
    return out


def files():
    return sorted(glob.glob(os.path.join(DATA, 'regions_*.zst')))


def lines(f):
    p = subprocess.Popen(['zstd', '-dcq', '--long=27', f], stdout=subprocess.PIPE, bufsize=1 << 22)
    for l in p.stdout:
        yield l.decode()
    p.stdout.close()
    p.wait()


def put(out, mod, text):
    f = os.path.join(out, mod.replace('.', '/') + '.lean')
    os.makedirs(os.path.dirname(f), exist_ok=True)
    with open(f, 'w', encoding='utf-8', newline='') as g:
        g.write(text)


def one(mod, out):
    base = '.'.join(mod.split('.')[:4])
    first = dict(l.rstrip('\n').split('\t')[::-1] for l in open(os.path.join(DATA, 'first.tsv')))
    k = max((n for n in first if n <= base), default=None)
    if k is not None:
        for l in lines(os.path.join(DATA, first[k])):
            if l.startswith('["' + base + '"'):
                for m, t in root_texts(l, cells(), {mod}):
                    put(out, m, t)
                    return 0
    print('no such module: ' + mod, file=sys.stderr)
    return 1


def part(a):
    f, out, k, n = a
    cell, c = cells(), []
    for i, l in enumerate(lines(f)):
        if i % n == k:
            for m, t in root_texts(l, cell):
                if out:
                    put(out, m, t)
                c.append('%s\t%s\n' % (m, hashlib.sha256(t.encode()).hexdigest()))
    return c


if __name__ == '__main__':
    if sys.argv[1] in ('--all', '--sums'):
        import multiprocessing as mp
        N = int(sys.argv[3])
        k = max(1, -(-N // max(1, len(files()))) * 2)
        with mp.get_context('fork').Pool(N) as p:
            s = sorted(x for c in p.imap_unordered(part, [(f, sys.argv[2] if sys.argv[1] == '--all' else None, i, k) for f in files() for i in range(k)]) for x in c)
        if sys.argv[1] == '--sums':
            open(os.path.join(sys.argv[2], 'sums.tsv'), 'w').write(''.join(s))
        print(len(s), 'texts')
    else:
        sys.exit(one(sys.argv[1], sys.argv[2]))
