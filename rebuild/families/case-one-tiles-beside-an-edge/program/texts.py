"""texts.py MODULE OUT [PROCESSES]        the Lean text of one module, below the folder OUT
texts.py --all OUT [PROCESSES]           all of them
texts.py --sums [PROCESSES] [TABLE ..]   writes nothing, prints module and SHA-256 of every text (of these tables)

data/<table>.xz: the texts of one tile, one behind the other, each after a line %%% and its name, with the sign @ in the place of every leaf.
A theorem of a text ends with a tree and the box on which the tree stands. In a tree  .s0 .s1 .sk .s2  cut the box in halves (.sk and .s2: a
complex coordinate, into four parts),  .out  leaves a box out,  @  is a leaf: leaves.py computes its text from the chart, the sign and the box.
data/leaves_as_they_are.tsv: module, number of a leaf, its text, for the leaves that come out otherwise."""
import hashlib
import importlib.util
import lzma
import multiprocessing
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), 'data')
sys.setrecursionlimit(100000)
THEOREM = re.compile(r'theorem \S+ : \S+ \(((?:W41E\.)?lq[A-Z]\d?|lfMS) (LY|W41E\.LY192) SQ3(?: (true|false))?\) (?:outF|\((?:[^()]|\([^()]*\))*\)) (?:\[[^\]]*\]|[\w.]+) (?=[(@])')
NUMBER = re.compile(r'\(\.ofNat \(nat_lit (\d+)\)\)|\(\.negSucc \(nat_lit (\d+)\)\)|\(nat_lit (\d+)\)')
NODE = re.compile(r'\(\.(s0|s1|s2|sk|out|ref) ')
BRACKET = re.compile(r'[()]')
END = ' = true := by decide +kernel'
ENGINES = {}


def engine(slot):
    if slot not in ENGINES:
        s = importlib.util.spec_from_file_location('leaves_%d' % slot, os.path.join(HERE, 'leaves.py'))
        m = importlib.util.module_from_spec(s)
        m.SLOT = slot
        s.loader.exec_module(m)
        ENGINES[slot] = m
    return ENGINES[slot]


def leaf(job):
    slot, chart, sign, box, later = job
    return engine(slot).text(chart, sign, box, later)


def closing(t, i):
    """the place behind the bracket that opens at i"""
    d = 0
    for m in BRACKET.finditer(t, i):
        d += 1 if m[0] == '(' else -1
        if d == 0:
            return m.end()
    raise ValueError('no end')


def half(x):
    return (x + 1) // 2


def children(four, cut, b):
    """the parts of a box; four: the first coordinate is complex (chart MS), so the box has eight numbers"""
    head, (t, ht, x, y, h) = b[:-5], b[-5:]
    if cut == 's1':
        g = half(ht)
        return [head + (t + s * g, g, x, y, h) for s in (-1, 1)]
    if cut == 's2':
        g = half(h)
        return [head + (t, ht, x + p * g, y + q * g, g) for p in (-1, 1) for q in (-1, 1)]
    g = half(head[-1])
    if cut == 'sk':
        return [(b[0] + p * g, b[1] + q * g, g) + b[3:] for p in (-1, 1) for q in (-1, 1)]
    return [(b[0] + s * g, g) + b[2:] for s in (-1, 1)]


def jobs(frame):
    """for every @ in its order: bits of a coefficient, chart, sign, box, later form or not"""
    out = []
    for m in THEOREM.finditer(frame):
        name = m[1].split('.')[-1]
        chart = 'MS' if name == 'lfMS' else name[2]
        i = m.end()
        if '@' not in frame[i:frame.index(END, i)]:
            continue
        e = i + 1 if frame[i] == '@' else closing(frame, i)
        box = tuple(int(n[1] or n[3]) if n[2] is None else -int(n[2]) - 1 for n in NUMBER.finditer(frame, e, frame.index(END, e)))
        fixed = 192 if 'LY192' in m[2] else 128, chart, -1 if m[3] == 'false' else 1

        def walk(i, b):
            if frame[i] == '@':
                out.append(fixed + (b, not (chart in 'SW' and name in ('lqS', 'lqW'))))
                return i + 1
            n = NODE.match(frame, i)
            if n[1] in ('out', 'ref'):
                return closing(frame, i)
            i = n.end()
            for c in children(chart == 'MS', n[1], b):
                while frame[i] in ' \n':
                    i += 1
                i = walk(i, c)
            assert frame[i] == ')'
            return i + 1

        assert walk(i, box) == e
    return out


def exceptions():
    x = {}
    p = os.path.join(DATA, 'leaves_as_they_are.tsv')
    if os.path.exists(p):
        for l in open(p, encoding='utf-8'):
            if l[0] != '#':
                m, k, t = l.rstrip('\n').split('\t')
                x.setdefault(m, {})[int(k)] = t.replace('\\n', '\n')
    return x


def fill(name, frame, leaves, x):
    parts = frame.split('@')
    assert len(parts) == len(leaves) + 1, name
    out = [parts[0]]
    for k, p in enumerate(parts[1:]):
        out += [x.get(name, {}).get(k) or leaves[k], p]
    return ''.join(out)


def table_of(module):
    m = re.match(r'W41E_((?:[xyt][MPm]\w*?))_', module)
    return m[1] if m and os.path.exists(os.path.join(DATA, m[1] + '.xz')) else 'common'


def read(table):
    """name, frame of the texts of a table"""
    s = lzma.open(os.path.join(DATA, table + '.xz'), 'rt', encoding='utf-8', newline='\n').read()
    for t in s.split('%%% ')[1:]:
        name, frame = t.split('\n', 1)
        yield name, frame


def one(a):
    """a whole text, by one process"""
    name, frame, out = a
    t = fill(name, frame, [leaf(j) for j in jobs(frame)], one.x)
    if out:
        save(out, name, t)
    return name, hashlib.sha256(t.encode()).hexdigest()


def save(out, name, t):
    p = os.path.join(out, name.replace('.', '/') + '.lean')
    os.makedirs(os.path.dirname(p), exist_ok=True)
    q = '%s.%d.part' % (p, os.getpid())
    with open(q, 'w', encoding='utf-8', newline='\n') as f:
        f.write(t)
    os.replace(q, p)


def main(a):
    one.x = exceptions()
    n = lambda k: int(a[k]) if len(a) > k else min(16, os.cpu_count() or 1)
    pool = multiprocessing.get_context('fork').Pool if 'fork' in multiprocessing.get_all_start_methods() else None
    if a[0] in ('--all', '--sums'):
        out, k = (a[1], n(2)) if a[0] == '--all' else (None, n(1))
        tables = a[2:] if a[0] == '--sums' and len(a) > 2 else sorted(f[:-3] for f in os.listdir(DATA) if f.endswith('.xz'))
        with pool(k) as p:
            for r in p.imap_unordered(one, ((m, f, out) for t in tables for m, f in read(t))):
                if out is None:
                    print('\t'.join(r), flush=True)
        return
    name, out, k = a[0], a[1], n(2)
    frame = dict(read(table_of(name))).get(name)
    if frame is None:
        sys.exit('no such module here: ' + name)
    j = jobs(frame)
    if len(j) > 3 and k > 1 and pool:
        with pool(min(k, len(j))) as p:
            leaves = p.map(leaf, j, 1)
    else:
        leaves = [leaf(x) for x in j]
    save(out, name, fill(name, frame, leaves, one.x))


if __name__ == '__main__':
    if len(sys.argv) < 2 or len(sys.argv) < 3 and sys.argv[1] != '--sums':
        sys.exit(__doc__)
    main(sys.argv[1:])
