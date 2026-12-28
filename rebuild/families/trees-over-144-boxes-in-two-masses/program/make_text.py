"""make_text.py: the Lean files of 144 boxes from the texts with marks and the table of trees.

    make_text.py MODULE OUT              one file, OUT/C143NRE1K/BT/<name>.lean
    make_text.py --box BOX OUT           all files of one box (one of its modules or its name)
    make_text.py --all OUT [PROCESSES]   all files
    make_text.py --list                  the names of all files

data/frames.tar.zst holds every file with a mark @ in the place of the number of each leaf; at the beginning of a term stands @tree:place@, the number of the tree and the
place of the term in it (0 lower left, 1 lower right, 2 upper left, 3 upper right quarter, again and again).  data/trees.tsv.zst has a line B for each box (name, middle and
half width in m2, the same in m3, in units of 2^-60) and under it a line T for each tree (number, chart, pattern, solution in the middle of the box, corrections).
STRIP_EMIT names the compiled strip_emit.c (make.sh compiles it)."""
import os
import re
import subprocess
import sys
import tarfile
from concurrent.futures import ProcessPoolExecutor

DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data')
PACKAGE = 'C143NRE1K.BT.'
ITEM = re.compile(r'@(\d+):(\d*)@|SheetTree\.split|nat_lit @')
if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)


def unpacked(name):
    return subprocess.Popen(['zstd', '-dcq', '--long=27', os.path.join(DATA, name)], stdout=subprocess.PIPE)


def frames(want=None):
    """name -> text with marks, for the names that want accepts"""
    p = unpacked('frames.tar.zst')
    with tarfile.open(fileobj=p.stdout, mode='r|') as t:
        f = {os.path.basename(i.name)[:-5]: t.extractfile(i).read().decode('utf-8') for i in t if i.isfile() and (want is None or want(os.path.basename(i.name)[:-5]))}
        while p.stdout.read(1 << 20):
            pass
    if p.wait():
        raise SystemExit('data/frames.tar.zst cannot be read')
    return f


def box_of(name):
    return re.sub(r'P\d+(S\d+)?$', '', name)


def table(box=None):
    """box -> (middle and half widths, lines of its trees)"""
    p, out, cur = unpacked('trees.tsv.zst'), {}, None
    for l in p.stdout:
        f = l.decode('ascii').rstrip('\n').split('\t')
        if f[0] == 'B':
            cur = out.setdefault(f[1], (f[2:], [])) if box in (None, f[1]) else None
        elif cur:
            cur[1].append(f[1:])
    if p.wait():
        raise SystemExit('data/trees.tsv.zst cannot be read')
    return out


def packed(t):
    """a leaf as one number: the width W in the lowest eight bits, then fields of W bits: chart, kill code, class, and every whole number v as 2 v or -2 v - 1"""
    s = [int(t[0]), int(t[1]), int(t[2])] + [2 * v if v >= 0 else -2 * v - 1 for v in map(int, t[3:])]
    w = max(1, max(x.bit_length() for x in s))
    return int(''.join(format(x, '0%db' % w) for x in reversed(s)) + format(w, '08b'), 2)


def leaves(k):
    """place -> packed leaf, out of a line of strip_emit"""
    out, st, i = {}, [''], 2
    while i < len(k):
        p = st.pop()
        if k[i] == 'S':
            st += [p + '3', p + '2', p + '1', p + '0']
            i += 1
            continue
        j = i + 4 + 78 + 72 * (1, 3, 6)[int(k[i + 3])]
        out[p] = packed(k[i + 1:j])
        i = j
    return out


def trees(box, rows, want):
    """number of a tree -> its leaves"""
    s, chart = [], None
    for no, c, pattern, y, corrections in rows:
        if int(no) in want:
            if c != chart:
                chart = c
                s.append('BOX x %s %s' % (c, ' '.join(box)))
            s.append('TREE %s %s %s %s' % (no, pattern, y, corrections))
    if not s:
        return {}
    r = subprocess.run([os.environ['STRIP_EMIT']], input='\n'.join(s) + '\n', stdout=subprocess.PIPE, stderr=subprocess.PIPE, universal_newlines=True)
    if r.returncode:
        raise SystemExit(r.stderr or 'strip_emit ended with code %d' % r.returncode)
    return {int(k[1]): leaves(k) for k in (l.split() for l in r.stdout.split('\n') if l.startswith('T '))}


def filled(text, found):
    """the text with the numbers in the place of the marks"""
    at = [0, []]

    def one(m):
        if m.group(1):
            at[:] = [int(m.group(1)), [m.group(2)]]
            return ''
        if not at[1]:                                    # the next tree of a list
            at[:] = [at[0] + 1, ['']]
        p = at[1].pop()
        if m.group(0) == 'SheetTree.split':
            at[1] += [p + '3', p + '2', p + '1', p + '0']
            return m.group(0)
        return 'nat_lit %d' % found[at[0]][p]
    parts = re.split(r'(@\d+:\d*@[^\n]*(?:\n [^\n]*|\n\][^\n]*)*)', text)
    return ''.join(ITEM.sub(one, p) if p.startswith('@') else p for p in parts)


def wanted(text):
    """the numbers of the trees whose leaves stand in a text"""
    n = set()
    for a in re.finditer(r'@(\d+):(\d*)@([^\n]*(?:\n [^\n]*|\n\][^\n]*)*)', text):
        no, open_ = int(a.group(1)), 1
        n.add(no)
        for m in ITEM.finditer(a.group(3)):
            if not open_:
                no, open_ = no + 1, 1
                n.add(no)
            open_ += 3 if m.group(0) == 'SheetTree.split' else -1
    return n


def texts(box, f, tab=None):
    """name -> text, for texts with marks of one box"""
    b, rows = (tab or table(box))[box]
    found = trees(b, rows, set().union(*(wanted(t) for t in f.values())))
    return {k: filled(t, found) for k, t in f.items()}


def write(out, f):
    d = os.path.join(out, *PACKAGE.strip('.').split('.'))
    os.makedirs(d, exist_ok=True)
    for k, t in f.items():
        p = os.path.join(d, k + '.lean')
        with open('%s.%d' % (p, os.getpid()), 'w', encoding='utf-8', newline='\n') as o:
            o.write(t)
        os.replace('%s.%d' % (p, os.getpid()), p)


def whole_box(a):
    box, f, t, out = a
    write(out, texts(box, f, {box: t}))
    return box


def main():
    a = sys.argv[1:]
    if a == ['--list']:
        print('\n'.join(PACKAGE + k for k in frames()))
    elif len(a) in (2, 3) and a[0] == '--all':
        f, t = frames(), table()
        by = {}
        for k in f:
            by.setdefault(box_of(k), {})[k] = f[k]
        with ProcessPoolExecutor(int(a[2]) if len(a) == 3 else os.cpu_count()) as p:
            for b in p.map(whole_box, [(b, by[b], t.get(b, ([], [])), a[1]) for b in sorted(by, key=lambda b: -len(by[b]))]):
                print(b, flush=True)
    elif len(a) == 3 and a[0] == '--box' or len(a) == 2 and a[0].startswith(PACKAGE):
        name = a[-2][len(PACKAGE):] if a[-2].startswith(PACKAGE) else a[-2]
        f = frames((lambda k: box_of(k) == box_of(name)) if len(a) == 3 else (lambda k: k == name))
        if not f:
            raise SystemExit('no such file: ' + a[-2])
        write(a[-1], texts(box_of(name), f))
    else:
        raise SystemExit(__doc__)


if __name__ == '__main__':
    main()
