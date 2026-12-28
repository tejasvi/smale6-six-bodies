"""make_text.py: Lean files with trees of enclosures, from texts with marks and one table of trees.

    make_text.py MODULE OUT              one file, OUT/<path of the module>.lean
    make_text.py --names FILE OUT [N]    the files whose modules stand in FILE, one a line, on N processes
    make_text.py --all OUT [N]           all files
    make_text.py --list                  the names of all files
    make_text.py --test                  the files in samples/ once more: does this machine give the published bytes?

data/frames.tar.zst holds every file with a mark @ in the place of the number of each leaf.  Before the first token of a term stands @tree:place; the number of the tree in
the table and the place of the term in it (0 lower left, 1 lower right, 2 upper left, 3 upper right quarter, again and again; nothing for a whole tree).
data/trees.tsv.zst has a line for each tree: number, chart, box (middle and half width of the first parameter, the same of the second, in units of 2^-60), pattern, solution in the
middle of the box, options.  STRIP_EMIT names the compiled strip_emit.c (make.sh compiles it)."""
import os
import re
import subprocess
import sys
import tarfile
from concurrent.futures import ProcessPoolExecutor

HOME = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MARK = re.compile(r'@(\d+):(\d*);')
ITEM = re.compile(r'@(\d+):(\d*);|SheetTree\.split|nat_lit @')
if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)


def unpacked(name):
    return subprocess.Popen(['zstd', '-dcq', '--long=27', os.path.join(HOME, 'data', name)], stdout=subprocess.PIPE)


def frames(want=None):
    """module -> text with marks, for the modules in want (None: all)"""
    p, f = unpacked('frames.tar.zst'), {}
    with tarfile.open(fileobj=p.stdout, mode='r|') as t:
        for i in t:
            m = i.name[:-5].replace('/', '.')
            if i.isfile() and (want is None or m in want):
                f[m] = t.extractfile(i).read().decode('utf-8')
        while p.stdout.read(1 << 20):
            pass
    if p.wait():
        raise SystemExit('data/frames.tar.zst cannot be read')
    return f


def table(want=None):
    """number of a tree -> chart, box, pattern, solution, options"""
    p, t = unpacked('trees.tsv.zst'), {}
    for l in p.stdout:
        no, rest = l.decode('ascii').rstrip('\n').split('\t', 1)
        if want is None or int(no) in want:
            t[int(no)] = rest.split('\t')
    if p.wait():
        raise SystemExit('data/trees.tsv.zst cannot be read')
    return t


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


def trees(rows):
    """number of a tree -> its leaves, for lines of the table"""
    if not rows:
        return {}
    s = ''.join('BOX x %s %s\nTREE %d %s %s %s\n' % (c, box, no, pattern, y, options) for no, (c, box, pattern, y, options) in rows.items())
    r = subprocess.run([os.environ['STRIP_EMIT']], input=s, stdout=subprocess.PIPE, stderr=subprocess.PIPE, universal_newlines=True)
    if r.returncode:
        raise SystemExit(r.stderr or 'strip_emit ended with code %d' % r.returncode)
    return {int(k[1]): leaves(k) for k in (l.split() for l in r.stdout.split('\n') if l.startswith('T '))}


def needed(text):
    return {int(m.group(1)) for m in MARK.finditer(text)}


def filled(text, found):
    """the text with the numbers in the place of the marks"""
    at = [0, []]

    def one(m):
        if m.group(1):
            at[:] = [int(m.group(1)), [m.group(2)]]
            return ''
        if not at[1]:                                    # a term whose numbers stand in the text, or no term at all
            return m.group(0)
        p = at[1].pop()
        if m.group(0) == 'SheetTree.split':
            at[1] += [p + '3', p + '2', p + '1', p + '0']
            return m.group(0)
        return 'nat_lit %d' % found[at[0]][p]
    return ITEM.sub(one, text)


def write(out, module, text):
    """a file appears under its name only when it is whole"""
    p = os.path.join(out, *module.split('.')) + '.lean'
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open('%s.%d' % (p, os.getpid()), 'w', encoding='utf-8', newline='\n') as o:
        o.write(text)
    os.replace('%s.%d' % (p, os.getpid()), p)


def together(f):
    """[(modules, trees)]: files that hold parts of the same trees stand together"""
    of, up = {}, {}

    def top(x):
        while up.setdefault(x, x) != x:
            up[x] = up[up[x]]
            x = up[x]
        return x
    for m, t in f.items():
        of[m] = needed(t)
        for n in of[m]:
            up[top(n)] = top(m)
    g = {}
    for m in f:
        a = g.setdefault(top(m), ([], set()))
        a[0].append(m)
        a[1].update(of[m])
    return list(g.values())


def group(a):
    f, rows, out = a
    found = trees(rows)
    for m, t in f.items():
        write(out, m, filled(t, found))
    return len(f)


def many(f, out, n):
    t = table(set().union(*map(needed, f.values())))
    jobs = [({m: f[m] for m in ms}, {no: t[no] for no in sorted(ns)}, out) for ms, ns in together(f)]
    jobs.sort(key=lambda j: -sum(len(r[2]) for r in j[1].values()))
    done = 0
    with ProcessPoolExecutor(n) as p:
        for k in p.map(group, jobs):
            done += k
    print(done, 'files')


def main():
    a = sys.argv[1:]
    if a == ['--list']:
        print('\n'.join(sorted(frames())))
    elif a == ['--test']:
        d = os.path.join(HOME, 'samples')
        s = {os.path.relpath(os.path.join(r, x), d)[:-5].replace(os.sep, '.'): os.path.join(r, x) for r, _, y in os.walk(d) for x in y if x.endswith('.lean')}
        f = frames(s)
        t = table(set().union(*map(needed, f.values())))
        bad = [m for m in f if filled(f[m], trees({n: t[n] for n in needed(f[m])})) != open(s[m], encoding='utf-8', newline='').read()]
        if bad:
            raise SystemExit('This machine gives other last digits than the published texts (%d of %d samples).' % (len(bad), len(s)))
    elif a and a[0] == '--all' and len(a) in (2, 3):
        many(frames(), a[1], int(a[2]) if len(a) == 3 else os.cpu_count())
    elif a and a[0] == '--names' and len(a) in (3, 4):
        want = {l.strip() for l in open(a[1])} - {''}
        f = frames(want)
        many(f, a[2], int(a[3]) if len(a) == 4 else os.cpu_count())
        if len(f) != len(want):
            raise SystemExit('no such module: %s' % ' '.join(sorted(want - set(f))[:5]))
    elif len(a) == 2 and a[0][:1] != '-':
        f = frames({a[0]})
        if not f:
            raise SystemExit('no such module: ' + a[0])
        write(a[1], a[0], filled(f[a[0]], trees(table(needed(f[a[0]])))))
    else:
        raise SystemExit(__doc__)


if __name__ == '__main__':
    main()
