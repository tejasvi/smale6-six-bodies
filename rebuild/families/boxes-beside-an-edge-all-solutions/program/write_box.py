#!/usr/bin/env python3
"""write_box.py MODULE OUT      the Lean text of a module and of all other modules of its box (some minutes)
write_box.py --all OUT        all boxes, one process a box (env WORKERS, default: all processors); a box whose files stand there is not done again
write_box.py --boxes          the boxes: module name without its last part, form, centre and half width in tau, centre and half width in t

data/boxes.tsv: name, form (3, 4, 5: edge x = 0; x: corner x = t = 0), centre and half width in tau and in t.
data/starts.txt.xz: for each box of the edge three lines: name and families of the 120 solutions (n, f, p, m = N, F, Up, Um); the branches (a digit 0, 1, 2 for each cube root, 0 or 1 for each square root);
rough values z of the unknown, real and imaginary part.  A Newton iteration makes them exact; they fix which solution stands in which place."""
import concurrent.futures, lzma, os, re, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__)); BASE = os.path.dirname(HERE); FAMILY = {'n': 'N', 'f': 'F', 'p': 'Up', 'm': 'Um'}


def table():
    with open(os.path.join(BASE, 'data', 'boxes.tsv')) as f: return {r[0]: r[1:] for r in (l.rstrip('\n').split('\t') for l in f if l.strip() and l[0] != '#')}


def starts(name):
    import end_kit; mp = end_kit.mp
    with lzma.open(os.path.join(BASE, 'data', 'starts.txt.xz'), 'rt') as f:
        for l in f:
            if l.startswith(name + ' '): kinds = l.split()[1]; words = f.readline().split(); z = f.readline().split(); return [(FAMILY[k], w, mp.mpc(z[2 * i], z[2 * i + 1])) for i, (k, w) in enumerate(zip(kinds, words))]
    raise KeyError(name)


def write(module, out):
    m = re.fullmatch(r'C1XBox\.Box(\w+?)(Data|Base|Pairs|Final|P[0-9]+)V1', module); boxes = table()
    if not m or m[1] not in boxes: sys.exit('no such module here: ' + module)
    sys.path.insert(0, HERE); import certificates, texts
    name = m[1]; form = boxes[name][0]; box = tuple(certificates.mp.mpf(x) for x in boxes[name][1:]); got = texts.box(certificates.corner(box) if form == 'x' else certificates.edge(box, starts(name)), name, form)
    if module not in got: sys.exit('no such module here: ' + module)
    for k, lines in got.items():
        f = os.path.join(out, *k.split('.')) + '.lean'; os.makedirs(os.path.dirname(f), exist_ok=True); part = '%s.%d.part' % (f, os.getpid())      # several calls may write into the same OUT
        with open(part, 'w', encoding='utf-8') as h: h.write('\n'.join(lines) + '\n')
        os.replace(part, f)


def one(job):
    name, out = job; k = 'C1XBox.Box%sFinalV1' % name
    return 0 if os.path.exists(os.path.join(out, *k.split('.')) + '.lean') else subprocess.run([sys.executable, '-B', os.path.abspath(__file__), k, out]).returncode


if __name__ == '__main__':
    a = sys.argv[1:]
    if a[:1] == ['--boxes']:
        for n, r in table().items(): print('C1XBox.Box' + n, *r, sep='\t')
    elif a[:1] == ['--all'] and len(a) == 2:
        with concurrent.futures.ThreadPoolExecutor(int(os.environ.get('WORKERS') or os.cpu_count())) as ex: bad = sum(c != 0 for c in ex.map(one, [(n, a[1]) for n in table()]))
        print('boxes that failed: %d' % bad); sys.exit(1 if bad else 0)
    elif len(a) == 2: write(*a)
    else: sys.exit(__doc__)
