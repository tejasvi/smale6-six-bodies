"""make_text.py MODULE OUT          writes the Lean text of MODULE to OUT/<path of the module>.lean
   make_text.py --box MODULE OUT    writes all files of the box to which MODULE belongs
   make_text.py --list              names of all files that this program writes

The numbers of the leaves come from strip_emit, which reads a tree as one line of data/trees.tsv.zst (B package box chart m2 h2 m3 h3 form leaves / T number pattern solution options).
The texts of C143C3D and C143CC are written by rule (strip_print.py); those of the other packages stand in data/<package>.tar.zst with a mark in the place of every leaf (fill_frames.py)."""
import os
import re
import subprocess
import sys
import tarfile

P = os.path.dirname(os.path.abspath(__file__))
D = os.path.join(os.path.dirname(P), 'data')
sys.path.insert(0, P)
import fill_frames as F  # noqa: E402
import strip_print as S  # noqa: E402

PRINTED = ('C143C3D', 'C143CC')
FRAMES = ('C143CH3', 'C143E4HU', 'T26G5H', 'T26G5I')


def unpacked(name):
    return subprocess.Popen(['zstd', '-dcq', '--long=27', os.path.join(D, name)], stdout=subprocess.PIPE)


def boxes(pkg=None, box=None):
    """the boxes of the table, each with its trees; only one of them if it is named"""
    f, cur, rows, tag = unpacked('trees.tsv.zst'), None, [], pkg and 'B\t%s\t%s\t' % (pkg, box)
    for l in f.stdout:
        l = l.decode('ascii')
        if l[0] == 'B':
            if cur:
                yield cur, rows
                if tag:
                    f.kill()
                    return
            cur, rows = (l.rstrip('\n').split('\t')[1:], []) if not tag or l.startswith(tag) else (None, [])
        elif cur:
            rows.append(l.rstrip('\n').split('\t')[1:])
    if cur:
        yield cur, rows


def records(b, rows):
    """number of a tree -> its line out of strip_emit, for the rows of a box"""
    if not rows:
        return {}
    r = subprocess.run([os.environ.get('STRIP_EMIT', P + '/strip_emit')], input='BOX x %s\n' % ' '.join(b[2:7]) + ''.join('TREE %s\n' % ' '.join(x) for x in rows), capture_output=True, text=True)
    if r.returncode:
        raise SystemExit(r.stderr or 'strip_emit ended with code %d' % r.returncode)
    return {int(k[1]): k for k in (l.split() for l in r.stdout.split('\n') if l.startswith('T '))}


def printed(b, rows, want=None):
    """files of a box by rule: {name without the box: text}; want = one of these names, None = all"""
    trees = {int(x[0]): S.from_pattern(x[1]) for x in rows}
    make = lambda: S.Box(b[0], b[1], int(b[2]), b[3:7], trees, int(b[7]), int(b[8]))
    B = make()
    if want is not None and want not in B.files():
        raise SystemExit('the box %s has no file %s' % (b[1], want))
    n = None if want is None else B.needs(want)
    trees.update({i: S.from_record(k)[0] for i, k in records(b, [x for x in rows if n is None or int(x[0]) in n]).items()})
    B = make()
    return {f: B.text(f) for f in (B.files() if want is None else [want])}


def filled(b, rows, texts):
    """the texts of a box with the numbers in the place of the marks: {file: text}"""
    n = set().union(*(F.needs(t) for t in texts.values()))
    trees = {i: F.leaves(k) for i, k in records(b, [x for x in rows if int(x[0]) in n]).items()} if n else {}
    return {f: F.fill(t, trees) for f, t in texts.items()}


def frames(pkg, want):
    """texts with marks: those members of a package for which want(name) holds"""
    f = unpacked(pkg + '.tar.zst')
    with tarfile.open(fileobj=f.stdout, mode='r|') as t:
        return {i.name[:-5]: t.extractfile(i).read().decode('utf-8') for i in t if want(i.name[:-5])}


def write(out, pkg, name, text):
    p = '%s/%s/%s.lean' % (out, pkg, name)
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p + '.part%d' % os.getpid(), 'w', encoding='utf-8') as o:
        o.write(text)
    os.replace(p + '.part%d' % os.getpid(), p)


def main(a):
    if a == ['--list']:
        for b, rows in boxes():
            if b[0] in PRINTED:
                for f in S.Box(b[0], b[1], int(b[2]), b[3:7], {int(x[0]): S.from_pattern(x[1]) for x in rows}, int(b[7]), int(b[8])).files():
                    print('%s.M%s%s' % (b[0], b[1], f))
        for p in FRAMES:
            for i in tarfile.open(fileobj=unpacked(p + '.tar.zst').stdout, mode='r|'):
                print('%s.%s' % (p, i.name[:-5]))
        return
    whole = a[0] == '--box'
    module, out = a[-2:]
    pkg, name = module.split('.', 1) if '.' in module else (module, '')
    if pkg in PRINTED:
        m = re.fullmatch(r'M(.*?)([PQ]\d+)?', name)
        for b, rows in boxes(pkg, m.group(1)) if m else ():
            for f, t in printed(b, rows, None if whole else m.group(2) or '').items():
                write(out, pkg, 'M%s%s' % (b[1], f), t)
            return
    elif pkg in FRAMES:
        g = F.group_of(name)
        texts = frames(pkg, (lambda n: F.group_of(n) == g) if whole else (lambda n: n == name))
        if texts:
            b, rows = next(boxes(pkg, g), (None, []))
            for f, t in filled(b, rows, texts).items():
                write(out, pkg, f, t)
            return
    raise SystemExit('this program writes no file ' + module)


if __name__ == '__main__':
    main(sys.argv[1:])
