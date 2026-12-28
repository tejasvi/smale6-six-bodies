"""make_file.py DATA MODULE OUT          writes the Lean text of one module into the folder OUT, under its module path
make_file.py DATA all OUT [WORKERS]    writes all files (WORKERS processes side by side, 1 without this word)

DATA/trees/<package>.xz   the files of tiles, one line a file, eleven fields:
    module; head comment; the box of the file (four integers, times 2^-80); shape of the tree (tiles.cut); the remarks behind the boxes; the zeros at the
    centres, fourteen doubles a tile (real and imaginary part of the seven unknowns), each as the 16 hexadecimal digits of its eight bytes, lowest
    byte first; the two radii of every tile; the lists of seven weights and, where there are several, which one each tile has; form of the matrix
    steps (linear.py: H or S, one sign for the file or one a tile); changes; the first 16 digits of the SHA-256 of the text
    A change is  tile:place,units  or  tile:place=number : where a part of the zero is smaller than 2^-27 the text does not hold all its digits, and one or
    the other of the numbers that follow from it is a unit of the last place off. The place counts the 434 integers of tiles.numbers.
DATA/other.xz             all other files, one line a file: module and text (as JSON)
"""
import hashlib
import json
import lzma
import os
import struct
import sys

import tiles


def text_of(line):
    module, head, box, shape, remarks, zeros, radii, weights, forms, changes, total = line.rstrip('\n').split('\t')
    box = tuple(int(x) for x in box.split())
    remarks, radii = remarks.split(','), [tuple(map(int, r.split())) for r in radii.split(',')]
    lists, _, which = weights.partition('|')
    lists = [tuple(map(int, w.split())) for w in lists.split(';')]
    which = [int(k) for k in which.split()] if which else [0] * len(radii)
    w = struct.unpack('<%dd' % (14 * len(radii)), bytes.fromhex(zeros))
    change = {}
    for t in changes.split():
        k, _, rest = t.partition(':')
        change[int(k)] = rest.split(';')
    parts = []
    for k, (a, b, d, e) in enumerate(tiles.cut(shape, box)[2]):
        zero = [tiles.number(w[14 * k + 2 * i], w[14 * k + 2 * i + 1]) for i in range(7)]
        n = tiles.numbers(((a + b) // 2, (b - a) // 2, (d + e) // 2, (e - d) // 2), zero, forms[k if len(forms) > 1 else 0] == 'S')
        for c in change.get(k, ()):
            if '=' in c:
                place, value = map(int, c.split('='))
                n[place] = value
            else:
                place, units = map(int, c.split(','))
                n[place] += units * tiles.last_place(n[place])
        parts.append((n, radii[k], lists[which[k]], remarks[k]))
    text = tiles.file_text(module, head, box, shape, parts)
    if hashlib.sha256(text.encode()).hexdigest()[:16] != total:
        raise SystemExit('%s: this computer gives other last digits than the published sum' % module)
    return module, text


def write(out, module, text):
    path = os.path.join(out, *module.split('.')) + '.lean'
    os.makedirs(os.path.dirname(path), exist_ok=True)
    new = '%s.%d' % (path, os.getpid())     # written aside and renamed: no cut text stands under its name
    with open(new, 'w', newline='') as f:
        f.write(text)
    os.replace(new, path)


def package(module):
    """the file of data/trees in which a module stands: its name without the last part"""
    return module.rpartition('.')[0]


def lines(path):
    with lzma.open(path, 'rt') as f:
        yield from f


def one(job):
    try:
        write(job[0], *text_of(job[1]))
    except SystemExit as x:          # a worker of a Pool must not end with SystemExit (the pool would wait for its answer for ever): it answers with the sentence
        return str(x)
    return 1


def main():
    if len(sys.argv) not in (4, 5):
        raise SystemExit(__doc__)
    data, wanted, out = sys.argv[1:4]
    if wanted == 'all':
        n = 0
        for line in lines(os.path.join(data, 'other.xz')):
            write(out, *json.loads(line))
            n += 1
        folder = os.path.join(data, 'trees')
        jobs = ((out, line) for name in sorted(os.listdir(folder)) for line in lines(os.path.join(folder, name)))
        workers = int(sys.argv[4]) if len(sys.argv) > 4 else 1
        if workers > 1:
            import multiprocessing
            with multiprocessing.Pool(workers) as pool:
                got = list(pool.imap_unordered(one, jobs, chunksize=4))
        else:
            got = list(map(one, jobs))
        bad = [x for x in got if isinstance(x, str)]
        n += len(got) - len(bad)
        print('%d files written' % n)
        if bad:
            raise SystemExit('%d files not written, for instance %s' % (len(bad), bad[0]))
        return
    path = os.path.join(data, 'trees', package(wanted) + '.xz')
    if os.path.exists(path):
        for line in lines(path):
            if line.startswith(wanted + '\t'):
                return write(out, *text_of(line))
    for line in lines(os.path.join(data, 'other.xz')):
        if line.startswith('["%s", ' % wanted):
            return write(out, *json.loads(line))
    raise SystemExit('no such module: ' + wanted)


if __name__ == '__main__':
    main()
