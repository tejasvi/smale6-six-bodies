#!/usr/bin/env python3
"""write_text.py MODULE OUT  |  --cell SERIES CELL OUT  |  --all OUT  |  --list

Writes the Lean texts of the modules GBQ1E1C.<series>.HL.<cell>.<class>.<chart>.r<root>[g<part>], series C9, C9F21, C9W12, C9R17.
Reads only ../data beside this file. Needs Python 3.8 or later and the program `zstd`.

A text is a frame with marks and the numbers of one certificate.

data/frames.json            a list of frames; a frame is the text of a file with marks:
    [[p]]  <cell>.<class>.<chart>            [[q]]  the same with the last name behind it
    [[c]]  the cell      [[k]]  the class    [[r]]  the number of the root      [[l]]  the leaves, "first..last"
    [[0]], [[1]], ..     the values of the line in their order (pc, h, x0, y0, rR, rI, rt, CB, and R where it is written out)
    (in the file the marks stand between the brackets U+27E6 and U+27E7)
data/<series>/<cell>.tsv.zst   one line a module, fields separated by TAB:
    class, chart (its parts joined by "."), last name, number of the frame, the values; the last value is "first last" when the frame has the mark [[l]]
"""
import glob
import json
import os
import re
import subprocess
import sys

HERE = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data')
A, Z = '\u27e6', '\u27e7'
_frames = []


def frames():
    if not _frames:
        with open(os.path.join(HERE, 'frames.json'), encoding='utf-8') as f:
            _frames.extend(json.load(f))
    return _frames


def rows(series, cell):
    path = os.path.join(HERE, series, cell + '.tsv.zst')
    if not os.path.isfile(path):
        sys.exit('no such cell: %s %s' % (series, cell))
    out = subprocess.run(['zstd', '-dcq', '--long=24', path], stdout=subprocess.PIPE, check=True).stdout.decode('utf-8')
    for line in out.splitlines():
        yield line.split('\t')


def text(series, cell, row):
    cls, chart, last, number = row[:4]
    values = row[4:]
    t = frames()[int(number)]
    root = re.match(r'r(\d+)', last).group(1)
    if A + 'l' + Z in t:
        t = t.replace(A + 'l' + Z, '..'.join(values[-1].split(' ')))
        values = values[:-1]
    place = '%s.%s.%s' % (cell, cls, chart)
    for mark, word in (('k', cls), ('c', cell), ('r', root), ('q', place + '.' + last), ('p', place)):
        t = t.replace(A + mark + Z, word)
    return re.sub(A + r'(\d+)' + Z, lambda m: values[int(m.group(1))], t)


def write(out, series, cell, row):
    module = 'GBQ1E1C.%s.HL.%s.%s.%s.%s' % (series, cell, row[0], row[1], row[2])
    path = os.path.join(out, module.replace('.', '/') + '.lean')
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w', encoding='utf-8', newline='') as f:
        f.write(text(series, cell, row))


def cells():
    for path in sorted(glob.glob(os.path.join(HERE, '*', '*.tsv.zst'))):
        series = os.path.basename(os.path.dirname(path))
        yield series, os.path.basename(path)[:-8]


def main(a):
    if a == ['--list']:
        for s, c in cells():
            for r in rows(s, c):
                print('GBQ1E1C.%s.HL.%s.%s.%s.%s' % (s, c, r[0], r[1], r[2]))
    elif len(a) == 4 and a[0] == '--cell':
        for r in rows(a[1], a[2]):
            write(a[3], a[1], a[2], r)
    elif len(a) == 2 and a[0] == '--all':
        for s, c in cells():
            for r in rows(s, c):
                write(a[1], s, c, r)
    elif len(a) == 2:
        p = a[0].split('.')
        if len(p) < 7 or p[0] != 'GBQ1E1C' or p[2] != 'HL':
            sys.exit('not a module of this folder: ' + a[0])
        for r in rows(p[1], p[3]):
            if [r[0], r[1], r[2]] == [p[4], '.'.join(p[5:-1]), p[-1]]:
                write(a[1], p[1], p[3], r)
                return
        sys.exit('no such module: ' + a[0])
    else:
        sys.exit(__doc__)


if __name__ == '__main__':
    main(sys.argv[1:])
