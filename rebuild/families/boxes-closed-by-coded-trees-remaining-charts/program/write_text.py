"""Writes Lean texts with coded trees.

    python3 -I -B write_text.py MODULE OUT          -> OUT/<path of the module>.lean, one text
    python3 -I -B write_text.py --table K OUT       -> all texts of table K (see data/index.tsv)
    python3 -I -B write_text.py --sums FIRST END    -> nothing is written; module TAB SHA-256 of every text of the tables FIRST .. END - 1

A table (data/tables/) holds the texts with @T@ in the place of every coded tree, and for the trees only their shape: tags, axes, kinds of the leaves and a
few whole numbers.  The start values inside a tree, four fifths of its digits, follow from the box in front of it; trees.py computes them with whole numbers."""
import hashlib
import json
import lzma
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.setrecursionlimit(20000)
import trees  # noqa: E402

ROOT = os.path.dirname(HERE)
EIGHT = r'((?:\(?-?\d+\)? ){7}\(?-?\d+\)?)'
CODE = (r'(?:(?:BoxClosed|ms2_root_|geom_)\w* ' + EIGHT + r'(?: :=\s*Exists\.intro| none none)?(?: \([\w.]*decodeM?Tree)?|'
        r'pieceClosed\w* ROOT (\d+) (\d+)) ')                                                          # what stands in front of a tree
MARK = re.compile(CODE + '@T@')
WHOLE = re.compile(r'def ROOT : Box8 := Box8\.mk ([-()0-9 ]+)\n')
NEXT = '\n@@@\n'


def read_table(k):
    head, tags, axes, kinds, numbers, texts = lzma.open(os.path.join(ROOT, 'data', 'tables', '%04d.xz' % k), 'rt', encoding='utf-8', newline='\n').read().split('\n', 5)
    return json.loads(head), tags, axes, kinds, numbers.split(' '), texts.split(NEXT)


def charts():
    """the programs of the charts, each with the layout of its numbers"""
    return [(trees.Chart(d['steps']), *trees.LAYOUT[d['layout']]) for d in json.load(open(os.path.join(ROOT, 'data', 'programs.json')))]


def integers(s):
    return [int(x.strip('()')) for x in s.split()]


def box_of(found, whole):
    """the box of a tree: its eight ends stand in front of it, or the way to it from the last whole box ROOT above it: d steps, one octal digit each, 2 axis + half"""
    if found.group(1):
        return integers(found.group(1))
    b, d, k = [w for p, w in whole if p < found.start()][-1], int(found.group(2)), int(found.group(3))
    for j in range(d - 1, -1, -1):
        g = k >> 3 * j & 7
        b = trees.cut(b, g >> 1)[g & 1]
    return b


def whole_boxes(text):
    return [(r.start(), integers(r.group(1))) for r in WHOLE.finditer(text)]


def texts_of(table, charts, only=None):
    """module, text of the files of a table"""
    head, tags, axes, kinds, numbers, texts = table
    at = [0, 0, 0, 0]
    for i, m in enumerate(head['names']):
        n = head['counts'][i]
        if only is None or m in only:
            digit = (int(x) for x in tags[at[0]:at[0] + n[0]]), (int(x) for x in axes[at[1]:at[1] + n[1]]), (int(x, 16) for x in kinds[at[2]:at[2] + n[2]])
            c, _, writer = charts[head['program'][i]]
            w = writer(*digit, (int(x) for x in numbers[at[3]:at[3] + n[3]]), {d[0]: d[1:] for d in head['odd'].get(str(i), [])})
            part, last, whole = [], 0, whole_boxes(texts[i])
            for f in MARK.finditer(texts[i]):
                x = w.tree(c, box_of(f, whole))
                part += [texts[i][last:f.end() - 3], x if isinstance(x, str) else hex(x)]
                last = f.end()
            yield m, ''.join(part) + texts[i][last:]
        at = [a + b for a, b in zip(at, n)]


def main(a):
    C = charts()
    if a[0] == '--sums':
        for k in range(int(a[1]), int(a[2])):
            for m, t in texts_of(read_table(k), C):
                print(m, hashlib.sha256(t.encode()).hexdigest(), sep='\t', flush=True)
        return
    if a[0] == '--table':
        tables, only, out = [int(a[1])], None, a[2]
    else:
        index = [l.split('\t') for l in open(os.path.join(ROOT, 'data', 'index.tsv')) if l[0] != '#']
        tables, only, out = [int(x[0]) for x in index if x[1] <= a[0] <= x[2]], {a[0]}, a[1]
    n = 0
    for k in tables:
        for m, t in texts_of(read_table(k), C, only):
            p = os.path.join(out, m.replace('.', '/') + '.lean')
            os.makedirs(os.path.dirname(p), exist_ok=True)
            with open(p, 'w', encoding='utf-8', newline='\n') as f:
                f.write(t)
            n += 1
        if n:
            break
    if n == 0:
        sys.exit('no text for ' + a[0])


if __name__ == '__main__':
    if len(sys.argv) not in (3, 4):
        sys.exit(__doc__)
    main(sys.argv[1:])
