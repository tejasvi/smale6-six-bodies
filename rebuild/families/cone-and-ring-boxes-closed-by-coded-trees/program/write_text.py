"""Writes Lean texts with coded trees.

    python3 -I -B write_text.py MODULE OUT          -> OUT/<path of the module>.lean, one text
    python3 -I -B write_text.py --table K OUT       -> all texts of table K (see data/index.tsv)
    python3 -I -B write_text.py --sums FIRST END    -> nothing is written; module TAB SHA-256 of every text of the tables FIRST .. END - 1

A table (data/tables/) holds the texts with @T@ in the place of every coded tree, and for the trees only their shape: tags, axes, kinds of the leaves and a
few whole numbers.  The start values inside a tree, four fifths of its digits, follow from the box in front of it; trees.py computes them with whole numbers."""
import bisect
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
CODE = re.compile(r'BoxClosed_\w+ ([-()0-9 ]+?) :=\s*Exists\.intro \([\w.]*decodeTree @T@\)')
NEXT = '\n@@@\n'


def read_table(k):
    head, tags, axes, kinds, numbers, texts = lzma.open(os.path.join(ROOT, 'data', 'tables', '%04d.xz' % k), 'rt', encoding='utf-8', newline='\n').read().split('\n', 5)
    return json.loads(head), tags, axes, kinds, numbers.split(' '), texts.split(NEXT)


def charts():
    """the programs of the charts, and the layout of the numbers in this family"""
    d = json.load(open(os.path.join(ROOT, 'data', 'programs.json')))
    return [trees.Chart(p) for p in d['programs']], trees.LAYOUT[d['layout']]


def texts_of(table, charts, only=None):
    """module, text of the files of a table"""
    C, (_, writer) = charts
    head, tags, axes, kinds, numbers, texts = table
    at = [0, 0, 0, 0]
    for i, m in enumerate(head['names']):
        n = head['counts'][i]
        if only is None or m in only:
            digit = (int(x) for x in tags[at[0]:at[0] + n[0]]), (int(x) for x in axes[at[1]:at[1] + n[1]]), (int(x) for x in kinds[at[2]:at[2] + n[2]])
            w = writer(*digit, (int(x) for x in numbers[at[3]:at[3] + n[3]]), {d[0]: d[1:] for d in head['odd'].get(str(i), [])})
            part, last = [], 0
            for f in CODE.finditer(texts[i]):
                b = [int(x.strip('()')) for x in f.group(1).split()]
                part += [texts[i][last:f.end() - 4], hex(w.tree(C[head['program'][i]], b))]
                last = f.end() - 1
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
        k, only, out = int(a[1]), None, a[2]
    else:
        first = [l.split('\t')[1] for l in open(os.path.join(ROOT, 'data', 'index.tsv')) if l[0] != '#']
        k, only, out = bisect.bisect_right(first, a[0]) - 1, {a[0]}, a[1]
    n = 0
    for m, t in texts_of(read_table(max(k, 0)), C, only):
        p = os.path.join(out, m.replace('.', '/') + '.lean')
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, 'w', encoding='utf-8', newline='\n') as f:
            f.write(t)
        n += 1
    if n == 0:
        sys.exit('no text for ' + a[0])


if __name__ == '__main__':
    if len(sys.argv) not in (3, 4):
        sys.exit(__doc__)
    main(sys.argv[1:])
