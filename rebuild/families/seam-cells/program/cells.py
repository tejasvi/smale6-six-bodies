#!/usr/bin/env python3
"""cells.py writes the Lean files whose names begin with HS1 (cells beside the seams of input 35) from the records in ../data.

  python3 cells.py MODULE OUT     writes the file of MODULE into the folder OUT
  python3 cells.py --all OUT      writes all files
  python3 cells.py --list         prints the names of all modules, one a line, and writes nothing

What a record holds. Most of these files say: on every small box of a cell one of a few tests succeeds. The boxes are the leaves of a tree
that halves the box of the cell again and again, so a file of some megabytes follows from the first box, the tree and the number of the
test on each leaf. The rest of a file is a frame that many files share.
  data/frames-cells.json.zst  a list of frames (frames-other.json.zst for the files that belong to no cell). A frame is a text with places: \\x01 the name of the module, \\x02 the name of its cell,
                              \\x03 the next number of the record, \\x04 the next tree of the record
  data/records-*.tsv.zst      one file a seam (the name in the file name) and one for all files that belong to no cell; one line a module: name,
                              number of its frame, the numbers separated by commas, then for each tree three fields: number of its frame,
                              first box (eight numbers: two centres with two coordinates each, four half widths), tree
A tree is written from the root down: a b c d halve the box in one of its four directions, the left half first; a digit is a leaf with the
number of its test (a larger number stands in brackets); the sign _ marks a box that is checked as one piece.
The frame of a tree has four parts: the two lines for one piece (its tree and the check of its box), the lines behind them (\\x05 the tree above
the pieces, \\x06 the list of their boxes, \\x07 the first box), and the line of one piece in the last proof. \\x08 is the number of the piece,
\\x0b its box, \\x0c its tree.

Python 3.8 or later, nothing but its standard library, and the program zstd to open the data.
"""
import glob
import json
import os
import subprocess
import sys

DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data')
SPLIT = {'a': '.sTx', 'b': '.sTy', 'c': '.sRx', 'd': '.sRy'}


def box_text(b):
    return '⟨⟨%d, %d⟩, ⟨%d, %d⟩, %d, %d, %d, %d⟩' % b


def halves(b, k):
    """the two halves of a box: two centres (x, y), then the four half widths"""
    i = 'abcd'.index(k)
    h = b[4 + i]
    if h % 2:
        raise ValueError('a half width is odd')
    h //= 2
    low, high = list(b), list(b)
    low[i] -= h
    high[i] += h
    low[4 + i] = high[4 + i] = h
    return tuple(low), tuple(high)


def pieces(tree, first):
    """the pieces of a tree as (box, text of its own tree) from left to right, and the text of the tree above them, whose leaves count the pieces"""
    out, pos, n = [], [0], len(tree)

    def term():
        c = tree[pos[0]]
        pos[0] += 1
        if c in SPLIT:
            left = term()
            return '(%s %s %s)' % (SPLIT[c], left, term())
        if c == '(':
            e = tree.index(')', pos[0])
            c = tree[pos[0]:e]
            pos[0] = e + 1
        return '(.leaf %s)' % c

    def above(b):
        c = tree[pos[0]]
        pos[0] += 1
        if c == '_':
            j = len(out)
            out.append(None)
            out[j] = (b, term() if pos[0] < n and tree[pos[0]] != ';' else None)
            if pos[0] < n and tree[pos[0]] == ';':
                pos[0] += 1
            return '(.leaf %d)' % j
        low, high = halves(b, c)
        left = above(low)
        return '(%s %s %s)' % (SPLIT[c], left, above(high))

    top = above(first)
    if pos[0] != n:
        raise ValueError('the tree has a rest')
    return out, top


def tree_text(frame, first, tree):
    """the lines of one tree"""
    line_tree, line_check, behind, line_proof = frame
    ps, top = pieces(tree, first)
    boxes = [box_text(b) for b, _ in ps]
    out = []
    if line_check:
        for j, (_, t) in enumerate(ps):
            out.append(line_tree.replace('\x08', str(j)).replace('\x0c', t))
            out.append(line_check.replace('\x08', str(j)).replace('\x0b', boxes[j]))
    listed = ', '.join('(%s, %d)' % (b, j) for j, b in enumerate(boxes))
    out.append(behind.replace('\x05', top).replace('\x06', listed).replace('\x07', box_text(first)))
    lines = '\n'.join(out)
    if line_proof:
        lines += ',\n     '.join(line_proof.replace('\x08', str(j)).replace('\x0b', b) for j, b in enumerate(boxes))
    return lines


def parts_of(module):
    """seam and cell of a module: its name up to one of ff, tt, ft, tf, and up to the number behind the N, X or R that follows"""
    for i in range(5, len(module) - 2):
        if module[i:i + 2] in ('ff', 'tt', 'ft', 'tf') and module[i + 2] in 'NXR' and module[i + 3:i + 4].isdigit():
            j = i + 3
            while j < len(module) and module[j].isdigit():
                j += 1
            return module[:i], module[:j]
    return 'other', module


def cell_of(module):
    return parts_of(module)[1]


def text(module, frames, number, numbers, trees):
    """the text of a module from its record"""
    out = frames[number].split('\x03')
    if len(out) != len(numbers) + 1:
        raise ValueError('numbers')
    s = ''.join(a + b for a, b in zip(out, list(numbers) + ['']))
    parts = s.split('\x04')
    if len(parts) != len(trees) + 1:
        raise ValueError('trees')
    s = parts[0]
    for (f, first, tree), rest in zip(trees, parts[1:]):
        s += tree_text(frames[f], first, tree) + rest
    return s.replace('\x01', module).replace('\x02', cell_of(module))


def read_line(line):
    f = line.rstrip('\n').split('\t')
    trees = [(int(f[i]), tuple(int(x) for x in f[i + 1].split(',')), f[i + 2]) for i in range(3, len(f), 3)]
    return f[0], int(f[1]), f[2].split(',') if f[2] else [], trees


def opened(path):
    return subprocess.Popen(['zstd', '-dcq', '--long=27', path], stdout=subprocess.PIPE, encoding='utf-8')


def main(argv):
    if argv == ['--list']:
        for p in sorted(glob.glob(os.path.join(DATA, 'records-*.tsv.zst'))):
            for line in opened(p).stdout:
                print(line[:line.index('\t')])
        return
    if len(argv) != 2:
        raise SystemExit(__doc__)
    what, out = argv
    os.makedirs(out, exist_ok=True)
    lists = {}
    n = 0
    for p in sorted(glob.glob(os.path.join(DATA, 'records-%s.tsv.zst' % ('*' if what == '--all' else parts_of(what)[0])))):
        kind = 'other' if p.endswith('records-other.tsv.zst') else 'cells'
        if kind not in lists:
            lists[kind] = json.load(opened(os.path.join(DATA, 'frames-%s.json.zst' % kind)).stdout)
        z = opened(p)
        for line in z.stdout:
            if what != '--all' and not line.startswith(what + '\t'):
                continue
            module, number, numbers, trees = read_line(line)
            with open(os.path.join(out, module + '.lean'), 'w', encoding='utf-8', newline='\n') as f:
                f.write(text(module, lists[kind], number, numbers, trees))
            n += 1
            if what != '--all':
                break
        z.stdout.close()
        z.wait()
        if n and what != '--all':
            break
    if not n:
        raise SystemExit('no such module: ' + what)
    print('%d files written' % n)


if __name__ == '__main__':
    main(sys.argv[1:])
