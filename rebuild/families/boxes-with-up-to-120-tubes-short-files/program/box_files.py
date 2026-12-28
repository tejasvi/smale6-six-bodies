#!/usr/bin/env python3
"""box_files.py MODULE OUT      writes the Lean text of MODULE to OUT/<its path>.lean
   box_files.py --list           the names of all files that this folder writes
   box_files.py --all OUT        all of them (about 2 GB)

The short files of a box in three parameters differ from box to box only in the name of the box and in the way the 100 to 120 tubes were shared out among the files.
data/forms.json.xz   the forms: texts with marks in place of the name of the box (mark 0: the whole name, 1 and 2: parts of it, 9: a word in the head line)
data/styles.json.xz  a style says for every file of a box which form it has
data/boxes.tsv.xz    one line a box: package, name, number of the root, letter, style, word of the head line"""
import json, lzma, os, sys
D = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data')
def load():
    rd = lambda f: lzma.open(os.path.join(D, f), 'rt', encoding='utf-8').read()
    F = json.loads(rd('forms.json.xz')); Y = json.loads(rd('styles.json.xz')); B = {}
    for l in rd('boxes.tsv.xz').split('\n'):
        if l: p, b, r, m, y, g = l.split('\t'); B[p + '.' + b + r + m] = (p, b, int(y), g)
    return F, Y, B
def marks(p, b):
    """the ways the name of a box is written inside a text"""
    c = b.rstrip('._'); q = c.split('.')[-1]; o = [c]
    if p == 'NRL1': o += [q, q[1:].replace('x', '_') if 'x' in q else q]
    elif p == 'NPBS3C': o += [c[1:]]
    elif p == 'NPBS3W': o += [c.split('_', 1)[1] if '_' in c else c]
    return o
def text(F, Y, B, stem, end):
    p, b, y, g = B[stem]; t = F[Y[y][end]]
    for i, w in enumerate(marks(p, b)): t = t.replace('\x01%d\x01' % i, w)
    return t.replace('\x019\x01', g)
def split(B, Y, name):
    """the box and the end of a module name"""
    for i in range(len(name) - 1, 0, -1):
        s = name[:i]
        if s in B and name[i:] in Y[B[s][2]]: return s, name[i:]
    sys.exit('not one of the files of this folder: ' + name)
def write(out, name, t):
    f = os.path.join(out, *name.split('.')) + '.lean'; os.makedirs(os.path.dirname(f), exist_ok=True)
    with open(f, 'w', encoding='utf-8', newline='') as h: h.write(t)
if __name__ == '__main__':
    if len(sys.argv) < 2: sys.exit(__doc__)
    F, Y, B = load()
    if sys.argv[1] == '--list':
        for s in B:
            for e in Y[B[s][2]]: print(s + e)
    elif sys.argv[1] == '--all':
        for s in B:
            for e in Y[B[s][2]]: write(sys.argv[2], s + e, text(F, Y, B, s, e))
    else: s, e = split(B, Y, sys.argv[1]); write(sys.argv[2], sys.argv[1], text(F, Y, B, s, e))
