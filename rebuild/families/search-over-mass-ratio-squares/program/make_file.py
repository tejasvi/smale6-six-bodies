"""make_file.py MODULE OUT : writes the Lean text of one file of the family below OUT.
data/leaves.tsv.xz has one line for every leaf of the search: cell, number of the leaf, form of its files, segments a file, number of segments, form of the file
that puts them together, number of steps, notes on single files, and the states after every segment (see search_files.stack)."""
import json
import lzma
import os
import re
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import search_files as S

DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data')


def lines(name):
    with lzma.open(os.path.join(DATA, name), 'rt', encoding='utf-8') as f:
        for l in f:
            yield l.rstrip('\n')


def forms(name):
    return [json.loads(l) for l in open(os.path.join(DATA, name), encoding='utf-8')]


def between(code, given):
    """states after the single steps of one segment: letters (one choice a step) or the states themselves"""
    if given and given[0] in 'xab':
        out, c = [], '' if code == 'r' else code
        for o in given:
            c = S.step(c, o)
            out.append(c)
        return out
    return given.split(' ')


class Leaf:
    def __init__(self, line):
        a = line.split('\t')
        self.cell, self.letter, self.leaf = a[0], a[1][0], a[1][1:]
        self.form, self.per, self.count, self.join, self.pieces = int(a[2]), int(a[3]), int(a[4]), a[5], a[6]
        self.notes = {}
        for w in a[7].split() if a[7] != '-' else []:
            j, x = w.split(':')
            self.notes.setdefault(int(j), []).append(x)
        self.states = ['r'] + (a[8].split(' ') if a[8] else []) + ['-']

    def name(self, j):
        return '%s.%s%s_%d' % (self.cell, self.letter, self.leaf, j)

    def files(self):
        return [j for j in range(1, -(-self.count // self.per) + 1) if '-' not in self.notes.get(j, ())]

    def text(self, j, F, steps):
        """file number j; steps = the line of data/steps.tsv.xz of this file, if it is proved in smaller steps"""
        a = (j - 1) * self.per
        code = self.states[a:a + self.per + 1]
        note = self.notes.get(j, ())
        f = F[next((int(x[1:]) for x in note if x[0] == 'f'), self.form)]
        t = S.segment_file(f, self.name(j), self.cell, self.leaf, a, self.count, [S.stack(c) for c in code])
        for x in note:
            if x[0] == 's':
                t = S.in_steps(t, int(x[1:]), [[S.stack(c) for c in between(code[k], g)] for k, g in enumerate(steps)])
            if x[0] == 'q':
                t = S.in_parts(t, self.name(j), int(x[1:]))
        return t

    def parts(self, j, F):
        """the part files of file number j: name, text"""
        size = next((int(x[1:]) for x in self.notes.get(j, ()) if x[0] == 'q'), 0)
        if not size:
            return
        a = (j - 1) * self.per
        code = self.states[a:a + self.per + 1]
        t = S.segment_file(F[self.form], self.name(j), self.cell, self.leaf, a, self.count, [S.stack(c) for c in code])
        for k in range(1, -(-(len(code) - 1) // size) + 1):
            yield S.part_name(self.name(j), k), S.part_file(t, self.name(j), size, k)

    def whole(self, F, G):
        return S.leaf_file(F[self.form], G[int(self.join)], '%s.L%s' % (self.cell, self.leaf), self.cell, self.letter, self.leaf, self.count, self.per, self.pieces)


def other_texts():
    """the files that are kept as texts (states written as paths): name, text"""
    for table in ('texts.xz', 'parts.xz'):
        with lzma.open(os.path.join(DATA, table), 'rt', encoding='utf-8', newline='\n') as f:
            for l in f:
                m, n = l.rstrip('\n').split('\t')
                t = f.read(int(n))
                f.read(1)
                yield m, re.sub('⟪(\\d*)⟫', lambda x: S.stack(x.group(1)), t)


def heavy(m):
    """the heavy leaves of the older search: see heavy_files.py"""
    import heavy_files as H
    tab = H.table()
    h = H.home(m, tab)
    for n, t in H.texts(h, tab, H.boxes()) if h else ():
        if n == m:
            return t
    raise SystemExit('not a file of this program: ' + m)


def make(m):
    if re.match(r'RefA2D1\.(KBH|PDH|PDIH|PDXH)\.', m):
        return heavy(m)
    g = re.fullmatch(r'(RefA2D1\.CBX\.\w+\.\w+)\.([GHL])(\d+)(?:_(\d+))?', m)
    if g:
        F = forms('forms.jsonl')
        for l in lines('leaves.tsv.xz'):
            c, n = l.split('\t', 2)[:2]
            if c == g.group(1) and n[1:] == g.group(3) and (n[0] == g.group(2) or g.group(2) == 'L'):
                x = Leaf(l)
                if g.group(2) == 'L':
                    if x.join != '-':
                        return x.whole(F, forms('leaf_forms.jsonl'))
                elif int(g.group(4)) in x.files():
                    j, steps = int(g.group(4)), None
                    if any(w[0] == 's' for w in x.notes.get(j, ())):
                        steps = next(s.split('\t')[1:] for s in lines('steps.tsv.xz') if s.startswith(m + '\t'))
                    return x.text(j, F, steps)
    g = re.fullmatch(r'RefLead1T\.([A-Za-z0-9]+)_(\w+)\.([GH])(\d+)_(\d+)Q\d+', m)
    if g and m not in open(os.path.join(DATA, 'parts_not_here.txt')).read().split():
        F, cell = forms('forms.jsonl'), 'RefA2D1.CBX.%s.%s' % (g.group(1), g.group(2))
        for l in lines('leaves.tsv.xz'):
            if l.startswith('%s\t%s%s\t' % (cell, g.group(3), g.group(4))):
                for n, t in Leaf(l).parts(int(g.group(5)), F):
                    if n == m:
                        return t
    for n, t in other_texts():
        if n == m:
            return t
    raise SystemExit('not a file of this program: ' + m)


def main():
    m, out = sys.argv[1:3]
    t = make(m)
    p = os.path.join(out, *m.split('.')) + '.lean'
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, 'w', encoding='utf-8', newline='\n') as f:
        f.write(t)


if __name__ == '__main__':
    main()
