"""fill_frames.py: texts with a mark @ in the place of every leaf.

A leaf belongs to a tree: the file name without its piece (GROUP) names the box, the name of the definition (s<number>_r<path>, t<number>_r<path>, b<number>) the tree and
the place where its term begins.  In the term a split has four quarters: lower left 0, lower right 1, upper left 2, upper right 3."""
import re

import strip_print as S

LEAF = re.compile(r'(SheetTree\.split)|C143ONR\.LeafPack\.pLeaf \(nat_lit (@)\)')
DEF = re.compile(r'(noncomputable def (\S+) : (?:SheetTree|List SheetTree) := )(.*?)(?=\n(?:noncomputable |private |theorem |def |#|end |/--|\n))', re.S)
PIECE = re.compile(r'(?:T\d+)?P\d+r?$|(?:T\d+)_r\d*$|S\d+_r\d*$|T\d+r?$|[PQ]\d+$')


def group_of(f):
    """the name of a file without its piece"""
    return PIECE.sub('', f) or f


def places(name, body):
    """(number of the tree, path) for every mark of a definition, in order"""
    a, b = re.fullmatch(r'[A-Za-z]+(\d+)_r(\d*)', name), re.fullmatch(r'[A-Za-z]+(\d+)', name)
    if not a and not b:
        return []
    no, base, out, st = int((a or b).group(1)), a.group(2) if a else '', [], []
    for m in LEAF.finditer(body):
        if not st:
            st = [base]                                         # the next term of the definition
        p = st.pop()
        if m.group(1):
            st += [p + '3', p + '2', p + '1', p + '0']
            continue
        out.append((no, p))
        if not st:
            no += 1                                             # a list: one tree after the other
    return out


def leaves(tokens):
    """path -> numbers of the leaf, out of one line of strip_emit"""
    out, st, i = {}, [''], 2
    while i < len(tokens):
        p = st.pop()
        if tokens[i] == 'S':
            st += [p + '3', p + '2', p + '1', p + '0']
            i += 1
            continue
        j = i + 4 + 78 + 72 * (1, 3, 6)[int(tokens[i + 3])]
        out[p] = tokens[i + 1:j]
        i = j
    return out


def needs(text):
    """the numbers of the trees whose leaves stand in a text"""
    return {n for m in DEF.finditer(text) if '@' in m.group(3) for n, _ in places(m.group(2), m.group(3))}


def fill(text, trees):
    def one(m):
        if '@' not in m.group(3):
            return m.group(0)
        it = iter(places(m.group(2), m.group(3)))

        def leaf(k):
            if k.group(1):
                return k.group(0)
            n, p = next(it)
            return k.group(0).replace('@', str(S.pack(trees[n][p])))
        return m.group(1) + LEAF.sub(leaf, m.group(3))
    return DEF.sub(one, text)
