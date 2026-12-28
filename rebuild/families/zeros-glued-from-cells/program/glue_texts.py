# glue_texts.py : the texts of the files that join the cells of a zero, out of the short form in data/<package>.<zero>.xz.
# A block holds the texts of one zero, with these signs in place of what follows from the rest:
#   ‹x00013›   the cell number 00013 with the prefix x of the block's list of prefixes;   ·  the cell named last in this line;   ᵃ ᵇ  the last but one and the
#              last cell named as  V32H2C.<cell>
#   †lr        the way to a part of a union: Or.inl (Or.inr (h))
#   «x00013»   the box of that cell, «#17» box 17 of the block's list, printed as its two corners in units of 2^-64
#   • or ◦     the middle of the common part of the boxes of the two cells that are named next (•) or were named last (◦) as  <a>.okc <b>.okc : three fractions
#   °          the same point again
#   ¤          where this point lies in the boxes of the two cells named last, over a common denominator, and for both all products of the three coordinates
#              up to degree 6, made whole by the 6th power of the denominator (¤(8 8 6): the 8th power, up to degree 8 and 6);   ¢  the same with
#              the positions and these three numbers given in the text
import lzma
import os
import re
from fractions import Fraction

DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data')
ONE = 1 << 64
NUM = r'(-?\d+)'
POINT = r'\(\(\(%s / (\d+)\), \(%s / (\d+)\), \(%s / (\d+)\)\) : ℚ × ℚ × ℚ\)' % (NUM, NUM, NUM)
SIGNED = r'\((\d), (\d+)\)'
PLACE = r'\(%s, %s, %s\) (\d+)' % (SIGNED, SIGNED, SIGNED)
TWO = r'(\w+)\.okc BA2RC\.(\w+)\.okc'
STEP = re.compile(r'%s|•|◦|°|¤(?:\(\d+ \d+ \d+\))?|¢%s %s (\d+) (\d+) (\d+)|%s' % (TWO, PLACE, PLACE, POINT))
NEXT = re.compile(TWO)
CELL = re.compile(r'(V32H2C\.)?(?:‹(.)(\d+)›|·|ᵃ|ᵇ)')
WAY = re.compile(r'†([lr]+)')
BOX = re.compile(r'«(.)(\d+)»')


def show_box(b): return '((%d, %d, %d), (%d, %d, %d))' % b
def show_point(p): return '(((%d / %d), (%d / %d), (%d / %d)) : ℚ × ℚ × ℚ)' % tuple(x for q in p for x in (q.numerator, q.denominator))
def show_place(s, x, d): return '((%d, %d), (%d, %d), (%d, %d)) %d' % (s[0], x[0], s[1], x[1], s[2], x[2], d)


def middle(a, b):
    """the middle of the common part of two boxes"""
    return tuple(Fraction(max(a[i], b[i]) + min(a[i + 3], b[i + 3]), 2 * ONE) for i in range(3))


def lcm(a, b):
    x, y = a, b
    while y:
        x, y = y, x % y
    return a // x * b


def place(p, b):
    """where p lies in the box b, -1 .. 1 in each coordinate: signs, numerators, common denominator"""
    u = [(2 * p[i] * ONE - b[i] - b[i + 3]) / (b[i + 3] - b[i]) for i in range(3)]
    d = 1
    for q in u:
        d = lcm(d, q.denominator)
    return [int(q < 0) for q in u], [abs(int(q * d)) for q in u], d


def monomials(n, _known={}):
    if n not in _known:
        _known[n] = [(i, j, d - i - j) for d in range(n + 1) for i in range(d, -1, -1) for j in range(d - i, -1, -1)]
    return _known[n]


def products(s, x, d, n, m):
    """sign and size of d^n u^i v^j w^k for u, v, w = x / d, up to degree m; a product that is 0 keeps its sign"""
    q = [[1], [1], [1]]
    for c in range(3):
        for _ in range(m):
            q[c].append(q[c][-1] * x[c])
    e = [d ** c for c in range(n + 1)]
    return '[%s]' % ', '.join('(%d, %d)' % ((i * s[0] + j * s[1] + k * s[2]) & 1, e[n - i - j - k] * q[0][i] * q[1][j] * q[2][k]) for i, j, k in monomials(m))


def both(a, b, n=6, k=6, m=6): return '%s %s %d %s %s' % (show_place(*a), show_place(*b), n, products(*a, n, k), products(*b, n, m))


def expand_line(line, names, boxes, prefixes):
    """names: cell -> box, boxes: the numbered ones"""
    if '‹' in line:
        last, held = [''], ['', '']

        def cell(m):
            t = m.group(0)
            if t in 'ᵃᵇ':
                return held['ᵃᵇ'.index(t)]
            if m.group(2):
                last[0] = prefixes[ord(m.group(2)) - 97] + m.group(3)
            if m.group(1):
                held[:] = [held[1], last[0]]
            return (m.group(1) or '') + last[0]
        line = CELL.sub(cell, line)
    if '†' in line:
        line = WAY.sub(lambda m: ''.join('Or.in%s (' % c for c in m.group(1)) + 'h' + ')' * len(m.group(1)), line)
    if any(c in line for c in '•◦°¤¢'):
        two, at = [None], [None]
        whole = line

        def step(m):
            t, g = m.group(0), m.groups()
            if g[0]:
                two[0] = (g[0], g[1])
                return t
            if t in '•◦':
                a, b = NEXT.search(whole, m.end()).groups() if t == '•' else two[0]
                at[0] = middle(names[a], names[b])
                return show_point(at[0])
            if t == '°':
                return show_point(at[0])
            if t[0] == '¤':
                return both(place(at[0], names[two[0][0]]), place(at[0], names[two[0][1]]), *(int(c) for c in t[2:-1].split()))
            if t[0] == '¢':
                return both(([int(x) for x in g[2:8:2]], [int(x) for x in g[3:8:2]], int(g[8])), ([int(x) for x in g[9:15:2]], [int(x) for x in g[10:15:2]], int(g[15])), *(int(c) for c in g[16:19]))
            at[0] = tuple(Fraction(int(g[19 + 2 * i]), int(g[20 + 2 * i])) for i in range(3))        # a point that stands in the text
            return t
        line = STEP.sub(step, line)
    if '«' in line:
        line = BOX.sub(lambda m: show_box(boxes[int(m.group(2))] if m.group(1) == '#' else names[prefixes[ord(m.group(1)) - 97] + m.group(2)]), line)
    return line


def expand(text, names, boxes, prefixes): return '\n'.join(expand_line(l, names, boxes, prefixes) for l in text.split('\n'))


def block(name):
    """names, boxes, prefixes; then the texts in short form: name, text"""
    with lzma.open(os.path.join(DATA, name + '.xz'), 'rt', encoding='utf-8', newline='\n') as f:
        prefixes = f.readline().rstrip('\n').split(' ')
        n, k = (int(x) for x in f.readline().split())
        names, boxes = {}, []
        for _ in range(n):                           # the boxes of cells: prefix and number, corners
            w = f.readline().split()
            names[prefixes[ord(w[0][0]) - 97] + w[0][1:]] = tuple(int(x) for x in w[1:])
        for _ in range(k):
            boxes.append(tuple(int(x) for x in f.readline().split()))
        yield names, boxes, prefixes
        for l in f:
            m, c = l.rstrip('\n').split('\t')
            t = f.read(int(c))
            f.read(1)
            yield m, t


def texts(name):
    """all files of a block: name, text"""
    b = block(name)
    names, boxes, prefixes = next(b)
    for m, t in b:
        yield m, expand(t, names, boxes, prefixes)
