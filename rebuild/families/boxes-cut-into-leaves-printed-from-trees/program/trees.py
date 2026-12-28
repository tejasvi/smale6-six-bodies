"""A tree of halvings as one whole number, and the rows of boxes that a Lean text writes out for it.

The Lean files hold, for every box that they cut into leaves, one large number.  Its hexadecimal digits, the lowest first, are the tree in the order
in which one walks through it: 0, 1 or 2 = halve the box along this axis, first the lower half, then the upper one; 3 and more = a leaf, whose test
has the number  digit - 3.  (The Lean function is L6E11.TTRLS.leavesTL.)  Everything else that is long in such a text follows from this number and
from the root box: the list of the leaves, one theorem for each leaf, and the chain that puts them together."""
import re

LONG = re.compile(r'(?<![0-9])[0-9]{40,}(?![0-9])')
WALK = re.compile(r'theorem walk_([0-9]+) : [A-Za-z0-9_.]*leavesTL [0-9]+ ([0-9]+) ' + ' '.join([r'\((-?[0-9]+)\)'] * 6))
MARK = re.compile('\x01([0-9]+)([a-z])\x02')


def digits(number):
    """the hexadecimal digits of the number, the lowest first"""
    return format(number, 'x')[::-1]


def leaves(tree, root):
    """[(test, lo0, lo1, lo2, hi0, hi1, hi2)] in the order of the walk; None if the digits are no whole tree"""
    out, todo, n = [], [tuple(root)], len(tree); at = 0
    while todo:
        if at == n: return None
        d = int(tree[at], 16); at += 1; b = todo.pop()
        if d > 2: out.append((d - 3,) + b); continue
        s = b[d] + b[d + 3]
        if s & 1: return None
        m = s >> 1; up, lo = list(b), list(b); up[d] = m; lo[d + 3] = m; todo.append(tuple(up)); todo.append(tuple(lo))
    return out if at == n else None


BOX = '({1}), ({2}), ({3}), ({4}), ({5}), ({6})'
ROWS = {'l': (', ', '⟨{0}, ' + BOX + '⟩'),
        't': ('\n', 'theorem lf_{k}_{i} : L6E11.TTRLS.leafOK lc_{k} ⟨{0}, ' + BOX + '⟩ = true := by decide +kernel'),
        'c': ('', 'L6E11.TTRLS.allCons lf_{k}_{i} ('),
        'e': ('', ')')}


def rows(kind, k, L):
    """the rows of one kind for all leaves of the tree with the number k in the text"""
    sep, form = ROWS[kind]; return sep.join(form.format(*x, i=i, k=k) for i, x in enumerate(L))


def trees_of(text):
    """{k: leaves} for every line  theorem walk_k  of a text"""
    out = {}
    for m in WALK.finditer(text):
        g = list(map(int, m.groups())); L = leaves(digits(g[1]), g[2:])
        if L: out[g[0]] = L
    return out


def split_text(text):
    """-> (frame, numbers): the text with a mark in the place of every row that follows from a tree and of every long number; join_text gives it back"""
    for k, L in trees_of(text).items():
        for kind in 'ltc':
            q = rows(kind, k, L)
            if text.count(q) == 1: text = text.replace(q, '\x01%d%s\x02' % (k, kind))
        a = text.find('\x01%dc\x02' % k)
        if a >= 0:
            b = re.compile(r'\)+(?![^\n])').search(text, a)
            if b and len(b.group()) >= len(L) and '\n' not in text[a:b.start()]: z = b.end(); text = text[:z - len(L)] + '\x01%de\x02' % k + text[z:]
    numbers = []
    def put(m):
        if m.group() not in numbers: numbers.append(m.group())
        return '\x01%dn\x02' % numbers.index(m.group())
    return LONG.sub(put, text), numbers


def join_text(frame, numbers):
    """the inverse of split_text"""
    text = re.sub('\x01([0-9]+)n\x02', lambda m: numbers[int(m.group(1))], frame); L = trees_of(text)
    return MARK.sub(lambda m: rows(m.group(2), int(m.group(1)), L[int(m.group(1))]), text)
