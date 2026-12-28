"""columns.py: the seven large numbers in the file of a column, out of the boxes of its roots and its trees.

A column is a row of boxes in five real parameters, its roots.  A tree cuts every root into smaller boxes; large trees are cut into chunks, so that the kernel can test one chunk after the other.
Boxes are ten whole numbers, lower and upper end on each of the five axes.  In the file a chunk is a row of hexadecimal digits, its steps, each cut followed by all of its first half and then
all of its second half:
0 .. 4  cut the box in the middle along this axis            8  a further chunk begins here, with this box
5, 9    a test with its number, then the rest of the tree    6  done            7  a region that is treated elsewhere, with its number
The numbers stand behind the step, the last digit first, with their length in front (one digit after 5 and 7, two digits after 9).

A pack in data/trees has three parts.  1: the pieces, one a line; a piece is what stands between a cut and the end of a leaf (tests, then 6, 7 or 8), and the same pieces come back many times.
2: a line for each column: its name and the boxes of its roots, as differences to the root before.  3: a line for each column, its trees, one digit after the other: 0 .. 4 a cut,
5 .. c the pieces 0 to 7, d and one digit the pieces 8 to 23, e and two digits the pieces 24 to 279, f and five digits the others, from 280 on.

The chunks are numbered root by root: the root's own chunk first, then the further chunks in the order in which they come up.  From this follow
t  the digits of all chunks one behind the other          o  where each chunk begins in them
b  the boxes of all chunks                                a  the choices of a cube root that are still open in a chunk, eight bits (all of them, 255, in every chunk of these files)
k  for each chunk the number of its further chunks and which they are     j  where each chunk begins in k     r  the chunks of the roots"""
import lzma, os

TREES = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data', 'trees')
NAMES = dict(t='tslab', b='bslab', o='oslab', a='aslab', k='kslab', j='koslab', r='rslab')


def read(name):
    """the columns of one pack of data/trees: {module: (roots, trees, pieces)}"""
    pieces, first, trees = (part.split('\n') for part in lzma.open(os.path.join(TREES, name + '.xz'), 'rt').read().split('\0'))
    out = {}
    for f, t in zip(first, trees):
        module, *d = f.split()
        roots, box = [], [0] * 10
        for i in range(0, len(d), 10):
            box = [a + int(b) for a, b in zip(box, d[i:i + 10])]
            roots.append(tuple(box))
        out[module] = roots, t, pieces
    return out


def begins(piece):
    """does a further chunk begin at the end of this piece?"""
    i = 0
    while piece[i] in '59':
        i += 2 + int(piece[i + 1], 16) if piece[i] == '5' else 3 + int(piece[i + 1], 16) + 16 * int(piece[i + 2], 16)
    return piece[i] == '8'


def row(numbers, digits):
    """whole numbers side by side in one number, the first one lowest, each with so many hexadecimal digits"""
    return ''.join(['%0*x' % (digits, x) for x in reversed(numbers)]).lstrip('0') or '0'


def numbers(roots, trees, pieces):
    boxes, inner, starts, first, begin, text, new, at = [], [], [], [], [0], [], {}, 0
    for root in roots:
        first.append(len(boxes))
        todo = [root]
        for box in todo:                                      # grows while it is read
            halves, further, long = [box], [], 0
            while halves:
                c, b, at = trees[at], halves.pop(), at + 1
                if c in '01234':
                    a = 2 * int(c)
                    middle = (b[a] + b[a + 1]) >> 1
                    halves += [b[:a] + (middle,) + b[a + 1:], b[:a + 1] + (middle,) + b[a + 2:]]
                else:
                    more = {'d': 1, 'e': 2, 'f': 5}.get(c, 0)
                    n = int(trees[at:at + more], 16) + {'d': 8, 'e': 24, 'f': 280}[c] if more else int(c, 16) - 5
                    at, c = at + more, pieces[n]
                    if n not in new:
                        new[n] = begins(c)
                    if new[n]:
                        further.append(b)
                text.append(c)
                long += len(c)
            starts.append(len(inner))
            inner += [len(further)] + [first[-1] + len(todo) + i for i in range(len(further))]
            boxes.append(box)
            begin.append(begin[-1] + long)
            todo += further
    if at != len(trees):
        raise ValueError('a tree is longer than its boxes')
    ends = [2 * x if x >= 0 else -2 * x - 1 for b in boxes for x in b]                # the sign goes into the lowest bit
    return dict(t=''.join(text)[::-1].lstrip('0') or '0', b=row(ends, 12), o=row(begin, 8), a=row([255] * len(boxes), 2), k=row(inner, 8), j=row(starts, 8), r=row(first, 8))


def in_parts(c, digits):
    """the definition of a number that is written in parts of 65,536 hexadecimal digits"""
    name, part = NAMES[c], 1 << 16
    parts = [digits[max(0, i - part):i] for i in range(len(digits), 0, -part)]
    whole = '%s_c%d' % (name, len(parts) - 1)
    for i in reversed(range(len(parts) - 1)):
        whole = '((%s <<< %d) + %s_c%d)' % (whole, 4 * part, name, i)
    return ''.join(['%s_c%d : Nat := 0x%s\ndef ' % (name, i, p) for i, p in enumerate(parts)]) + '%s : Nat := %s' % (name, whole)
