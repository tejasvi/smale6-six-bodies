"""tree.py: trees of cuts of a box as rows of hexadecimal digits, and their portions.

A tree is a row of digits, first those of a node, then what is below it:
  0 .. 4   the box is halved across this parameter; the tree of the lower half follows, then that of the upper half
  5 n ..   a mask of n digits (lowest first): the labels that are settled on this box and, above them, the test that each of them needs; the tree below follows
  9 n n .. the same with a mask of 16 digits or more, their number in two digits (the lower one first)
  6        nothing is left to show here
  7 n ..   a mark of n digits
  8        the tree goes on in another module or portion
A box is a tuple of ten whole numbers, the lower and the upper end for each of the five parameters.
"""


def step(d, i):
    """the place behind the node that begins at i, and how many trees follow below it"""
    c = d[i]
    if c in "01234":
        return i + 1, 2
    if c == "9":
        return i + 3 + int(d[i + 1], 16) + 16 * int(d[i + 2], 16), 1
    if c == "5":
        return i + 2 + int(d[i + 1], 16), 1
    if c == "7":
        return i + 2 + int(d[i + 1], 16), 0
    if c in "68":
        return i + 1, 0
    raise ValueError("a digit that begins no node: " + c)


def halves(b, a):
    """the two halves of the box b across the parameter a"""
    lo, hi = b[2 * a], b[2 * a + 1]
    m = (lo + hi) // 2
    return b[:2 * a + 1] + (m,) + b[2 * a + 2:], b[:2 * a] + (m,) + b[2 * a + 1:]


def open_ends(d, box):
    """the boxes of the places where the tree goes on elsewhere (digit 8), in their order"""
    out, todo, i = [], [box], 0
    while todo:
        b = todo.pop()
        c = d[i]
        j, k = step(d, i)
        if k == 2:
            low, high = halves(b, int(c))
            todo += [high, low]
        elif k == 1:
            todo.append(b)
        elif c == "8":
            out.append(b)
        i = j
    return out


def portions(d, box, rule):
    """the tree cut into portions: a portion begins at the first node from above that has no more below it than the rule allows.  rule = (masks, marks, both together).
    Returned: the tree above the portions, with an 8 for each, the digits of the portions, their boxes, the number of masks and the number of marks"""
    node, ends, i = [], [], 0
    while i < len(d):
        j, k = step(d, i)
        node.append([i, k, 1 if d[i] in "59" else 0, 1 if d[i] == "7" else 0, 0])
        i = j
    for v in range(len(node) - 1, -1, -1):
        x = node[v]
        if x[1] == 0:
            x[4] = v + 1
        elif x[1] == 1:
            x[4] = ends.pop()
        else:
            e = ends.pop()
            x[2], x[3], x[4] = node[v + 1][2] + node[e][2], node[v + 1][3] + node[e][3], ends.pop()
        ends.append(x[4])
    top, parts, boxes, todo = [], [], [], [(0, box)]
    while todo:
        v, b = todo.pop()
        i, k, masks, marks, e = node[v]
        if masks <= rule[0] and marks <= rule[1] and masks + marks <= rule[2]:
            top.append("8")
            parts.append(d[i:node[e][0]] if e < len(node) else d[i:])
            boxes.append(b)
        else:
            if k != 2:
                raise ValueError("a node that is no cut and too large for a portion")
            top.append(d[i])
            low, high = halves(b, int(d[i]))
            todo += [(node[v + 1][4], high), (v + 1, low)]
    return "".join(top), parts, boxes, node[0][2], node[0][3]


def number(d):
    """the whole number whose digits are d, the lowest first, as hexadecimal digits"""
    return d[::-1].lstrip("0") or "0"


def box_number(boxes, bits):
    """the boxes in one whole number: `bits` bits for each end, 2^(bits - 1) added to it, the first box lowest"""
    w, h = bits // 4, 1 << (bits - 1)
    return "".join(["%0*x" % (w, x + h) for b in reversed(boxes) for x in reversed(b)]).lstrip("0") or "0"


def filled(d, below):
    """the tree d with the trees `below` put into its open ends"""
    out, i, k = [], 0, 0
    while i < len(d):
        j, _ = step(d, i)
        if d[i] == "8":
            out.append(below[k])
            k += 1
        else:
            out.append(d[i:j].ljust(j - i, "0"))
        i = j
    if k != len(below):
        raise ValueError("%d open ends, %d trees" % (k, len(below)))
    return "".join(out)


def tidy(number_digits):
    """digits of a tree, the lowest first, out of the digits of its number: zeros at the end of the last mark or mask are put back"""
    d = number_digits[::-1]
    need, i = 1, 0
    while need:
        if i >= len(d):
            d += "0"
        c = d[i]
        if c in "579" and i + (3 if c == "9" else 2) > len(d):
            d = d.ljust(i + (3 if c == "9" else 2), "0")
        j, k = step(d, i)
        if j > len(d):
            d = d.ljust(j, "0")
        need += k - 1
        i = j
    if i != len(d):
        raise ValueError("digits behind the tree")
    return d
