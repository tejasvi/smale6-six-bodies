"""cut_trees.py: a tree of cuts of a box, the same tree in small portions, and the six whole numbers in which a module stores the portions.

A tree is a row of hexadecimal digits, first the digits of a node, then what is below it:
  0 .. 4   the box is halved across this parameter; the tree of the lower half follows, then that of the upper half
  5        a mask of at most 15 digits: how many digits, the digits (lowest first); the tree below follows.  The set bits are the labels that are settled on this box,
  9        the bits above the lowest eight tell the kernel which test to use for which label; 9 is the same with a mask of 16 digits or more, their number as two digits
  6        nothing is left to show here
  7        a mark: how many digits, the digits
  8        the tree goes on in another portion
A box is a row of ten whole numbers: lower and upper end for each parameter.
"""
HALF = "01234"


def nodes(d):
    """for each node of a tree (or of a portion of one) d: where its digits begin and end, and how many trees follow below it (2, 1 or 0)"""
    n, i, out = len(d), 0, []
    while i < n:
        c = d[i]
        if c in HALF:
            j, k = i + 1, 2
        elif c == "5":
            j, k = i + 2 + int(d[i + 1], 16), 1
        elif c == "6" or c == "8":
            j, k = i + 1, 0
        elif c == "9":
            j, k = i + 3 + int(d[i + 1], 16) + 16 * int(d[i + 2], 16), 1
        elif c == "7":
            j, k = i + 2 + int(d[i + 1], 16), 0
        else:
            raise ValueError("a digit that begins no node: " + c)
        out.append((i, j, k))
        i = j
    return out


def portions(d, box, labels, most):
    """the portions in their order, each as (digits, box, open labels, numbers of the portions below), and the number of leaves of the whole tree.
    The rule, from the leaves up: where a cut has more than `most` leaves left below it, the half with more of them (the lower one when both have the same number)
    becomes a portion of its own, and the other half too when it still has too many.  The portions are numbered level by level."""
    tree = nodes(d)
    own, upper, below, leaves = bytearray(len(tree)), {}, [], 0
    for v in range(len(tree) - 1, -1, -1):
        k = tree[v][2]
        if k == 0:
            below.append((v, 1))
            leaves += 1
        elif k == 1:
            below.append((v, below.pop()[1]))
        else:
            low, high = below.pop(), below.pop()
            upper[v] = high[0]
            left = low[1] + high[1]
            if left > most:
                big, small = (low, high) if low[1] >= high[1] else (high, low)
                own[big[0]] = 1
                left = 1 + small[1]
                if left > most:
                    own[small[0]] = 1
                    left = 2
            below.append((v, left))
    out, work, number = [], [(0, tuple(box), labels)], 1
    for top, b0, l0 in work:
        digits, further, todo = [], [], [(top, b0, l0)]
        while todo:
            v, b, l = todo.pop()
            if own[v] and v != top:
                digits.append("8")
                work.append((v, b, l))
                further.append(number)
                number += 1
                continue
            i, j, k = tree[v]
            digits.append(d[i:j])
            if k == 1:
                h = i + (3 if d[i] == "9" else 2)
                todo.append((v + 1, b, l & ~int(d[h:j][::-1] or "0", 16)))
            elif k == 2:
                x = 2 * int(d[i])
                mid = (b[x] + b[x + 1]) // 2
                todo.append((upper[v], b[:x] + (mid,) + b[x + 1:], l))
                todo.append((v + 1, b[:x + 1] + (mid,) + b[x + 2:], l))
        out.append(("".join(digits), b0, l0, further))
    return out, leaves


def numbers(parts):
    """the six numbers as hexadecimal digits: tree digits, boxes (48 bits a field, the sign in the lowest bit), first digit of each portion, open labels, the portions below, their places"""
    first, below, places, at = [], [], [], 0
    for digits, _, _, further in parts:
        first.append(at)
        at += len(digits)
        places.append(len(below))
        below.append(len(further))
        below += further
    boxes = [2 * x if x >= 0 else -2 * x - 1 for _, box, _, _ in parts for x in box]
    row = ["".join(p[0] for p in parts)[::-1], "".join(["%012x" % x for x in reversed(boxes)]), "".join(["%08x" % x for x in reversed(first)]),
           "".join(["%02x" % p[2] for p in reversed(parts)]), "".join(["%08x" % x for x in reversed(below)]), "".join(["%08x" % x for x in reversed(places)])]
    return [x.lstrip("0") or "0" for x in row]
