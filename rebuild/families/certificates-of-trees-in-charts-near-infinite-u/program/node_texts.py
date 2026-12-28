"""node_texts.py: the Lean texts of the certificates M: a box, a top tree of cuts, and a tree for each of the parts into which the top tree cuts the box.

  M .._m<n>     the box, the top tree, the trees of its parts, the boxes of the parts in one long whole number, and one kernel check for each part
  ..G, ..Pil    from the checks of some M to the statement about each box, and from these to the statement about a larger box that a small tree cuts into them

The running text of the files stands in data/forms.xz; {{..}} marks the places that are filled here.
"""
import re

MARK = re.compile(r"\{\{([^{}]*)\}\}")
CERT = "Smale6AllMasses.CaseIpB2.NSO2.Cert."
ENDS = ("a0", "b0", "a1", "b1", "a2", "b2", "a3", "b3", "a4", "b4")
BIAS = 1 << 43         # an end of a box is stored as itself plus this number, in eleven hexadecimal digits


def fill(form, values):
    p = MARK.split(form)
    p[1::2] = [values[k] for k in p[1::2]]
    return "".join(p)


def signed(x):
    return str(x) if x >= 0 else "(%d)" % x


def packed(digits):
    """the digits of a tree as a number, the first one lowest"""
    return "0x" + (digits[::-1].lstrip("0") or "0")


def parts(box, digits):
    """the boxes at the digits 8 of a tree, in the order of the digits (see cut_trees.py: 0 .. 4 halve the box, 5 and 9 are masks, 7 is a mark)"""
    out, todo, i = [], [tuple(box)], 0
    while todo:
        b = todo.pop()
        while True:
            c = digits[i]
            if c == "5":
                i += 2 + int(digits[i + 1], 16)
            elif c == "9":
                i += 3 + int(digits[i + 1], 16) + 16 * int(digits[i + 2], 16)
            else:
                break
        if c in "01234":
            i += 1
            x = 2 * int(c)
            m = (b[x] + b[x + 1]) // 2
            todo.append(b[:x] + (m,) + b[x + 1:])
            todo.append(b[:x + 1] + (m,) + b[x + 2:])
        elif c == "7":
            i += 2 + int(digits[i + 1], 16)
        else:
            i += 1
            if c == "8":
                out.append(b)
    return out


def certificate(form, name, box, top, trees):
    b = parts(box, top)
    n = len(trees)
    return fill(form, {"name": name, "box": " ".join([signed(x) for x in box]), "top": packed(top), "n": str(n), "trees": ",\n  ".join(["nat_lit " + packed(t) for t in trees]),
                       "boxes": "0x" + ("".join(["%011x" % (x + BIAS) for y in reversed(b) for x in reversed(y)]).lstrip("0") or "0"), "lines": "".join(["kcheck ch%d : okAt %d\n" % (k, k) for k in range(n)])})


def halved(p, a, n, one):
    """the statements number a to a + n - 1 put together half by half"""
    if n == 1:
        return "(PackW.allR_one %s %d %s)" % (p, a, one(a))
    m = n // 2
    return "(PackW.allR_split %s %d %d %d %d %d rfl rfl\n    %s\n    %s)" % (p, a, m, n - m, a + m, n, halved(p, a, m, one), halved(p, a + m, n - m, one))


def block(form, name, n):
    """the statement about the box of one M out of its n checks"""
    return fill(form, {"name": name, "n": str(n), "halved": halved("Pm_" + name, 0, n, lambda k: "(leaf_%s %d %s%s.ch%d)" % (name, k, CERT, name, k))})


def joined(form, part, one, name, units, box, top):
    """units: (M, number of its checks); part: running text for each M; one: running text of the step from one M to its place in the larger box; box, top: that box and the small tree"""
    n = len(units)
    p = "PU" if name.endswith("G") else "PT"
    return fill(form, {"name": name, "imports": "".join(["import %s\n" % m for m, _ in units]), "count": str(n), "blocks": "\n\n".join([block(part, m, k) for m, k in units]), "box": " ".join([signed(x) for x in box]),
                       "ends": ", ".join(["%s := %d" % (e, x) for e, x in zip(ENDS, box)]), "top": packed(top), "halved": halved(p, 0, n, lambda k: fill(one, {"k": str(k), "name": units[k][0]}))})
