"""forms.py: the running text of a module out of its form and its numbers.

A form is a text with marks in double braces:
  name, cell, J        the module; the cell; the last number in the name of the cell
  box, ends            the box as `Box.mk ..`, or with the names of its ten ends
  top                  the number of the tree above the portions or modules below
  n                    how many there are of them
  trees, boxes, checks (certificates) the numbers of the trees of the portions, their boxes in one number, one check for each portion
  imports, parts, all  (the other files) the modules below; for each of them the text `part`; the statement for all of them, put together by halves from the text `leaf`
In `part` and `leaf` [[m]] is the module below, [[i]] its place, [[k]] the number of its portions, and [[all]] the statement for all its portions, from the text `check`."""
ENDS = ("a0", "b0", "a1", "b1", "a2", "b2", "a3", "b3", "a4", "b4")


def all_of(a, n, p, leaf):
    """the statement p for the places a .. a + n - 1, by halves"""
    if n == 1:
        return "(PackW.allR_one %s %d %s)" % (p, a, leaf(a))
    m = n // 2
    return "(PackW.allR_split %s %d %d %d %d %d rfl rfl\n    %s\n    %s)" % (p, a, m, n - m, a + m, n, all_of(a, m, p, leaf), all_of(a + m, n - m, p, leaf))


def box_mk(b):
    return "(Box.mk %s)" % " ".join(["(%d)" % x if x < 0 else "%d" % x for x in b])


def box_ends(b):
    return "{ %s }" % ", ".join(["%s := %d" % x for x in zip(ENDS, b)])


def part_text(f, m, k):
    t = f["part"].replace("[[all]]", all_of(0, k, "Pm_" + m, lambda i: f["check"].replace("[[i]]", str(i)))) if "[[all]]" in f["part"] else f["part"]
    return t.replace("[[m]]", m).replace("[[k]]", str(k))


def parts_text(f, below):
    return "".join([part_text(f, m, k) for m, k in below])


def upper_text(f, below):
    return all_of(0, len(below), f["P"], lambda i: f["leaf"].replace("[[m]]", below[i][0]).replace("[[i]]", str(i)))


def fill(t, pairs):
    for mark, value in pairs:
        t = t.replace("{{" + mark + "}}", value)
    return t
