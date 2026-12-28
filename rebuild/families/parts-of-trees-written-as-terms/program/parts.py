"""parts.py: a file holds some parts of a tree of cuts of a box in six coordinates (or five, or seven). For part number k it has
  T_p<k>   the part as a term: s<a> l r = the box is halved across coordinate a, l the lower half and r the upper one; f n = this box is done by test number n of the table
  c_p<k>   the kernel computes that every test of the part has the wanted answer; behind the term stand the ends of the box, lower and upper end of each coordinate, as whole numbers plus 2^114
In the tables a part is a row of words: a capital letter for a cut (A = coordinate 0, B = 1, ..), a number for a leaf, in the order in which the term is read; the ends stand without 2^114."""
import re

SHIFT = 1 << 114


def term(code):
    """the words of a part -> the term"""
    out, todo = [], 1
    stack = []                                       # how many halves are still to come for each open cut
    for w in code.split(" "):
        if w.isdigit():
            out.append("(BT.f (nat_lit %s))" % w)
            while stack:
                stack[-1] -= 1
                if stack[-1]:
                    out.append(" ")
                    break
                stack.pop()
                out.append(")")
        else:
            out.append("(BT.s%d " % (ord(w) - 65))
            stack.append(2)
    return "".join(out)


def code(t):
    """the term -> its words"""
    return " ".join([chr(65 + int(a)) if a else b for a, b in re.findall(r"BT\.s(\d+) |BT\.f \(nat_lit (\d+)\)", t)])


def leaves(c):
    return sum([w.isdigit() for w in c.split(" ")])


def text(form, name, parts):
    """form: the lines in front, the words of the test, the lines behind; {{name}} and {{leaves}} are filled in. parts: (number, ends, words)"""
    head = form["head"].replace("{{name}}", name).replace("{{leaves}}", str(sum([leaves(c) for _, _, c in parts])))
    rows = ["def T_p%s : BT := %s\ntheorem c_p%s : %s T_p%s%s = true := %s\n" % (k, term(c), k, form["test"], k, "".join([" (nat_lit %d)" % (int(x) + SHIFT) for x in ends.split(" ")]), form["by"]) for k, ends, c in parts]
    return head + "".join(rows) + form["end"].replace("{{name}}", name)
