"""joins.py: the files that join a tree of boxes. The pieces of the tree and their numbers come out of its first box and its codes (certificates.py). For the piece number k such a file has a theorem ok_c<k>: the statement
about the box of the piece, from its certificate cert_c<k> and the statements about the boxes that are left over: ok_c<n> for a piece of the same tree, hext_<j> for a box that is done elsewhere (these boxes are
numbered in the order in which one meets them when one goes down the tree; the statement about box number j is a hypothesis of every theorem above it)."""
import re

import certificates as C

MARK = re.compile(r"\{\{([^{}]*)\}\}")


def fill(form, values):
    p = MARK.split(form)
    p[1::2] = [values(x) for x in p[1::2]]
    return "".join(p)


def places(code):
    """what the leaves of a small tree say, in order: x = a piece of this tree, y = done elsewhere"""
    out, at = [], 0
    while at < len(code):
        d = code[at]
        if d in "xy":
            out.append(d)
        at += 2 + int(code[at + 1], 16) if d in "57" else 3 + int(code[at + 1], 16) + 16 * int(code[at + 2], 16) if d in "9r" else 1
    return out


class Tree:
    names = None                                       # the names of the pieces, where these are not their numbers

    def __init__(self, name, roots, codes, module_of):
        """roots: number of a piece -> its box and mask, for the pieces that no other one leaves over; module_of: number of a piece -> number of the file with its certificate"""
        self.name, self.module_of = name, module_of
        self.box = roots[0][0] if 0 in roots else None
        left, at = [k for k in range(len(codes)) if k not in roots], 0
        self.kids, self.mask, outer = [], [], []
        for k, (box, mask, code, over, _) in enumerate(C.pieces(roots, codes)):
            row = []
            for b, a, here in over:
                if here:
                    row.append((left[at], None))
                    at += 1
                else:
                    row.append((None, len(outer)))
                    outer.append((b, a))
            self.kids.append(row)
            self.mask.append(mask)
        self.outer, self.first, self.last = [], {}, {}
        if outer:                                      # the boxes that are done elsewhere, in the order down the tree; first, last: which of them lie below a piece
            number, todo = {}, [(k, 0) for k in sorted(roots, reverse=True)]
            while todo:
                k, i = todo.pop()
                if i == 0:
                    self.first[k] = len(self.outer)
                if i == len(self.kids[k]):
                    self.last[k] = len(self.outer)
                    continue
                todo.append((k, i + 1))
                n, j = self.kids[k][i]
                if n is None:
                    number[j] = len(self.outer)
                    self.outer.append(outer[j])
                else:
                    todo.append((n, 0))
            self.kids = [[(n, None if j is None else number[j]) for n, j in row] for row in self.kids]

    def pieces_of(self, tops, stops):
        """all pieces below the pieces tops, down to the pieces stops (without these)"""
        out, todo, stop = [], list(tops), set(stops)
        while todo:
            k = todo.pop()
            out.append(k)
            todo += [n for n, _ in self.kids[k] if n is not None and n not in stop]
        out.sort(reverse=True)
        return out

    def binders(self, form, a, b):
        return "".join([fill(form, lambda x: str(j) if x == "j" else str(self.outer[j][1])) for j in range(a, b)])

    def text(self, form, tops, stops, head, ranges=None):
        """form: running text (start, end, theorem without boxes left over, with one, with more; the hypothesis for a box done elsewhere; word in front of a box);
        ranges: the pieces as (from, down to), where a file holds a stretch of the list and not whole subtrees"""
        ks = [k for a, b in ranges for k in range(a, b - 1, -1)] if ranges else self.pieces_of(tops, stops)
        all_outer, call = len(self.outer), (lambda n: self.names[n]) if self.names else str

        def outside(x):
            if x == "tree":
                return self.name
            if x == "certificates":
                return "".join(["import %s_%d\n" % (self.name, i) for i in sorted({self.module_of[k] for k in ks})])
            if x == "certificates by word":
                return "".join(["import %s_%s\n" % (self.name, i) for i in sorted({str(self.module_of[k]) for k in ks})])
            if x == "boxes":
                return "".join(["def xbox_%d : Box := (%s %s)\n" % (j, form["word"], " ".join([C.lit(v) for v in b])) for j, (b, _) in enumerate(self.outer)])
            if x == "all binders":
                return self.binders(form["binder"], 0, all_outer)
            if x == "all outer":
                return "".join([" hext_%d" % j for j in range(all_outer)])
            raise KeyError(x)

        out = [head, fill(form["start"], outside)]
        for k in ks:
            row = self.kids[k]

            def inside(x):
                if x == "k":
                    return call(k)
                if x == "mask":
                    return str(self.mask[k])
                if x == "cases":
                    return " | ".join(["rfl"] * len(row))
                if x.startswith("lines"):              # the word behind ok_c<n>, one line for each box
                    return "".join(["    · exact hext_%d\n" % j if n is None else "    · exact ok_c%s%s\n" % (call(n), self.words(x[5:], n)) for n, j in row])
                if x.startswith("list"):
                    return ", ".join(["ok_c%s%s" % (call(n), x[4:]) for n, _ in row])
                if x == "binders":
                    return self.binders(form["binder"], self.first[k], self.last[k]) if self.outer else ""
                return outside(x)

            out.append(fill(form["theorem"][min(len(row), 2)], inside))
        out.append(fill(form["end"], outside))
        return "".join(out)

    def words(self, w, n):
        """+ at the end: the hypotheses of that piece follow; * at the end: all hypotheses"""
        if w[-1:] == "+":
            return w[:-1] + ("".join([" hext_%d" % j for j in range(self.first[n], self.last[n])]) if self.outer else "")
        return w[:-1] + "".join([" hext_%d" % j for j in range(len(self.outer))]) if w[-1:] == "*" else w


def window_tree(name, box, codes, files):
    """the tree of cases of one window: it begins with a box that the tree above leaves over, all 24 labels open; files: numbers of pieces in its certificate files"""
    module_of = {}
    for i, n in enumerate(files):
        for _ in range(n):
            module_of[len(module_of)] = i
    return Tree(name, {0: (tuple(box), 16777215)}, codes, module_of)


def pack(head, imports, windows):
    """a file that holds certificates and joining theorems of some windows one after the other. windows: (tree of the window, its codes, numbers of pieces in its certificate files, number of the window's
    lines, running text of the certificates, running text of the theorems)"""
    out = [head + imports + "\n"]
    for x, codes, files, lines, cert, join in windows:
        c = {k: (v.replace("\x07", str(lines)) if isinstance(v, str) else v) for k, v in cert.items()}
        j = {k: v.replace("\x07", str(lines)) if isinstance(v, str) else [w.replace("\x07", str(lines)) for w in v] for k, v in join.items()}
        rows, at = list(C.pieces({0: (x.box, x.mask[0])}, codes)), 0
        for i, n in enumerate(files):
            out.append("-- %s_%d\n" % (x.name, i) + C.file_text(x.name, i, list(range(at, at + n)), rows[at:at + n], c, lambda *_: "").strip("\n") + "\n")
            at += n
        out.append("-- %sGlue\n" % x.name + x.text(j, [0], [], "").strip("\n") + "\n")
    return "".join(out)


def closing(name, form, lines, head):
    """from the windows to the statement about the box of the whole tree. lines: for each box that the tree leaves over the number of its window's lines"""
    rows = "".join([form["window"].replace("\x01", str(j)).replace("\x07", str(w)) for j, w in enumerate(lines)])
    call = " ".join([form["call"].replace("\x01", str(j)) for j in range(len(lines))])
    return head + form["text"].replace("\x02", rows).replace("\x03", call).replace("\x04", name)
