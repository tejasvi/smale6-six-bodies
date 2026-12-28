"""make_data.py TEXTS LIST OUT: how the trees of data/ were read out of the finished modules X.

TEXTS: folder with the files X.lean; LIST: their names; OUT: gets a line for each tree: name, leaves a portion at most, portions a check, number of files with checks, open labels, box, digits.
The portions are put together again to one tree, cut_trees.py cuts it once more, and the six numbers have to come out as they stand in the module.
"""
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cut_trees

NAMES = ("tslab", "bslab", "oslab", "aslab", "kslab", "koslab")


def read_numbers(text):
    """the six numbers as rows of digits; a number written in parts x_c0, x_c1, .. is put together"""
    row = []
    for x in NAMES:
        parts = re.findall(r"^(?:noncomputable )?def %s_c\d+ : Nat := 0x([0-9a-f]+)$" % x, text, re.M)
        row.append("".join(reversed(parts)) if parts else re.search(r"^(?:noncomputable )?def %s : Nat := 0x([0-9a-f]+)$" % x, text, re.M).group(1))
    return [x.lstrip("0") or "0" for x in row]


def fields(digits, width):
    """the fields of a number, the lowest first"""
    digits = digits.rjust((len(digits) + width - 1) // width * width, "0")
    return [int(digits[e - width:e], 16) for e in range(len(digits), 0, -width)]


def whole(tree, first, below, places, n):
    """the digits of the whole tree: the portions put into each other"""
    d, out = tree[::-1], []

    def at(row, i):
        return row[i] if i < len(row) else 0

    stack = [[0, at(first, 0), 1, 0]]          # portion, place in the digits, trees still to come, portions below used up
    while stack:
        top = stack[-1]
        if not top[2]:
            stack.pop()
            continue
        i = top[1]
        c = d[i] if i < len(d) else "0"
        if c == "8":
            place = at(places, top[0])
            k = at(below, place + 1 + top[3])
            top[1], top[2], top[3] = i + 1, top[2] - 1, top[3] + 1
            stack.append([k, at(first, k), 1, 0])
            continue
        digit = lambda q: int(d[q], 16) if q < len(d) else 0
        length = 1 if c in "012346" else 3 + digit(i + 1) + 16 * digit(i + 2) if c == "9" else 2 + digit(i + 1)
        out.append(d[i:i + length].ljust(length, "0"))
        top[1] = i + length
        top[2] += 1 if c in "01234" else -1 if c in "67" else 0
    return "".join(out)


def main():
    texts, names, out = sys.argv[1:4]
    with open(out, "w") as o:
        for name in open(names).read().split():
            t = open(os.path.join(texts, name + ".lean"), encoding="utf-8").read()
            six = read_numbers(t)
            n = int(re.search(r"^(?:noncomputable )?def NCH : Nat := (\d+)$", t, re.M).group(1))
            most, step = re.search(r"\((?:at most|leaf cap) (\d+)(?: leaves each)?\), \d+ (?:checks|ranges) of (\d+)", t).groups()
            files = re.search(r" are in \S+ \.\. " + re.escape(name) + r"K(\d+)$", t, re.M)
            digits = whole(six[0], fields(six[2], 8), fields(six[4], 8), fields(six[5], 8), n)
            f = (fields(six[1], 12) + [0] * 10)[:10]
            box = [x // 2 if x % 2 == 0 else -(x + 1) // 2 for x in f]
            labels = int(six[3][-2:], 16)
            parts, _ = cut_trees.portions(digits, box, labels, int(most))
            if len(parts) != n or cut_trees.numbers(parts) != six:
                raise SystemExit("other numbers: " + name)
            o.write("%s\t%s\t%s\t%d\t%d\t%s\t%s\n" % (name, most, step, int(files.group(1)) + 1 if files else 0, labels, " ".join(map(str, box)), digits))


if __name__ == "__main__":
    main()
