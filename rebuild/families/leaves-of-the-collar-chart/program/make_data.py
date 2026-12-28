"""make_data.py TEXTS LIST LIBRARY OUT LANES: the way from the finished texts to data/ (it was run once; a reader needs it only to check it).

TEXTS: a folder with the Lean files at their paths; LIST: one line a text, module TAB SHA-256. Every text is held against its SHA-256
before it is packed. OUT/<book>.book.zst and OUT/index.tsv are written; the environment variable AVOID may name a file with a pattern
that the numbers must not show.

The solution at the centre of a box stands in the text times 2^80, rounded: from 2^-27 on that is the number of double precision
itself. Of a smaller number the last binary digits are lost there. Where the computed numbers hang on them, the table holds what has
to be added; when that would be more than MOST numbers, up to twelve lost digits are looked for first. A leaf that does not come out that way
is stored with all its numbers."""
import hashlib
import math
import multiprocessing
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import items
import table

SIZE = 64
TRIES = 3000
MOST = 60
ITEM = re.compile(r"^(noncomputable def P(\d+) : Nat := )(\d+)\n(noncomputable def QL\2 : List CE := \[)(.*)(\])$", re.M)
BOOK = {"XColLeaf": "leaves"}
TERM = re.compile(r"\(\.mul \(\.cst \((-?\d+)\) \((-?\d+)\)\) \(\.mul \(\.sub \(\.var (\d)\) \(\.cst \(-?\d+\) \(0\)\)\) \(\.sub \(\.var (\d)\) ")


def exact(x):
    """a number of double precision times 2^200"""
    m, e = math.frexp(x)
    m, e = int(m * 2 ** 53), e - 53 + 200
    if e < 0 and m % (1 << -e):
        raise ValueError("a number is too small")
    return m << e if e >= 0 else m >> -e


def near(v):
    """the numbers of double precision that are v / 2^80 when rounded, the nearest first"""
    x = v / items.UNIT
    n = 53 - abs(v).bit_length()
    if v == 0 or n <= 0 or n > 12:              # nothing is lost, or too much
        return [x]
    u, out = math.ulp(x), [x]
    for i in range(1, min(1 << (n - 1), TRIES) + 1):
        out += [y for y in (x + i * u, x - i * u) if round(y * items.UNIT) == v]
    return out


def second_change(text):
    """the 108 coefficients of the nine polynomials"""
    w = []
    for part in text.split(", "):
        c = [0] * 12
        for x, y, a, b in TERM.findall(part):
            m = items.PAIRS.index((int(a), int(b)))
            c[2 * m:2 * m + 2] = int(x), int(y)
        w += c
    return w


def shorten(engine, numbers, text):
    """the numbers of a leaf for the table, or None"""
    want = numbers[42:744] + second_change(text)
    if len(want) != 810 or items.polynomials(numbers[:6], want[702:]) != text:
        return None

    def short(centre, form):
        """the 61 numbers, and the corrections behind them"""
        given = numbers[:6] + [exact(x) for x in centre] + numbers[24:42] + numbers[744:] + [form]
        w = engine.computed(given)
        return given + [y for k, (a, b) in enumerate(zip(want, w or [0] * 810)) if a != b for y in (k, a - b)]

    first = [v / items.UNIT for v in numbers[6:24]]
    found = [(short(first, form), first, form) for form in (1, 0)]
    best, centre, form = min(found, key=lambda x: len(x[0]))
    tries = 0
    for j in sorted((j for j in range(18) if 0 < abs(numbers[6 + j]).bit_length() < 53), key=lambda j: -abs(numbers[6 + j])):
        if len(best) <= items.SHORT + 2 * MOST or tries > TRIES:
            break
        for x in near(numbers[6 + j])[1:]:
            other = centre[:j] + [x] + centre[j + 1:]
            s = short(other, form)
            tries += 1
            if len(s) < len(best):
                best, top = s, other
                centre = top
            if len(best) == items.SHORT or tries > TRIES:
                break
    return best if len(best) < items.SHORT + 2 * 300 else None


def encode(job):
    texts, library, name, pairs = job
    engine, out, whole, stored, mended = items.Engine(library), [], [], [], []
    for module, total in pairs:
        raw = open(os.path.join(texts, module.replace(".", "/") + ".lean"), "rb").read()
        if hashlib.sha256(raw).hexdigest() != total:
            raise ValueError("%s is not the text of the list" % module)
        lists = []

        def replace(m):
            numbers = items.numbers_of(int(m.group(3)))
            short = shorten(engine, numbers, m.group(5))
            lists.append(short or numbers)
            mended.append((len(short) - items.SHORT) // 2 if short else 0)
            if short:
                return m.group(1) + table.COMPUTED + "\n" + m.group(4) + table.LIST + m.group(6)
            stored.append(module + " " + m.group(2))
            return m.group(1) + table.STORED + m.group(0)[len(m.group(1)) + len(m.group(3)):]

        out.append((module, ITEM.sub(replace, raw.decode()), lists))
        whole.append(raw.decode())
    data = table.write_block(out, re.compile(open(os.environ["AVOID"], "rb").read().strip()) if "AVOID" in os.environ else None)
    if [t for _, _, t in table.read_block(data, None, engine)] != whole:
        raise ValueError("a block of %s does not come back" % name)
    return name, data, pairs, sum(len(x[2]) for x in out), stored, mended


def main():
    texts, wanted, library, out, lanes = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4], int(sys.argv[5])
    os.makedirs(out, exist_ok=True)
    groups = {}
    for line in sorted(open(wanted)):
        module, total = line.rstrip("\n").split("\t")[:2]
        groups.setdefault(BOOK[module.split(".")[1]], []).append((module, total))
    jobs = [(texts, library, name, g[i:i + SIZE]) for name, g in sorted(groups.items()) for i in range(0, len(g), SIZE)]
    index, at, leaves, explicit, books, corrections = [], {}, 0, [], {}, []
    with multiprocessing.Pool(lanes) as pool:
        for name, data, pairs, n, stored, mended in pool.imap(encode, jobs):
            if name not in books:
                books[name], at[name] = open(os.path.join(out, name + ".book.zst"), "wb"), 0
            books[name].write(data)
            for place, (module, total) in enumerate(pairs):
                index.append("%s\t%s.book.zst\t%d\t%d\t%d\t%s\n" % (module, name, at[name], len(data), place, total))
            at[name] += len(data)
            leaves += n
            explicit += stored
            corrections += [x for x in mended if x]
    for f in books.values():
        f.close()
    with open(os.path.join(out, "index.tsv"), "w") as f:
        f.writelines(sorted(index))
    print("TEXTS %d LEAVES %d WITH CORRECTIONS %d (%d NUMBERS) STORED WHOLE %d BYTES %d" % (len(index), leaves, len(corrections), sum(corrections), len(explicit), sum(at.values())))
    for x in explicit:
        print("stored whole", x)
    print("MAKE_DATA_END")


if __name__ == "__main__":
    main()
