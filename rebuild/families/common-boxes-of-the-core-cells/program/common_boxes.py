"""The files G<k>: tests of common boxes. Everything in them follows from the numbers of the Data texts of the same package
and from one choice: which records and groups belong to a box. `data/` keeps this choice alone.

A package P1CG.<name> has records e<n> (one chart, eight rectangles), groups y<n>, the lists RS (records) and YY (groups with
their curve) and common boxes g<i>. A file G<k> holds eight boxes; for each box
    I<i>   its members, (0, place in RS) or (1, place in YY), in the order of the tree
    D<i>   for every member the two enclosures that the test compares, packed into one integer
    S<i>   the tree of cuts, by which few pairs of members are left to compare
    ok<i>  the test itself (Lean calculates it), pm<i> a second one in packages of the other order

A block of `data/common-boxes.book.zst` (one package) is a line of JSON and byte strings behind it:
    package   its name
    files     the numbers k, in this order
    heads     the texts that stand before the first box, with \\x02 in the place of the name of the file; head: which one each file has
    first     for every file the number of its first box, boxes: how many it has
    streams   the lengths of the strings: flags (one byte a box: curve + 4 (second test) + 8 (order given)), counts, removed, added, last
A box is stored by its difference from the box before it: places taken out of the sorted list of members (code = 2 place + kind),
codes put in; `last` holds the members in the chart T, which stand at the end of I<i> in the order given.
"""
import json
import re

import boxes as B

CHART = {".A": "A", ".B": "B", ".C": "C", ".D1": "D1", ".D2": "D2"}
OPEN_ = re.compile(r"^def I\d+ : ", re.M)
BOX = re.compile(r"def I(\d+) : List \(ℕ × ℕ\) := \[([^\]]*)\]\ndef D\1 : List ℕ := \[[^\]]*\]\ndef S\1 : ST := [^\n]*\n"
                 r"theorem ok\1 : grid2 (\d) g\1 RS YY I\1 D\1 \d+ S\1 = true := by decide \+kernel\n(theorem pm\1 : pmL g\1 = true := by decide \+kernel\n)?\n")
PAIR = re.compile(r"\((\d+), (\d+)\)")


def numbers(s):
    return [int(x) for x in re.findall(r"-?\d+", s)]


def heap(s):
    """the list that stands as a tree: first its first entry, then the trees of the odd and of the even places"""
    words, p = re.findall(r"\(\.node|\)|\.nil|\(\w+, \d+\)|[ey]\w+", s), 0
    out, todo = {}, [(0, 1)]
    while todo:
        place, step = todo.pop()
        w = words[p]
        p += 1
        while w == ")":
            w = words[p]
            p += 1
        if w == ".nil":
            continue
        if w != "(.node":
            raise ValueError("no tree")
        out[place] = words[p]
        p += 1
        todo.append((place + 2 * step, 2 * step))
        todo.append((place + step, 2 * step))
    return [out[i] for i in range(len(out))]


class Package:
    """the numbers of one package, out of its Data texts"""

    def __init__(self, name, texts):
        t = "\n".join(texts)
        self.name, rec, grp = name, {}, {}
        for m in re.finditer(r"^def e(\d+) : ERec := recP (\.\w+|\(\.\w+ \w+\)) (\d+)$", t, re.M):
            k = m[2].strip("()").split()
            c = CHART[k[0]] + ("" if len(k) == 1 else "+" if k[1] == "true" else "-")
            v = B.unpack(int(m[3]))
            rec["e" + m[1]] = (c, [(v[j] - v[j + 2], v[j] + v[j + 2], v[j + 1] - v[j + 3], v[j + 1] + v[j + 3]) for j in range(6, len(v), 4)])
        for m in re.finditer(r"^def (y\w+) : GR := ⟨(\.\w+|\(\.\w+ \.?\w+\)|\(\.old \(\.\w+ \w+\)\)), ⟨(⟨[^⟩]*⟩), ([^,]*), ([^⟩]*)⟩, \[([^\]]*)\]", t, re.M):
            k = m[2].replace("(", "").replace(")", "").replace(".old", "").split()
            n = numbers(m[6])
            grp[m[1]] = (k[0][1:] + ("" if len(k) == 1 else "+" if k[1] == "true" else "-"), [tuple(n[j:j + 4]) for j in range(0, len(n), 4)])
        rs = heap(re.search(r"^def RS : TR ERec := (.*)$", t, re.M)[1])
        yy = [x if x[0] != "(" else x[1:-1].split(", ")[0] for x in heap(re.search(r"^def YY : TR \(GR × ℕ\) := (.*)$", t, re.M)[1])]
        self.kind = ([rec[x] for x in rs], [grp[x] for x in yy])
        self.box = {int(m[1]): tuple(numbers(m[2])[:4]) for m in re.finditer(r"^def g(\d+) : PB := (.*)$", t, re.M)}

    def one(self, i, curve, second, members, last, given=False):
        """the lines of box i; members: codes 2 place + kind, last: those of chart T"""
        q = B.powers(self.box[i])
        allm = list(members) + list(last)
        R = [self.kind[c & 1][c >> 1] for c in allm]
        E = [B.ef(q, r[0], r[1]) for r in R]
        n = len(members)
        order, tree = B.tree(range(n), E)
        order = list(order) + list(range(n, len(allm)))
        return "def I%d : List (ℕ × ℕ) := [%s]\ndef D%d : List ℕ := [%s]\ndef S%d : ST := %s\n" % (
            i, ", ".join("(%d, %d)" % (allm[j] & 1, allm[j] >> 1) for j in order), i, ", ".join(str(B.pack(E[j][0] + E[j][1])) for j in order), i, B.tS(tree)) + \
            "theorem ok%d : grid2 %d g%d RS YY I%d D%d %d S%d = true := by decide +kernel\n" % (i, curve, i, i, i, n, i) + \
            ("theorem pm%d : pmL g%d = true := by decide +kernel\n" % (i, i) if second else "") + "\n"

    def text(self, k, head, entries):
        """the text of the file G<k>; entries: (i, curve, second, members, last, given)"""
        s = head.replace("\x02", "G%d" % k) + "".join(self.one(*e) for e in entries)
        q = "P1CG." + self.name
        return s + "end\n\nend %s\n\n" % q + "".join("#print axioms %s.ok%d\n" % (q, e[0]) for e in entries)

    def read(self, k, text):
        """the opposite of `text`: (head, entries), or None if the text does not come out again"""
        a = OPEN_.search(text)
        if not a:
            return None
        entries, at = [], a.start()
        head = text[:at].replace(".G%d:" % k, ".\x02:")
        while True:
            m = BOX.match(text, at)
            if not m:
                break
            codes = [2 * int(y) + int(x) for x, y in PAIR.findall(m[2])]
            T = [self.kind[c & 1][c >> 1][0] == "T" for c in codes]
            n = T.index(True) if True in T else len(T)
            if not all(T[n:]):
                return None
            entries.append((int(m[1]), int(m[3]), 1 if m[4] else 0, codes[:n], codes[n:], True))
            at = m.end()
        best = [e[:3] + (sorted(e[3]),) + e[4:5] + (False,) for e in entries]
        if self.text(k, head, best) == text:
            return head, best
        out = []
        for e, b in zip(entries, best):
            out.append(b if self.one(*b) == self.one(*e) else e)
        return (head, out) if self.text(k, head, out) == text else None


def put(out, v):
    while v > 127:
        out.append(v & 127 | 128)
        v >>= 7
    out.append(v)


def get(raw, p):
    v = s = 0
    while True:
        b = raw[p]
        p += 1
        v |= (b & 127) << s
        s += 7
        if b < 128:
            return v, p


def write_block(name, files):
    """files: [(k, head, entries)] -> the bytes of the block before packing"""
    heads, head, first, many = [], [], [], []
    S = [bytearray() for _ in range(5)]
    flags, counts, removed, added, last = S
    before = []
    for k, h, entries in files:
        if h not in heads:
            heads.append(h)
        head.append(heads.index(h))
        first.append(entries[0][0])
        many.append(len(entries))
        for j, (i, curve, second, members, T, given) in enumerate(entries):
            if i != entries[0][0] + j:
                raise ValueError("boxes not in a row")
            flags.append(curve + 4 * second + 8 * given)
            if given:
                put(counts, len(members))
                for c in members:
                    put(added, c)
            else:
                new = set(members)
                old = set(before)
                if len(new) != len(members):
                    raise ValueError("a member twice")
                gone = [p for p, c in enumerate(before) if c not in new]
                come = [c for c in members if c not in old]
                put(counts, len(gone))
                put(counts, len(come))
                a = 0
                for p in gone:
                    put(removed, p - a)
                    a = p
                a = 0
                for c in come:
                    put(added, c - a)
                    a = c
                before = members
            put(counts, len(T))
            for c in T:
                put(last, c)
    top = {"package": name, "files": [f[0] for f in files], "heads": heads, "head": head, "first": first, "boxes": many, "streams": [len(x) for x in S]}
    return json.dumps(top, separators=(",", ":"), ensure_ascii=False).encode() + b"\n" + b"".join(bytes(x) for x in S)


def read_block(raw, wanted=None):
    """the bytes of the block -> (name, [(k, head, entries)]) for the wanted files (None = all)"""
    cut = raw.index(b"\n") + 1
    top = json.loads(raw[:cut])
    S, a = [], cut
    for n in top["streams"]:
        S.append(raw[a:a + n])
        a += n
    flags, counts, removed, added, last = S
    f = c = r = d = l = 0
    before, out = [], []
    for k, h, i0, n in zip(top["files"], top["head"], top["first"], top["boxes"]):
        entries = []
        for i in range(i0, i0 + n):
            x = flags[f]
            f += 1
            if x & 8:
                m, c = get(counts, c)
                members = []
                for _ in range(m):
                    v, d = get(added, d)
                    members.append(v)
            else:
                m, c = get(counts, c)
                e, c = get(counts, c)
                gone, p = set(), 0
                for _ in range(m):
                    v, r = get(removed, r)
                    p += v
                    gone.add(p)
                come, p = [], 0
                for _ in range(e):
                    v, d = get(added, d)
                    p += v
                    come.append(p)
                members = sorted([y for j, y in enumerate(before) if j not in gone] + come) if m or e else before
                before = members
            m, c = get(counts, c)
            T = []
            for _ in range(m):
                v, l = get(last, l)
                T.append(v)
            entries.append((i, x & 3, x >> 2 & 1, members, T, bool(x & 8)))
        if wanted is None or k in wanted:
            out.append((k, top["heads"][h], entries))
    return top["package"], out
