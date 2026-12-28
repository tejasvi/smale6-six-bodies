#!/usr/bin/env python3
"""Take a certificate text apart into a short frame and bare integer arrays, and put it together again byte for byte.

A packed block is written as   (PTM.Pack.pairs 184 D3PTM.N3B.POS6 N [a, b, ...])      N complex polynomials, real and imaginary part in turn
                        or     (PTM.Pack.rows 184 D3PTM.N3B.POS6 N R [a, b, ...])     R rows of N complex polynomials
Each integer a holds the 84 coefficients of one real polynomial of degree at most 6 in three variables:
    a = e + 2^8 w + 2^16 m + 2^26 * sum_k f_k 2^(w k),   f_k = 2 |v_k| / 2^e + (1 if v_k < 0)
where m is the number of coefficients up to the last one that is not zero, e the common power of two, w the width of a field.
e, w and m follow from the coefficients, so a block is the same thing as its coefficient array.

    split(text) -> frame, blocks        join(frame, blocks) -> text
In the frame the k-th block is the marker  @P<N>@  or  @R<N>,<R>@ ; blocks[k] is a list of lists of 84 integers (order of the packing).
A block that is not in this normal form stays in the frame as it is.
"""
import re
import sys

BLOCK = re.compile(r"\(PTM\.Pack\.(pairs|rows) 184 D3PTM\.N3B\.POS6 (\d+)(?: (\d+))? \[([0-9, ]*)\]\)")
MARK = re.compile(r"@(P)(\d+)@|@(R)(\d+),(\d+)@")
SLOTS = 84


def pack(vals):
    m = 0
    for k, v in enumerate(vals):
        if v:
            m = k + 1
    low = 0
    for v in vals[:m]:
        low |= v if v >= 0 else -v
    e = 0
    if low:
        e = min((low & -low).bit_length() - 1, 255)
    g = [(v if v >= 0 else -v) >> e for v in vals[:m]]
    w = (max(g).bit_length() if g else 0) + 1
    if w >= 256:
        raise ValueError("field too wide")
    f = 0
    for k in range(m - 1, -1, -1):
        f = (f << w) | (g[k] << 1) | (vals[k] < 0)
    return e | (w << 8) | (m << 16) | (f << 26)


def unpack(a):
    e, w, m = a & 255, (a >> 8) & 255, (a >> 16) & 1023
    f = a >> 26
    if m > SLOTS or w == 0:
        return None
    mask = (1 << w) - 1
    out = []
    for _ in range(m):
        x = f & mask
        f >>= w
        v = (x >> 1) << e
        out.append(-v if x & 1 else v)
    if f:
        return None
    return out + [0] * (SLOTS - m)


def split(text):
    if "@" in text and MARK.search(text):
        raise ValueError("marker inside a text")
    parts, blocks, pos = [], [], 0
    for h in BLOCK.finditer(text):
        kind, n, r = h.group(1), int(h.group(2)), h.group(3)
        if (kind == "rows") != (r is not None):
            continue
        body = h.group(4)
        nums = [int(x) for x in body.split(", ")] if body else []
        if len(nums) != 2 * n * (int(r) if r else 1) or not nums:
            continue
        arr = [unpack(a) for a in nums]
        if any(v is None for v in arr) or any(pack(v) != a for v, a in zip(arr, nums)):
            continue
        mark = "@P%d@" % n if kind == "pairs" else "@R%d,%s@" % (n, r)
        if block_text(mark, arr) != h.group(0):
            continue
        parts.append(text[pos:h.start()])
        parts.append(mark)
        blocks.append(arr)
        pos = h.end()
    parts.append(text[pos:])
    return "".join(parts), blocks


def block_text(mark, arr):
    nums = ", ".join(str(pack(v)) for v in arr)
    if mark[1] == "P":
        return "(PTM.Pack.pairs 184 D3PTM.N3B.POS6 %s [%s])" % (mark[2:-1], nums)
    n, r = mark[2:-1].split(",")
    return "(PTM.Pack.rows 184 D3PTM.N3B.POS6 %s %s [%s])" % (n, r, nums)


def join(frame, blocks):
    parts, pos, k = [], 0, 0
    for h in MARK.finditer(frame):
        parts.append(frame[pos:h.start()])
        parts.append(block_text(h.group(0), blocks[k]))
        k += 1
        pos = h.end()
    if k != len(blocks):
        raise ValueError("number of blocks does not fit")
    parts.append(frame[pos:])
    return "".join(parts)


def count(frame):
    """how many packed integers the markers of a frame stand for"""
    n = 0
    for h in MARK.finditer(frame):
        n += 2 * int(h.group(2)) if h.group(1) else 2 * int(h.group(4)) * int(h.group(5))
    return n


def integers(raw):
    """packed integers one behind the other: two bytes length, then the integer, both little endian"""
    out, at = [], 0
    while at < len(raw):
        n = raw[at] | raw[at + 1] << 8
        out.append(int.from_bytes(raw[at + 2:at + 2 + n], "little"))
        at += 2 + n
    return out


def fill(frame, nums):
    """the text of a frame and its packed integers"""
    if len(nums) != count(frame):
        raise ValueError("%d integers for %d places" % (len(nums), count(frame)))
    parts, pos, at = [], 0, 0
    for h in MARK.finditer(frame):
        if h.group(1):
            n, head = 2 * int(h.group(2)), "pairs 184 D3PTM.N3B.POS6 " + h.group(2)
        else:
            n, head = 2 * int(h.group(4)) * int(h.group(5)), "rows 184 D3PTM.N3B.POS6 %s %s" % (h.group(4), h.group(5))
        parts += [frame[pos:h.start()], "(PTM.Pack.", head, " [", ", ".join(map(str, nums[at:at + n])), "])"]
        at += n
        pos = h.end()
    parts.append(frame[pos:])
    return "".join(parts)


if __name__ == "__main__":
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    bad = 0
    for path in sys.argv[1:]:
        with open(path, encoding="utf-8", newline="") as fh:
            t = fh.read()
        fr, bl = split(t)
        ok = join(fr, bl) == t
        bad += not ok
        left = len(re.findall(r"PTM\.Pack\.", fr))
        print("%s\t%s\tbytes %d\tframe %d\tblocks %d\tpolynomials %d\tblocks left in the frame %d" % ("SAME" if ok else "DIFFERENT", path.rsplit("/", 1)[-1], len(t.encode()), len(fr.encode()), len(bl), sum(len(b) for b in bl), left))
    print("WHOLE" if not bad else "NOT WHOLE: %d" % bad)
