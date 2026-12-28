"""boxes.py: a Lean text taken apart into its frame and its small boxes, and put together again.

A small box stands in a text in one of two ways: packed into one whole number (0x..), or written out as a record `{ x2c := .. }`.
split(text) gives the frame (MARK in the place of every small box) and the list of their whole numbers; join() is the inverse."""
import math
import re
from bisect import bisect

import leaf_cell
import leaf_chart
import leaf_kite
import leaf_pair
import leaf_swap
import leaf_wall

SC = 1 << 80
MARK = "\x01"
PACKED = re.compile(r"0x[0-9a-f]{400,}")
RECORD = re.compile(r"\{ x2c := .*?killKind := \d+ \}", re.S)
INT = re.compile(r"(?<![A-Za-z_0-9.])-?\d+")
CHECK = re.compile(r"\n(?:theorem c0|theorem t\d+_ok) : (leafOkK\w*) ((?:\(-1\) |1 )+)(\d+) \(nthD")
WORDS = (("leafOkKM", (612,)), ("leafOkK", (521, 550)), ("tileOk", (455,)), ("fpcOk", (219,)))     # how many whole numbers a packed box holds, by the test of its file


def fields(N, counts):
    """the whole numbers of a packed box: N = w + sum of zig(f_i) 2^(8 + w i), zig(n) = 2 n for n >= 0 and -2 n - 1 for n < 0"""
    w, r = N & 255, N >> 8
    n = -(-r.bit_length() // w)
    nf = next((c for c in counts if c >= n), None)
    if nf is None:
        return None
    b, m, out = r.to_bytes(w * nf // 8 + 24, "little"), (1 << w) - 1, []
    for i in range(nf):
        k = w * i
        v = (int.from_bytes(b[k >> 3:(k >> 3) + (w >> 3) + 2], "little") >> (k & 7)) & m
        out.append(v >> 1 if not v & 1 else -((v + 1) >> 1))
    return out


def number(f):
    """the inverse of fields()"""
    z = [2 * v if v >= 0 else -2 * v - 1 for v in f]
    w = max(1, max(z).bit_length())
    N = 0
    for v in reversed(z):
        N = N << w | v
    return N << 8 | w


def split(text):
    """(frame, [numbers of a box, ..], way, skeleton, signs) ; way = packed / record / None when there is nothing that can be taken out"""
    c = CHECK.search(text)
    signs = tuple(int(x.strip("()")) for x in c.group(2).split()) if c else ()
    H = PACKED.findall(text)
    if H:
        T, counts = [], next((c for w, c in WORDS if w in text), ())
        for h in H:
            N = int(h, 16)
            f = fields(N, counts)
            if f is None or number(f) != N or "0x%x" % N != h:
                return text, [], None, "", signs
            T.append(f)
        if MARK in text or len({len(f) for f in T}) > 2:
            return text, [], None, "", signs
        return PACKED.sub(MARK, text), T, "packed", "", signs
    R = RECORD.findall(text)
    if not R:
        return text, [], None, "", signs
    S = {INT.sub("#", r) for r in R}
    T = [[int(v) for v in INT.findall(r)] for r in R]
    if len(S) != 1 or any(len(f) != 455 for f in T) or MARK in text or "#" in R[0]:
        return text, [], None, "", signs
    return RECORD.sub(MARK, text), T, "record", S.pop(), signs


def signs(frame, first):
    """the signs of the explicit zero for every small box of a frame. A text may hold several lists of boxes, each followed by its tests; the test names them."""
    if not first:
        return [first] * frame.count(MARK)
    tests = [(c.start(), [int(x.strip("()")) for x in c.group(2).split()]) for c in CHECK.finditer(frame)]
    places, out = [p for p, _ in tests], []
    for m in re.finditer(MARK, frame):
        k = bisect(places, m.start())
        out.append(tests[k][1] if k < len(tests) else first)
    return out


def join(frame, T, way, skeleton):
    if way is None:
        return frame
    if way == "packed":
        P = ["0x%x" % number(f) for f in T]
    else:
        K = skeleton.split("#")
        P = ["".join(k + str(v) for k, v in zip(K, f)) + K[-1] for f in T]
    F = frame.split(MARK)
    assert len(F) == len(P) + 1
    return "".join(a + b for a, b in zip(F, P)) + F[-1]


def made(count, signs, chart, zm, box, kind, rcert, rtube, scales, loops):
    """All whole numbers of a small box out of what the table keeps of it.
    count: how many there are; signs: those of the explicit zero of a pair tube; chart: name of the chart or ''; zm: the zero at the centre (seven complex numbers);
    box: centre and half width in x2 and in x3; kind = (number of the test, 1 for a CROSS leaf, place of the explicit zero); the radii and scales. Whole numbers are
    scaled by 2^80. loops: how the numbers were first computed: a, d in double precision by a library with or without inner loops for AVX-512 (see steps.py);
    h with many digits (see leaf_wall.py)."""
    if loops == "h":
        return leaf_wall.leaf(zm, box, rcert, rtube, scales, kind[0])
    sky = loops == "a"
    if count == 455 and chart:
        return leaf_chart.leaf(chart, zm, box, rcert, rtube, scales, kind[0], sky)
    if count == 455:
        return leaf_cell.leaf(zm, box, rcert, rtube, scales, kind[0], sky)
    if count == 612:
        return leaf_swap.leaf(zm, signs, box, kind[2], rcert, rtube, scales, sky)
    if len(signs) == 3:
        return leaf_kite.leaf(zm, signs, box, kind[2], rcert, rtube, scales, sky)
    return leaf_pair.leaf(zm, signs, box, 2 if kind[1] else kind[2], rcert, rtube, scales, sky)


def sizes(z, chart):
    """the seven scales that most boxes have: the size of each part of the zero, at least 1/10 (in a chart 1/1000). z: fourteen real numbers"""
    return [max(math.hypot(z[2 * j], z[2 * j + 1]), 1e-3 if chart else 0.1) for j in range(7)]
