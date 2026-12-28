"""The numbers of a text that follow from others by whole-number arithmetic: the polynomials of a halved box, and the
outputs of the straight-line program at a leaf.

A word is a natural number that holds the coefficients of a polynomial, WD binary digits each (96 or 192), lowest first,
every one as 2 |a| or 2 |a| + 1 for a < 0.
"""
import json
import math
import os

from poly import Algebra, Kit, Model

M6 = [(d - i, i - j, j) for d in range(7) for i in range(d + 1) for j in range(i + 1)]


def by_degree(k):
    return [(d - i, i - j, j) for d in range(k + 1) for i in range(d + 1) for j in range(i + 1)]


def by_variable(k):
    return [(a, b, c) for a in range(k + 1) for b in range(k + 1 - a) for c in range(k + 1 - a - b)]


def word(a, wd):
    raw = bytearray()
    size = wd // 8
    for x in a:
        raw += (2 * x if x >= 0 else 1 - 2 * x).to_bytes(size, "little")
    return int.from_bytes(raw, "little")


def unword(v, n, wd):
    size = wd // 8
    raw = v.to_bytes(max(n * size, (v.bit_length() + 7) // 8), "little")
    out = []
    for i in range(0, n * size, size):
        f = int.from_bytes(raw[i:i + size], "little")
        out.append(-(f >> 1) if f & 1 else f >> 1)
    return out


def read_back(a, wd):
    """the coefficients as the kernel reads them out of their word: one that is longer than its place runs into the next"""
    if all(2 * abs(x) + 1 >> wd == 0 for x in a):
        return a
    return unword(sum((2 * x if x >= 0 else 1 - 2 * x) << (wd * i) for i, x in enumerate(a)), len(a), wd)


# ------------------------------------------------------------------ halving

TABLE = {}


def table(axis, upper):
    if (axis, upper) not in TABLE:
        sign, rows = 1 if upper else -1, []
        for s in M6:
            rows.append([(k, math.comb(t[axis], s[axis]) * sign ** (t[axis] - s[axis]) * 2 ** (6 - t[axis]))
                         for k, t in enumerate(M6) if t[axis] >= s[axis] and all(t[j] == s[j] for j in range(3) if j != axis)])
        TABLE[axis, upper] = rows
    return TABLE[axis, upper]


def half_box(box, axis, upper):
    box = list(box)
    c, h = box[axis]
    box[axis] = ((2 * c + (h if upper else -h)) >> 1, h >> 1)
    return box


def half(words, axis, upper):
    """the 11 pairs of polynomials (coefficient lists) on one half of the box, rounded to whole numbers"""
    rows = table(axis, upper)
    return [tuple([(sum(m * p[k] for k, m in r) + 32) >> 6 for r in rows] for p in pair) for pair in words]


# ------------------------------------------------------------------ the straight-line programs at a leaf

PROGRAMS, KITS = {}, {}


def program(name):
    if not PROGRAMS:
        with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "straight_line.json")) as f:
            PROGRAMS.update(json.load(f))
    return PROGRAMS[name]


def kit(k, w):
    if (k, w) not in KITS:
        KITS[k, w] = Kit(k, w)
    return KITS[k, w]


def run(name, k, w, wd, order, inputs, radii, inverses, square=None, square_radius=0, out_order=None):
    """inputs, inverses: lists of lists of word pairs (one pair, or two for c_0 + c_1 z); radii: their outer errors.
    Returns the output words (lists of one or two pairs) and their radii."""
    K = kit(k, w)
    n = len(order)
    out_order = out_order or order
    at = {t: j for j, t in enumerate(order)}

    def model(pairs, r, bits):
        return Model([tuple(K.from_digits(unword(v, n, bits), order) for v in p) for p in pairs], r)

    A = Algebra(K, None if square is None else model([square], square_radius, 96))
    env = [model(p, r, 96) for p, r in zip(inputs, radii)]
    inv = iter(inverses)
    reg = []
    P = program(name)
    for t in P["ins"]:
        o = t[0]
        if o == "mul":
            v = A.mul(reg[t[1]], reg[t[2]])
        elif o == "add":
            v = A.add(reg[t[1]], reg[t[2]])
        elif o == "sub":
            v = A.add(reg[t[1]], A.neg(reg[t[2]]))
        elif o == "kmul":
            v = A.kmul(reg[t[1]], t[2], t[3])
        elif o == "neg":
            v = A.neg(reg[t[1]])
        elif o == "cst":
            v = Model([(K.constant(t[1] << 64), K.constant(t[2] << 64))], 0)
        elif o == "var":
            v = env[t[1]]
        else:                                   # a divisor: the stored polynomial with its stored radius
            pairs, r = next(inv)
            v = model(pairs, r, wd)
        reg.append(v)
    words, rad, sums = [], [], []
    for i in P["outs"]:
        g = reg[i]
        many = 1 if square is None else 2
        pairs = [[read_back(K.digits(x, order), wd) for x in z] for z in g.c[:many]]
        pairs += [[[0] * n, [0] * n]] * (many - len(pairs))
        back = Model([tuple(K.from_digits(x, order) for x in d) for d in pairs], 0)
        e = A.add(g, A.neg(back))
        rad.append(A.size(e) + e.r)
        words.append([tuple(word([x[at[t]] for t in out_order], wd) for x in d) for d in pairs])
        sums.append(sum(abs(x) for x in pairs[-1][0]) + sum(abs(x) for x in pairs[-1][1]))
    return words, rad, sums
