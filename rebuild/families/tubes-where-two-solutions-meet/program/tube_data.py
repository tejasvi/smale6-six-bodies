"""tube_data.py: reads the table of one tube, data/<tube>.xz.

First a line with the length of the header, the header (JSON), then columns of whole numbers.  A column holds the numbers as 2n or
-2n-1 in digits of 7 bits: all lowest digits, then all second digits and so on.  Every byte of a column has its highest bit set, so that
no word can stand there by accident.
  x w y h kind    the leaves: left edge, width, lower edge, height in units of <unit>, from the corner of the tube's box; 1 = fold leaf
  r0 .. r13       the first solution at the centre of each pair leaf.  Real numbers (0 2 4 5 8 9 12): differences of the bit patterns of the
                  doubles from leaf to leaf; small parts (1 3 13) and what the parts of mirror images (6 7 10 11) lack to the exact mirror
                  image: whole numbers in units of 2^-80.  The second solution has a closed form and needs no numbers
  wt wc wv        weights that are not the plain ones: tile (difference to the one before), code (four values for each of the seven
                  unknowns), the numbers themselves for code 3 as bit patterns
  ct cf cd        corrections: tile (difference), field, difference; numbers that depend on digits of the solution below 2^-80
"""
import json
import lzma
import os
import struct
from array import array

SC = 1 << 80
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MAIN = (0, 2, 4, 5, 8, 9, 12)
SMALL = (1, 3, 13)
TWIN = ((6, 4, 1), (7, 5, -1), (10, 8, 1), (11, 9, -1))          # field, the field it mirrors, sign
MASK = (1 << 64) - 1


LOW = bytes(i & 127 for i in range(256))


def column(buf, n, width):
    t = 0
    for k in range(width):
        b = bytearray(8 * n)
        b[::8] = buf[k * n:(k + 1) * n].translate(LOW)
        t |= int.from_bytes(b, "little") << 7 * k
    a = array("Q")
    a.frombytes(t.to_bytes(8 * n, "little"))
    if struct.pack("=H", 1) != b"\x01\x00":
        a.byteswap()
    return [z >> 1 if not z & 1 else -(z >> 1) - 1 for z in a]


def number(pattern):
    """the double with these 64 bits as a whole number in units of 2^-80"""
    return int(struct.unpack("<d", struct.pack("<Q", pattern & MASK))[0] * SC)


def sums(c):
    s = 0
    out = []
    for v in c:
        s += v
        out.append(s)
    return out


class Table:
    def __init__(self, tube, folder=None):
        with lzma.open(os.path.join(folder or os.path.join(HERE, "data"), tube + ".xz")) as f:
            raw = f.read()
        i = raw.index(b"\n")
        n = int(raw[:i])
        self.meta = m = json.loads(raw[i + 1:i + 1 + n])
        p = i + 1 + n
        self.raw = {}
        for name, count, width in m["columns"]:
            self.raw[name] = (raw[p:p + count * width], count, width)
            p += count * width
        if p != len(raw):
            raise ValueError("table is damaged: " + tube)

    def c(self, name):
        return column(*self.raw[name])

    def leaves(self):
        u, bx = self.meta["unit"], self.meta["box"]
        return [(bx[0] + a * u, bx[0] + (a + w) * u, bx[2] + b * u, bx[2] + (b + h) * u, "F" if k else "R")
                for a, w, b, h, k in zip(*(self.c(q) for q in ("x", "w", "y", "h", "kind")))]

    def roots(self):
        """the first solution of every pair leaf: 14 whole numbers each"""
        if not self.raw["r0"][1]:
            return []
        r = [None] * 14
        for j in MAIN:
            r[j] = [number(v) for v in sums(self.c("r%d" % j))]
        for j in SMALL:
            r[j] = self.c("r%d" % j)
        for j, i, s in TWIN:
            r[j] = [s * a + b for a, b in zip(r[i], self.c("r%d" % j))]
        return list(zip(*r))

    def weights(self):
        """tile -> seven entries for cert_numbers.tile"""
        out = {}
        v = iter(self.c("wv"))
        for t, code in zip(sums(self.c("wt")), self.c("wc")):
            w = [code >> 2 * i & 3 for i in range(7)]
            out[t] = [number(next(v)) if k == 3 else k for k in w]
        return out

    def corrections(self):
        """tile -> pairs of field and difference"""
        out = {}
        for t, f, d in zip(sums(self.c("ct")), self.c("cf"), self.c("cd")):
            out.setdefault(t, []).append((f, d))
        for t, f, d in self.meta["large"]:             # differences that do not fit into 64 bits
            out.setdefault(t, []).append((f, int(d)))
        return out
