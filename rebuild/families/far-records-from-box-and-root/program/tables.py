"""tables.py: the block files of the folder. A block holds some hundred texts, sorted by name:
data/skeletons/<block>.tar.zst  the texts with a mark at every number of a record
data/records/<block>.xz         five lines: JSON (names, kinds, widths, last digits), then hexadecimal, number by number and byte by byte over all records of the block: the 14 doubles of the root, the 14 radii, and for the forms with a
                                rectangle the 14 numbers ell and the 14 differences of the half-widths (0, -1, 1, -2, 2 .. as 0, 1, 2, 3, 4 ..)
data/index.tsv                  block, first name, number of texts, number of records"""
import os, json, lzma, struct
zig = lambda x: 2 * x if x >= 0 else -2 * x - 1
zag = lambda x: x >> 1 if not x & 1 else -((x + 1) >> 1)


def planes(rows, w):
    """rows of equal length of bytes strings of w bytes a number: number by number, byte by byte"""
    if not rows: return b''
    return b''.join(bytes(r[c] for r in rows) for c in range(len(rows[0])))


def pack(names, kinds, roots, radii, ell, dh, last):
    """names: texts; kinds: one string a text, one letter a record (0 / 1 the kind of the matrix routines, capital form letter before it only in the skeleton); roots: 112 bytes a record; radii, ell, dh: lists of 14 whole numbers a record (ell and dh only of the records with a rectangle); last: {number of the record: [place, difference, ..]}"""
    size = lambda q: max(1, (max((max(r) for r in q), default=0).bit_length() + 7) // 8)
    d = [[zig(x) for x in r] for r in dh]; w = [size(radii), size(ell), size(d)]; b = lambda q, k: planes([b''.join(x.to_bytes(k, 'little') for x in r) for r in q], k)
    h = json.dumps({'texts': names, 'kinds': kinds, 'width': w, 'rectangles': len(ell), 'last': last}, separators=(',', ':')).encode() + b'\n'
    return lzma.compress(h + b''.join(x.hex().encode() + b'\n' for x in (planes(roots, 8), b(radii, w[0]), b(ell, w[1]), b(d, w[2]))), preset=9 | lzma.PRESET_EXTREME)


class Block:
    """the records of a block, read back; record(i) for the i-th record with j = its number among the records with a rectangle, None without"""
    def __init__(self, path):
        with lzma.open(path, 'rt', encoding='ascii') as f: h = json.loads(f.readline()); q = [bytes.fromhex(f.readline()) for _ in range(4)]
        self.names, self.kinds, self.last = h['texts'], h['kinds'], h['last']; self.n = sum(map(len, self.kinds)); self.m = h['rectangles']; self.at = []
        for b, k, n in zip(q, [8] + h['width'], (self.n, self.n, self.m, self.m)): assert len(b) == 14 * k * n, path; self.at.append((memoryview(b), k, n))

    def _row(self, t, i):
        b, k, n = self.at[t]; b = bytes(b[i::n]); return [b[k * a:k * a + k] for a in range(14)]

    def record(self, i, j):
        """(root, radii, ell, differences of the half-widths, list of last digits)"""
        I = lambda q: [int.from_bytes(x, 'little') for x in q]; l = self.last.get(str(i), ())
        return struct.unpack('<14d', b''.join(self._row(0, i))), I(self._row(1, i)), I(self._row(2, j)) if j is not None else [0] * 14, [zag(x) for x in I(self._row(3, j))] if j is not None else [0] * 14, list(zip(l[::2], l[1::2]))
