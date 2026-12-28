"""cells.py: the certified cells out of the tables in data/cells: box, root and radii as they stand, centre and inverse from the program cell_numbers (cell_numbers.cpp) plus the stored differences.
cells.idx.xz: one line a file with cells: module, table, offset and length of the block, first cell, number of cells.  A table is a row of blocks, each packed by xz for itself.  A block:
  a line of JSON (chart, n, cd, yd, wd, cells, whole, x), then four lines of bytes in hexadecimal digits:
  one byte a place: the number of low bits of its differences
  the head numbers, 16 bytes each, all first bytes, all second bytes, .. (for each cell: centre 3, half widths 3, radii 2 n, inner radii 2 n, root 2 n)
  the high parts of the differences, one byte each, place by place
  the low bits of the differences, cell by cell
A difference d is stored as 2 |d| - (1 if d < 0), in units of the last place of the computed number (whole = 1: in the unit 2^-64); x lists the numbers that do not fit (cell, place, value)."""
import os, json, lzma, subprocess
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(HERE, '..', 'data', 'cells')
def last(m): k = abs(m).bit_length() - 53; return 1 << k if k > 0 else 1
class Cells:
    def __init__(s, data=DATA, exe=None): s.data, s.exe, s.p, s.keep = data, exe or os.environ.get('CELL_NUMBERS') or os.path.join(HERE, 'cell_numbers'), None, {}; s.index = {}; s.read_index()
    def read_index(s):
        with lzma.open(s.data + '/cells.idx.xz', 'rt', encoding='utf-8') as f:
            for l in f: m, t, a, z, i, k = l.split(); s.index[m] = (t, int(a), int(z), int(i), int(k))
    def ask(s, row):
        if s.p is None: s.p = subprocess.Popen([s.exe, s.data + '/charts.txt'], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
        s.p.stdin.write(' '.join(map(str, row)) + '\n'); s.p.stdin.flush(); return [int(v) for v in s.p.stdout.readline().split()]
    def block(s, t, a, z):
        k = (t, a)
        if k not in s.keep:
            with open('%s/%s' % (s.data, t), 'rb') as f: f.seek(a); b = f.read(z)
            t = lzma.decompress(b).split(b'\n'); hd = json.loads(t[0])
            while len(s.keep) > 3: s.keep.pop(next(iter(s.keep)))
            s.keep[k] = [hd] + [bytes.fromhex(x.decode()) for x in t[1:5]]
        return s.keep[k]
    def cell(s, hd, w, head, high, low, i):
        n, N, P = hd['n'], hd['cells'], hd['places']; f = 6 + 6 * n; A = [int.from_bytes(bytes(head[(q * f + j) * N + i] for q in range(16)), 'little', signed=True) for j in range(f)]; high = high[i::N]; L = sum(w); B = (L + 7) // 8
        bits = format(int.from_bytes(low[B * i:B * i + B], 'little') | 1 << (8 * B), 'b')[::-1]; pc, h, rad, rin, x0 = A[:3], A[3:6], A[6:6 + 2 * n], A[6 + 2 * n:6 + 4 * n], A[6 + 4 * n:]; m = s.ask([hd['chart'], hd['cd'], hd['yd']] + pc + h + x0); assert len(m) == P; v = []; at = 0; whole = hd['whole']
        for j in range(P):
            k = w[j]; z = (high[j] << k) | (int(bits[at:at + k][::-1], 2) if k else 0); at += k; d = -((z + 1) >> 1) if z & 1 else z >> 1; v.append(m[j] + (d if whole else d * last(m[j])))
        for e, j, u in hd['x']:
            if e == i: v[j] = u
        nx, ny = hd['nx'], hd['ny']; o = 2 * n * nx; X = [(v[2 * j * nx:2 * j * nx + nx], v[2 * j * nx + nx:2 * j * nx + 2 * nx]) for j in range(n)]
        Y = [[(v[o + 2 * ny * (n * r + e):o + 2 * ny * (n * r + e) + ny], v[o + 2 * ny * (n * r + e) + ny:o + 2 * ny * (n * r + e + 1)]) for e in range(n)] for r in range(n)]
        return dict(chart=hd['chart'], wd=hd['wd'], cd=hd['cd'], yd=hd['yd'], pc=pc, h=h, rad=rad, rin=rin, X=X, Y=Y)
    def of(s, module):
        """the cells of one file, in the order of the file"""
        if module not in s.index: return []
        t, a, z, i, k = s.index[module]; b = s.block(t, a, z); return [s.cell(*b, i + e) for e in range(k)]
