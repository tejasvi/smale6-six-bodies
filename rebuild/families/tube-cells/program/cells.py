"""cells.py: writes the Lean texts of the certified cells of package PK2 (the files that hold numbers).

  python3 cells.py MODULE OUT           writes OUT/<path of the module>.lean
  python3 cells.py --list FILE OUT      the same for every module named in FILE, one a line
  python3 cells.py --sums FILE          writes nothing: module TAB SHA-256 of its text, for the modules of FILE

A cell is a box of three real parameters with N complex unknowns.  Its certificate consists of polynomials in the three
parameters (the centre of every unknown), an approximate inverse of the matrix of derivatives (polynomials too) and radii,
all as whole numbers in units of 2^-64.  Centre and inverse are the least-squares fit, in double precision, to the
solution of the N equations of the chart at (DC+3)^3 nodes of the box.  program/fit_numbers.cpp computes this fit again from
the box and a rounded solution, with the same result on every processor.  The numbers of the texts were computed by an
older program whose last digits depended on the processor; the tables hold the differences, in units of the last place of
a double.  A text is a row of fixed pieces with gaps for names and numbers.

Tables (folder data beside program):
  pieces.jsonl.xz      number and text of every piece
  modules-*.xz         one line a module: name, pieces (number, and the cell of which the piece speaks, or -1), words for the
                       gaps, charts, number form, exceptions, cells (short and full names) and the place of each: block,
                       number in the block
  places.tsv.xz        file, begin and length of every block of modules-*.xz (with its first module) and of cells-*.xz
  cells-*.xz          blocks of cells, each an xz stream (layout: see Block)
  programs.txt.xz      the equations of the charts as straight-line programs; matrices_<k>_<DC>_<DY>.txt.xz: nodes and fit
                       matrices, as three kinds of processors (a, b, c) had computed them
Python 3 with its standard library and a C++ compiler (g++, or the one named in the variable CXX) are needed."""
import bisect
import hashlib
import json
import lzma
import os
import re
import shutil
import subprocess
import sys

if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), 'data')
WORK = os.environ.get('CELLS_WORK', os.path.join(os.path.dirname(HERE), 'work'))
DEGREE = {(d + 1) * (d + 2) * (d + 3) // 6: d for d in range(1, 13)}
BIG = 10 ** 18


def unpacked(name):
    """data/<name>.xz unpacked in the working folder; its path"""
    p = os.path.join(WORK, name)
    if not os.path.exists(p):
        os.makedirs(WORK, exist_ok=True)
        q = '%s.%d' % (p, os.getpid())
        with lzma.open(os.path.join(DATA, name + '.xz')) as f, open(q, 'wb') as o:
            for b in iter(lambda: f.read(1 << 22), b''):
                o.write(b)
        os.replace(q, p)
    return p


class Fit:
    """the program that computes centre and inverse, one process for each kind of matrices and each pair of degrees"""
    running = {}

    def __init__(self, kind, dc, dy):
        exe = os.path.join(WORK, 'fit_numbers')
        if not os.path.exists(exe):
            os.makedirs(WORK, exist_ok=True)
            tmp = '%s.%d' % (exe, os.getpid())
            compiler = os.environ.get('CXX') or next((c for c in ('g++', 'c++', 'clang++') if shutil.which(c)), None)
            if compiler is None:
                raise SystemExit('a C++ compiler is needed: g++, or the one named in the variable CXX')
            call = [compiler, '-O3', '-std=c++17', '-ffp-contract=off', '-o', tmp, os.path.join(HERE, 'fit_numbers.cpp')]
            if subprocess.run(call + ['-march=native'], stderr=subprocess.DEVNULL).returncode:      # only the speed depends on it
                subprocess.run(call, check=True)
            os.replace(tmp, exe)
        self.p = subprocess.Popen([exe, unpacked('programs.txt'), unpacked('matrices_%s_%d_%d.txt' % (kind, dc, dy))], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)

    @classmethod
    def ask(cls, kind, dc, dy, chart, steps, values):
        if (kind, dc, dy) not in cls.running:
            cls.running[(kind, dc, dy)] = cls(kind, dc, dy)
        p = cls.running[(kind, dc, dy)].p
        p.stdin.write(' '.join([chart if steps == 4 else '%s@%d' % (chart, steps)] + [float(v).hex() for v in values]) + '\n')
        p.stdin.flush()
        line = p.stdout.readline()
        if line.startswith('BAD') or not line:
            raise SystemExit('fit_numbers: %s %s' % (chart, line.strip()))
        return [int(v) for v in line.split()]


def eight(b, n):
    """n bytes out of their form in the tables, bytes of seven bits with the highest bit set: first the low seven bits of
    every byte, then the highest bits, seven to a byte, the first one lowest"""
    out, top = bytearray(n), b[n:]
    for i in range(7):
        low = b[i:n:7].translate(LOW)
        out[i::7] = (int.from_bytes(low, 'little') | int.from_bytes(top[:len(low)].translate(HIGH[i]), 'little')).to_bytes(len(low), 'little')
    return bytes(out)


LOW = bytes(x & 127 for x in range(256))
HIGH = [bytes(128 * (x >> i & 1) for x in range(256)) for i in range(7)]


class Block:
    """An unpacked block: one line of JSON (n cells, N unknowns, n6 and nY monomials of centre and inverse, p byte planes, list
    of cells), then the whole numbers of all cells (16 bytes each, two's complement, lowest byte first; byte plane by byte
    plane: byte b of number j of cell i stands at (16 j + b) n + i), then the differences (difference j of cell i in p planes
    of n P bytes, the lowest first, at j n + i; stored is 2 d for d >= 0 and -2 d - 1 for d < 0).  Everything behind the first
    line is written in bytes of seven bits (see eight)."""

    def __init__(self, raw):
        k = raw.index(b'\n')
        h = json.loads(raw[:k])
        self.n, self.N, self.n6, self.nY, self.p = n, N, n6, nY, p = h['n'], h['N'], h['n6'], h['nY'], h['p']
        self.F, self.P = 6 + 6 * N, 2 * N * n6 + 2 * N * N * nY
        size = n * (self.F * 16 + p * self.P)
        if len(raw) - k - 1 != size + (size + 6) // 7:
            raise SystemExit('block of the wrong size')
        self.raw, self.W, self.D = eight(raw[k + 1:], size), 0, n * self.F * 16
        self.head = h['c']

    def cell(self, i):
        _, chart, steps, kind, extra = self.head[i]
        raw, n, m = self.raw, self.n, self.n * self.P
        w = raw[self.W + i:self.D:n]
        whole = [int.from_bytes(w[16 * j:16 * j + 16], 'little', signed=True) for j in range(self.F)]
        z = [0] * self.P
        for q in range(self.p - 1, -1, -1):
            z = [a << 8 | b for a, b in zip(z, raw[self.D + q * m + i:self.D + (q + 1) * m:n])]
        d = [(a >> 1) if not a & 1 else -((a + 1) >> 1) for a in z]
        return dict(chart=chart, steps=steps, kind=kind, extra=extra, N=self.N, n6=self.n6, nY=self.nY, whole=whole, d=d)


def last_place(v):
    k = abs(v).bit_length() - 53
    return k if k > 0 else 0


def packed(digits, width):
    """whole numbers as fields of 96 (or 128) bits of one number, lowest first; a field is 2 |v|, plus 1 for a negative v"""
    return int.from_bytes(b''.join((2 * abs(v) + (v < 0)).to_bytes(width // 8, 'little') for v in digits), 'little')


def numbers(c):
    """the numbers of a cell, by the names of the definitions in the text"""
    N, n6, nY, w, x = c['N'], c['n6'], c['nY'], c['whole'], c['extra']
    box, root, rad, rin = w[:6], w[6:6 + 2 * N], w[6 + 2 * N:6 + 4 * N], w[6 + 4 * N:]
    s = x.get('sh', 44)
    v = Fit.ask(c['kind'], DEGREE[n6], DEGREE[nY], c['chart'], c['steps'], [a * 2.0 ** -64 for a in box] + [a * 2.0 ** (s - 64) for a in root])
    v = [a + (b << last_place(a)) for a, b in zip(v, c['d'])]
    for j, u in x.get('e', []):
        v[j] = int(u)
    k, width = 2 * N * n6, x.get('wd', 96)
    r = {'radN': rad, 'cenSt': [packed(v[i:i + n6], width) for i in range(0, k, n6)], 'ySt': [packed(v[i:i + nY], width) for i in range(k, len(v), nY)]}
    r['pcs'] = [int(a) for a in x['pcs']] if 'pcs' in x else [a for i in range(3) for a in [0, 0, 0, box[i]] + [int(j == i) for j in range(3)] + [box[3 + i]]]
    if 'norin' not in x:
        r['rinN'] = rin
    return r


class Tables:
    def __init__(self):
        self.piece = {}
        with lzma.open(os.path.join(DATA, 'pieces.jsonl.xz'), 'rt', encoding='utf-8') as f:
            for line in f:
                k, t = json.loads(line)
                self.piece[k] = t
        self.first, self.where, self.blocks = [], [], []
        with lzma.open(os.path.join(DATA, 'places.tsv.xz'), 'rt', encoding='utf-8') as f:
            for line in f:
                a = line.rstrip('\n').split('\t')
                if a[0] == 'M':
                    self.first.append(a[1])
                    self.where.append((a[2], int(a[3]), int(a[4])))
                else:
                    self.blocks.append((a[2], int(a[3]), int(a[4])))
        self.lines, self.cells = {}, {}

    def module(self, name):
        i = bisect.bisect_right(self.first, name) - 1
        if i < 0:
            raise SystemExit('%s is not a file of this folder' % name)
        if i not in self.lines:
            f, at, n = self.where[i]
            with open(os.path.join(DATA, f), 'rb') as h:
                h.seek(at)
                got = {a[0]: a for a in map(json.loads, lzma.decompress(h.read(n)).decode().split('\n')[:-1])}
            if len(self.lines) > 60:
                self.lines.pop(next(iter(self.lines)))
            self.lines[i] = got
        if name not in self.lines[i]:
            raise SystemExit('%s is not a file of this folder' % name)
        return self.lines[i][name]

    def in_order(self, names):
        """the modules in the order of the blocks that hold their cells: a long list is written faster so"""
        for k in range(0, len(names), 20000):
            yield from (m for _, m in sorted((self.module(m)[8], m) for m in names[k:k + 20000]))

    def cell(self, block, i):
        if block not in self.cells:
            f, at, n = self.blocks[block]
            if not os.path.exists(os.path.join(DATA, f)):
                raise SystemExit('data/%s is missing: it is one of the large tables named in DATA.tsv' % f)
            with open(os.path.join(DATA, f), 'rb') as h:
                h.seek(at)
                b = Block(lzma.decompress(h.read(n)))
            if len(self.cells) > 3:
                self.cells.pop(next(iter(self.cells)))
            self.cells[block] = b
        return self.cells[block].cell(i)


def written(v, hexadecimal):
    a = abs(v)
    return ('-' if v < 0 else '') + ('nat_lit 0x%x' % a if hexadecimal else '%d' % a)


def text(T, name):
    _, row, words, charts, hx, exceptions, short, cells, places = T.module(name)
    base = name.split('.', 1)[1] if '.' in name else name
    words, exceptions = iter(words), {i: {a: b for a, b in e} for i, e in exceptions}
    t = ''.join(T.piece[k].replace('\x07', '\x04%d\x04' % i) if i >= 0 else T.piece[k] for k, i in row)
    num = {c: numbers(T.cell(b, i)) for c, (b, i) in zip(cells, places)}
    # the lists of numbers stand in the text in the order of their definitions
    fields = iter([(c, k) for c, k in order(t, short, name, base, cells)])
    out, p, now, left = [], 0, None, 0
    nr = -1
    for q in re.finditer('\x01|\x02|\x03|\x05|\x04\\d+\x04|\x06\\d+\x06', t):
        g = q.group(0)
        out.append(t[p:q.start()])
        p = q.end()
        if g == '\x01':
            while not left:
                c, k = next(fields)
                now, at, nr = num[c][k], 0, nr + 1
                left = len(now)
            v, e = now[at], exceptions.get(nr, {}).get(at)
            out.append(written(v, e == 1 if e is not None else bool(hx) and abs(v) >= BIG))
            at, left = at + 1, left - 1
        elif g == '\x02':
            out.append(name)
        elif g == '\x03':
            out.append(base)
        elif g == '\x05':
            out.append(next(words))
        elif g[0] == '\x04':
            out.append(short[int(g[1:-1])])
        else:
            out.append(charts[int(g[1:-1])])
    return ''.join(out) + t[p:]


def order(t, short, name, base, cells):
    """(cell, definition) for every list of numbers, in the order of the text"""
    stack, now = [], None
    for q in re.finditer('^(namespace|end|section|noncomputable section)(?: ([^ \n]+))?[ \t]*$|^[^\n]*?def (radN|rinN|pcs|cenSt|ySt)\\b[^\n]*?:=\\s*\\[', t, re.M):
        if q.group(3):
            if now in cells:
                yield now, q.group(3)
        elif q.group(1) == 'end':
            if stack:
                stack.pop()
        else:
            s = re.sub('\x04(\\d+)\x04', lambda g: short[int(g.group(1))], (q.group(2) or '').replace('\x03', base).replace('\x02', name))
            stack.append(s if q.group(1) == 'namespace' else '')
            if q.group(1) == 'namespace':
                now = '.'.join(x for x in stack if x)


def main():
    a = sys.argv[1:]
    if len(a) == 2 and a[0] == '--sums':
        T = Tables()
        for m in T.in_order(open(a[1]).read().split()):
            print('%s\t%s' % (m, hashlib.sha256(text(T, m).encode()).hexdigest()), flush=True)
    elif (len(a) == 2 and a[0][:2] != '--') or (len(a) == 3 and a[0] == '--list'):
        T = Tables()
        for m in ([a[0]] if len(a) == 2 else T.in_order(open(a[1]).read().split())):
            p = os.path.join(a[-1], m.replace('.', '/') + '.lean')
            s = text(T, m)
            os.makedirs(os.path.dirname(p), exist_ok=True)
            with open(p, 'w', encoding='utf-8', newline='\n') as f:
                f.write(s)
    else:
        raise SystemExit(__doc__)


if __name__ == '__main__':
    main()
