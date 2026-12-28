"""write_text.py LIBRARY OUT MODULE ..: the Lean text of each MODULE, written to OUT/<its path>.lean; LIBRARY = newton.c as a shared library.

A text is stored as its frame (everything but the long lists of numbers) and one line for each list. The lists are computed:
  T r2 r3                         the tube around the root of the whole box, carried to a part of the box; r2, r3 its radii
  R r2 r3 dy                      the part's own tube around the root, dy = degree of the inverse
  C<chart> n e1..e10 r1..r5 dy    the tube around solution n of the box; powers of two of the equations and unknowns (+ 60), radii, degree
  = ..                            the numbers themselves
A letter behind R or C<chart> names the way from the start to the part (WAYS), a + a finer grid. Marks in the frame: \\x01 a line C, \\x02 a line T or R.
data/texts.tsv: module, file, place and length of the frame, first line, number of lines, box, x or m (m: numbers below 10^9 in decimal digits),
first 8 digits of the SHA-256 of the text; a text that comes out otherwise is named, and the program ends with code 3.
data/boxes.tsv: name, kind, six numbers over 2^60 (middle and half width of s, A, Tau), start point and (u2, u3) there, first start, number of starts.
data/starts.txt: a line for a solution (x, y, h12, h13, h23) at the start point of its box, ten double numbers as 16 hexadecimal digits each."""
import hashlib
import os
import re
import struct
import subprocess
import sys
from fractions import Fraction as Fr

import tubes as tb

DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data')
# kind of a box: form of the root equations for the tube of the whole box, form for its parts, steps to the middle of the box (0 = none), to a part
KINDS = dict(part=('A', 'A', 0, 24), carried=('A', 'A', 24, 24), partB=('B', 'A', 0, 24), whole=('B', 'B', 0, 0), fine=('B', 'B', None, None))
WAYS = dict(a=(384, 384), b=(0, 384), c=(1536, 1536), d=(384, 1536), e=(1536, 384), f=(0, 1536), g=(24, 24), h=(0, 24))
_files = {}


def unzip(name, place=0, length=None):
    """the file data/<name>.zst (the last ones stay in memory), or only a piece of it"""
    command = ['zstd', '-dcq', '--long=27', os.path.join(DATA, name + '.zst')]
    if length is not None:
        with subprocess.Popen(command, stdout=subprocess.PIPE) as p:
            while place:
                place -= len(p.stdout.read(min(place, 1 << 22)))
            piece = p.stdout.read(length)
            p.kill()
        return piece
    if name not in _files:
        while len(_files) > 4:
            _files.pop(next(iter(_files)))
        _files[name] = subprocess.run(command, check=True, stdout=subprocess.PIPE).stdout
    return _files[name]


class Parent:
    """a box with its start solutions"""

    def __init__(self, row):
        self.name, kind, six, start, first, n = row
        self.kind, self.six, self.point = kind, tuple(map(int, six.split(','))), [float.fromhex(v) for v in start.split(',')]
        lines = unzip('starts.txt')[161 * int(first):161 * (int(first) + int(n))].decode().split()
        z = [struct.unpack('>10d', bytes.fromhex(v)) for v in lines]
        s, A, Tau, a, b, c, d = self.point
        self.box, self.start = tb.Box(self.six), (complex(a, b), complex(c, d), [[complex(v[i], v[i + 1]) for i in range(0, 10, 2)] for v in z])
        self.at = (s, A, Tau)
        if KINDS[kind][2]:
            self.start, self.at = tb.move('A', self.start, self.at, self.box.centre, KINDS[kind][2]), self.box.centre
        self.root, self.parts = None, {}

    def carried_root(self, six):
        if self.root is None:
            self.root = tb.root_tube(self.box, KINDS[self.kind][0], self.start[:2], 2)[0]
        par = self.six
        p, h = [Fr(six[i] - par[i], par[i + 1]) for i in (0, 2, 4)], [Fr(six[i + 1], par[i + 1]) for i in (0, 2, 4)]
        k = max(v.denominator.bit_length() - 1 for v in p + h)
        cn, hn = ([int(v * 2 ** k) for v in w] for w in (p, h))
        return [tb.packed(tb.carried(q, cn, hn, k)) for c in self.root for q in c]

    def part(self, six, way, N):
        """the part of the box and all solutions in its middle"""
        if (six, way, N) not in self.parts:
            if len(self.parts) > 2:
                self.parts.pop(next(iter(self.parts)))
            box, chart = tb.Box(six, N), KINDS[self.kind][1]
            n1, n2 = WAYS[way] if way else (0, KINDS[self.kind][3])
            s, at = self.start, self.at
            if n1:
                s, at = tb.move(chart, s, at, self.box.centre, n1), self.box.centre
            self.parts[six, way, N] = box, tb.move(chart, s, at, box.centre, n2) if n2 else s
        return self.parts[six, way, N]

    def numbers(self, six, line):
        """the list of numbers of one line"""
        f = line.split(' ')
        v, chart = list(map(int, f[1:])), KINDS[self.kind][1]
        if f[0][0] == 'T':
            return self.carried_root(six) + v
        way = f[0].strip('RC+')[-1:] if self.kind == 'fine' else ''
        if f[0][0] == 'R':
            box, s = self.part(six, way, 16)
            cen, Y = tb.root_tube(box, chart, s[:2], v[2])
            return [tb.packed(p) for c in cen for p in c] + v[:2] + [tb.packed(p) for c in Y for p in c]
        n, e, rad, dy = v[0], v[1:11], v[11:16], v[16]
        N, deg = (32, 10) if f[0].endswith('+') else (16, 6)
        box, s = self.part(six, way, N)
        r, c = tuple(x - 60 for x in e[:5]), tuple(x - 60 for x in e[5:])
        cen, Y = tb.tube(box, chart, f[0][1], s, s[2][n], r, c, deg, dy)
        out = e + [tb.packed(p) for q in cen for p in q] + rad + [tb.packed(p) for q in Y for p in q]
        return out + [x for q, a in zip(cen, rad) for x in tb.disc(q[0], q[1], a)] if f[0][1] == 'h' else out


def text(row, boxes):
    _, name, place, length, first, n, box, form, _ = row
    frame = unzip('frames/' + name, int(place), int(length)).decode()
    if int(n) == 0:
        return frame
    lines = iter(unzip('lists/' + name + '.tsv').decode().split('\n')[int(first):int(first) + int(n)])
    parent, out, last, six = Parent(boxes[int(box)].split('\t')), [], 0, None
    for m in re.finditer('def b[cx] : List Int := \\[([^\\]]*)\\]|[\x01\x02]', frame):
        if m[1] is not None:
            six = tuple(int(v.strip(' ()')) for v in m[1].split(','))
        else:
            line = next(lines)
            v = [] if line[0] == '=' else parent.numbers(six, line)
            out += [frame[last:m.start()], ', '.join('%d' % x if form == 'm' and x < 10 ** 9 else '0x%x' % x for x in v) or line[2:]]
            last = m.end()
    return ''.join(out) + frame[last:]


def main():
    tb.load(os.path.abspath(sys.argv[1]))
    want, rows = set(sys.argv[3:]), {}
    for line in unzip('texts.tsv').decode().split('\n'):
        if line.split('\t', 1)[0] in want:
            rows[line.split('\t', 1)[0]] = line.split('\t')
    boxes, other = unzip('boxes.tsv').decode().split('\n'), 0
    for module in sys.argv[3:]:
        if module not in rows:
            raise SystemExit('no module of this folder: ' + module)
        path = os.path.join(sys.argv[2], *module.split('.')) + '.lean'
        os.makedirs(os.path.dirname(path), exist_ok=True)
        out = text(rows[module], boxes).encode()
        with open(path, 'wb') as f:
            f.write(out)
        if hashlib.sha256(out).hexdigest()[:8] != rows[module][8]:
            print('other digits than in the published text:', module, file=sys.stderr)
            other = 3
    sys.exit(other)


if __name__ == '__main__':
    main()
