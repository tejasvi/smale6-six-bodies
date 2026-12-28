"""The coded trees.  A tree is one whole number, read from its lowest end.  A node is a tag and what belongs to it:
0 outside the disk, 1 outside the region, 2 cut (axis, two trees), 3 geometry (one tree), 4 three branches (start value, three trees), 5 step in a branch
(start value, one tree), 6 leaf for all three branches (start value, three kinds), 7 leaf in a branch (start value, kind), 8 leaf at a small cube root
(radius, kind).  One of the kinds comes with four whole numbers.  A start value is an approximate cube root z and y about 1 / (3 z^2).
Four layouts are in use, those of the readers in Lean:
  Bits (CaseIpB2SliceNatV3): tag 4 bits, axis 2, kind 3; a whole number is 6 bits for its length, then the number with its sign in the lowest bit; z stands as
      the difference to the start value above, y as one bit whether it differs from the expected value, and if so the two differences;
  Mixed (G4HCZ.MixNatV1): as Bits, with one bit in front of every kind that says which of two programs the leaf belongs to;
  Bytes (CaseIpB2SliceCkBase): everything in groups of 7 bits with one bit for "more follows"; z and y stand as they are.
  Terms: no number at all, the tree is written out as a Lean term, `(STree.split 0 (STree.leafBr (..) (..) (..) (..) SKill.lu) ..)`.
In the tables only tags, axes, kinds and whole numbers are kept; the start values are computed (whole_numbers.py)."""
import whole_numbers as W

CACHE = 5000


class Chart:
    """Q3 of one chart at the middle of a box; the steps without the complex parameter are kept"""
    def __init__(self, program):
        self.program, self.kept = [(op, tuple(a)) for op, a in program], {}

    def q3(self, b):
        k = ((b[0] + b[1]) // 2, (b[2] + b[3]) // 2)
        if k not in self.kept:
            if len(self.kept) > CACHE:
                self.kept.clear()
            self.kept[k] = W.run(self.program, k[0], k[1], None)
        return W.run(self.program, k[0], k[1], ((b[4] + b[5]) // 2, (b[6] + b[7]) // 2), self.kept[k])[-1]


def cut(b, axis):
    m = (b[2 * axis] + b[2 * axis + 1]) // 2
    left, right = list(b), list(b)
    left[2 * axis + 1] = m
    right[2 * axis] = m
    return left, right


def below(tag, chart, b, z, y):
    """start values of the trees below a node with the start value z, y"""
    r = W.cube_root(chart.q3(b), z, y)
    return [r] if tag == 5 else [r, W.mul(W.W3, r), W.mul((W.W3[0], -W.W3[1]), r)]


def start(tag, chart, b, above):
    """start value of a node: at its own box (tags 4, 6), or the root found above"""
    if tag in (4, 6):
        return W.principal_root(chart.q3(b))
    if above is None:
        return (0, 0), (0, 0)
    return above, W.inverse_of_square(above)


def with_sign(x):
    return 2 * x if x >= 0 else -2 * x - 1


def without_sign(z):
    return z // 2 if z % 2 == 0 else -((z + 1) // 2)


class Bits:
    numbered = (5,)
    kind_bits = 3

    def put(self, value, width):
        self.n |= value << self.p
        self.p += width

    def get(self, width):
        v = (self.n >> self.p) & ((1 << width) - 1)
        self.p += width
        return v

    def put_tag(self, t):
        self.put(t, 4)

    def put_axis(self, a):
        self.put(a, 2)

    def put_kind(self, k):
        self.put(k, self.kind_bits)

    def put_number(self, x):
        z = with_sign(x)
        k = z.bit_length()
        self.put(k | z << 6, 6 + k)

    put_radius = put_number

    def put_start(self, z, y, context):
        self.put_number(z[0] - context[0])
        self.put_number(z[1] - context[1])
        e = W.inverse_expected(z)
        self.put(int(y != e), 1)
        if y != e:
            self.put_number(y[0] - e[0])
            self.put_number(y[1] - e[1])

    def get_tag(self):
        return self.get(4)

    def get_axis(self):
        return self.get(2)

    def get_kind(self):
        return self.get(self.kind_bits)

    def get_number(self):
        return without_sign(self.get(self.get(6)))

    get_radius = get_number

    def get_start(self, context):
        x = self.get_number()
        z = (context[0] + x, context[1] + self.get_number())
        y = W.inverse_expected(z)
        if self.get(1):
            x = self.get_number()
            y = (y[0] + x, y[1] + self.get_number())
        return z, y


class Bytes:
    numbered = (4,)

    def put_tag(self, v):
        while v > 127:
            self.n |= (v & 127 | 128) << self.p
            self.p += 8
            v >>= 7
        self.n |= v << self.p
        self.p += 8

    put_axis = put_kind = put_radius = put_tag

    def put_number(self, x):
        self.put_tag(with_sign(x))

    def put_start(self, z, y, context):
        for x in z + y:
            self.put_number(x)

    def get_tag(self):
        v = k = 0
        while True:
            b = (self.n >> self.p) & 255
            self.p += 8
            v |= (b & 127) << k
            k += 7
            if b < 128:
                return v

    get_axis = get_kind = get_radius = get_tag

    def get_number(self):
        return without_sign(self.get_tag())

    def get_start(self, context):
        z = self.get_number(), self.get_number()
        return z, (self.get_number(), self.get_number())


class Writer:
    """tags, axes, kinds and numbers -> whole number"""
    def __init__(self, tags, axes, kinds, numbers, odd):
        self.tags, self.axes, self.kinds, self.numbers, self.odd, self.count = tags, axes, kinds, numbers, odd, 0

    def tree(self, chart, box):
        self.n, self.p, self.chart = 0, 0, chart
        self.node(box, (0, 0), None)
        return self.n

    def kind(self):
        k = next(self.kinds)
        self.put_kind(k)
        if k in self.numbered:
            for _ in range(4):
                self.put_number(next(self.numbers))

    def node(self, b, context, above):
        t = next(self.tags)
        self.put_tag(t)
        if t == 2:
            a = next(self.axes)
            self.put_axis(a)
            left, right = cut(b, a)
            self.node(left, context, above)
            self.node(right, context, above)
        elif t == 3:
            self.node(b, context, above)
        elif t == 8:
            self.put_radius(next(self.numbers))
            self.kind()
        elif t > 3:
            i = self.count
            self.count += 1
            z, y = start(t, self.chart, b, above)
            if i in self.odd:
                d = self.odd[i]
                z, y = (z[0] + d[0], z[1] + d[1]), (y[0] + d[2], y[1] + d[3])
            self.put_start(z, y, context)
            if t == 7:
                self.kind()
            elif t == 6:
                for _ in range(3):
                    self.kind()
            else:
                for r in below(t, self.chart, b, z, y):
                    self.node(b, z, r)


class Reader:
    """whole number -> tags, axes, kinds and numbers, and the start values that are not the computed ones"""
    def __init__(self):
        self.tags, self.axes, self.kinds, self.numbers, self.odd, self.count = [], [], [], [], {}, 0

    def tree(self, chart, box, n):
        self.n, self.p, self.chart = n, 0, chart
        self.node(box, (0, 0), None)
        if n >> self.p:
            raise ValueError('something left')

    def kind(self):
        k = self.get_kind()
        self.kinds.append(k)
        if k in self.numbered:
            for _ in range(4):
                self.numbers.append(self.get_number())

    def node(self, b, context, above):
        t = self.get_tag()
        self.tags.append(t)
        if t == 2:
            a = self.get_axis()
            self.axes.append(a)
            left, right = cut(b, a)
            self.node(left, context, above)
            self.node(right, context, above)
        elif t == 3:
            self.node(b, context, above)
        elif t == 8:
            self.numbers.append(self.get_radius())
            self.kind()
        elif t > 8:
            raise ValueError('tag %d' % t)
        elif t > 3:
            i = self.count
            self.count += 1
            z, y = self.get_start(context)
            p, q = start(t, self.chart, b, above)
            d = (z[0] - p[0], z[1] - p[1], y[0] - q[0], y[1] - q[1])
            if any(d):
                self.odd[i] = d
            if t == 7:
                self.kind()
            elif t == 6:
                for _ in range(3):
                    self.kind()
            else:
                for r in below(t, self.chart, b, z, y):
                    self.node(b, z, r)


WORDS = ['STree.' + w for w in ('outDisk', 'outQ0', 'split', 'geomB', 'branch3', 'stepQ', 'leafAll3', 'leafBr', 'leafDisk')]
KINDS = ['SKill.' + w for w in ('lu', 'f13', 'f23', 'f1323', 'pre', 'lam')]


class TermWriter(Writer):
    numbered = (4,)

    def tree(self, chart, box):
        self.out, self.chart = [], chart
        self.node(box, (0, 0), None)
        return self.out[0]

    def bracket(self, i):
        if len(self.out) > i + 1:
            self.out[i:] = ['(%s)' % ' '.join(self.out[i:])]

    def node(self, b, context, above):
        i = len(self.out)
        super().node(b, context, above)
        self.bracket(i)

    def kind(self):
        i = len(self.out)
        super().kind()
        self.bracket(i)

    def put_tag(self, t):
        self.out.append(WORDS[t])

    def put_kind(self, k):
        self.out.append(KINDS[k])

    def put_axis(self, a):
        self.out.append(str(a))

    put_radius = put_axis

    def put_number(self, x):
        self.out.append('(%d)' % x)

    def put_start(self, z, y, context):
        for x in z + y:
            self.put_number(x)


class TermReader(Reader):
    numbered = (4,)

    def tree(self, chart, box, term):
        self.words, self.chart = iter(term.replace('(', ' ').replace(')', ' ').split()), chart
        self.node(box, (0, 0), None)
        if next(self.words, None) is not None:
            raise ValueError('something left')

    def get_tag(self):
        return WORDS.index(next(self.words))

    def get_kind(self):
        return KINDS.index(next(self.words))

    def get_number(self):
        return int(next(self.words))

    get_axis = get_radius = get_number

    def get_start(self, context):
        z = self.get_number(), self.get_number()
        return z, (self.get_number(), self.get_number())


class BitWriter(Bits, Writer):
    pass


class BitReader(Bits, Reader):
    pass


class MixedWriter(Bits, Writer):
    numbered = (10, 11)
    kind_bits = 4


class MixedReader(Bits, Reader):
    numbered = (10, 11)
    kind_bits = 4


class ByteWriter(Bytes, Writer):
    pass


class ByteReader(Bytes, Reader):
    pass


LAYOUT = {'bits': (BitReader, BitWriter), 'mixed': (MixedReader, MixedWriter), 'terms': (TermReader, TermWriter), 'bytes': (ByteReader, ByteWriter)}
