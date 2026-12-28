"""One box in a chart at a singular curve: everything that its text says, computed from the box and approximate roots."""
import json
import lzma
import os
from fractions import Fraction

import numpy as np

import engine as E
import exclusion
import first_curve
import second_curve
import tubes

DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data')


class Class:
    """one of the 120 solutions: number, type, scales 2^rexp of the equations and 2^cexp of the unknowns, z = the approximate solution"""

    def __init__(self, number, kind, rexp, cexp, z):
        self.number, self.type, self.z = number, kind, [complex(v) for v in z]
        self.rexp, self.cexp = [int(v) for v in rexp], [int(v) for v in cexp]


class Box:
    pass


class Curve:
    """the programs of a curve, made once"""

    def __init__(self, curve, name):
        self.curve = curve
        with open(os.path.join(DATA, name + '_programs.json')) as f:
            self.programs = json.load(f)
        self.ready = {}

    def equations(self, key, n):
        if key not in self.ready:
            nodes, outs = self.programs[key]
            self.ready[key] = tubes.Equations([tuple(t) for t in nodes], outs, n)
        return self.ready[key]


def root(c, key, start, rexp, moving, pins):
    """the tube of two equations in two unknowns, their rows times 2^rexp"""
    fixed = [2.0 ** e for e in rexp] + [1.0, 1.0]
    return tubes.tube(c.equations(key, 2), start, moving, fixed, pins + [tubes.constant(int(v * E.ONE)) for v in fixed])


def compute(c, box, starts, run=map):
    """fills the box: tubes, exclusions, separation.  c: Curve; box: numbers, chart, starts of the root tubes; starts: list of Class"""
    centres, halves = box.numbers[::2], box.numbers[1::2]
    box.sigma = centres[1] + halves[1]
    pins, moving = tubes.box_models(centres, halves), tubes.box_path(centres, halves)
    at = [np.array([complex(float(v))]) for v in centres]
    if c.curve is first_curve:
        pins, moving, at = first_curve.base(c, box, pins, moving, at, root)
    else:
        box.curve_tube, path = root(c, 'curve', box.curve_start, box.curve_rows, moving, pins)
        pins = pins + box.curve_tube.models()
        moving = np.concatenate([moving, path], 1)
        at += [np.array([v]) for v in box.curve_start]
    side = {}
    box.root_tube, path = root(c, box.chart + ' root', box.root_start, box.root_rows, moving, pins)
    side[False] = pins + box.root_tube.models(), np.concatenate([moving, path], 1), at + [np.array([v]) for v in box.root_start]
    box.escape_tube, path = root(c, box.chart + ' escape', box.escape_start, box.escape_rows, moving, pins)
    side[True] = pins + box.escape_tube.models(), np.concatenate([moving, path], 1), at + [np.array([v]) for v in box.escape_start]
    stacks = {k: E.stack(v[0]) for k, v in side.items()}

    def one(cl):
        escape = cl.type in c.curve.ESCAPE
        own, way, centre = side[escape]
        eq = c.equations('%s %s' % (box.chart, cl.type), 5)
        scales = cl.rexp + cl.cexp
        start = [v / 2.0 ** e for v, e in zip(cl.z, cl.cexp)]
        cl.tube, _ = tubes.tube(eq, start, way, [2.0 ** e for e in scales], own + [tubes.constant(1 << (E.SCALE + e)) for e in scales])
        cl.box = E.stack(cl.tube.models())
        weighted = [t for t, k in c.curve.WEIGHTED.items() if k == 3 or box.weight_four]
        exclusion.exclude(c.curve, box.chart, cl, stacks[escape], centre, box.sigma, weighted)
        return cl

    for kind in sorted({cl.type for cl in starts}):
        c.equations('%s %s' % (box.chart, kind), 5)
    box.classes = list(run(one, starts))
    box.apart = exclusion.separate(c.curve, box.classes, lambda t: stacks[t in c.curve.ESCAPE])
    if box.widened:         # the main root tube has to hold w of the escape tube
        a, b = (E.coefficients(t.centre[1]) for t in (box.root_tube, box.escape_tube))
        apart = sum(abs(x - y) for p, q in zip(a, b) for x, y in zip(p, q))
        box.root_tube.radii[1] = max(box.root_tube.radii[1], box.escape_tube.radii[1] + apart + 64)
    return box


def doubles(text):
    v = text.split()
    f = [float.fromhex(x) for x in v[2:]]
    return [int(x) for x in v[:2]], [complex(a, b) for a, b in zip(f[::2], f[1::2])]


class Table:
    """the boxes of one curve: data/<name>_boxes.tsv and data/<name>_starts.txt.xz.  A line of the second file, all in
    hexadecimal digits: the types of the 120 classes, the scales of their equations and unknowns (one signed byte each), their approximate
    solutions (five complex numbers in double precision each, the lowest byte first)"""
    KINDS = {'second': ('w0', 'w1', 'w2', 'w3', 'w4', 'w5', 'w4cp', 'w4cm'), 'first': first_curve.KINDS}

    def __init__(self, name):
        self.name, self.rows = name, {}
        with open(os.path.join(DATA, name + '_boxes.tsv')) as f:
            for i, line in enumerate(f):
                v = line.rstrip('\n').split('\t')
                self.rows[v[0]] = (i, v)
        self.file = os.path.join(DATA, name + '_starts.txt.xz')
        self.starts = None

    def load(self):
        if self.starts is None:
            with lzma.open(self.file) as f:
                self.starts = f.read().split(b'\n')

    def box(self, name):
        self.load()
        i, v = self.rows[name]
        v = list(v)
        b = Box()
        b.name, b.chart, b.form, b.weight_four = name, v[4], int(v[6]), v[7] == '1'
        b.numbers = [Fraction(x) for x in v[5].split()]
        b.widened = v[8] == '1'
        if self.name == 'first':
            b.curve, b.head, b.writer = first_curve, first_head(v), WRITER_FIRST[int(v[6])]
        else:
            b.curve, b.head = second_curve, head(v)
            b.curve_rows, b.curve_start = doubles(v.pop(9))
        b.root_rows, b.root_start = doubles(v[9])
        b.escape_rows, b.escape_start = doubles(v[10])
        t, r, c, z = self.starts[i].decode().split()
        t = [int(x, 16) for x in t]
        r, c = (np.frombuffer(bytes.fromhex(x), np.int8).reshape(-1, 5) for x in (r, c))
        z = np.frombuffer(bytes.fromhex(z), '<c16').reshape(-1, 5)
        return b, [Class(k, self.KINDS[self.name][t[k]], r[k], c[k], z[k]) for k in range(len(t))]


WRITER = {1: 'npgStrip2 c1/py/c2_rec_emit_v1.py', 2: 'npgStrip2 c1/py/c2_rec_emit_v2.py', 4: 'npgStrip2 c1/py/c2_rec_emit_v4.py',
          5: 'kliftMK1b c2h4w/emit/c2_rec_emit_k4_v1.py = npgStrip2 c1/py/c2_rec_emit_v4.py + Hoelder weight 4'}


def head(v):
    """the comment at the top of the text, as it stands in the file that was compiled"""
    box = {k: x for k, x in zip(('sc', 'rs', 'gc', 'rg', 'ac', 'ra'), v[5].split())}
    return ['# %s (generated by csLean1 tools/c2_tube_emit_v1.py): TUBE PART of a chart record at the second singular curve C2' % v[0],
            'record %s sha16 %s, tag %s, chart %s, box %s' % (v[1], v[2], v[3], v[4], box),
            'classes here: 120 of 120; exclusion and separation below (%s)' % WRITER[int(v[6])]]


WRITER_FIRST = {2: 'npgStrip2 c1/py/cs_rec_emit_v2.py', 4: 'npgStrip2 c1/py/cs_rec_emit_v4.py'}


def first_head(v):
    box = {k: x for k, x in zip(('sc', 'rs', 'gc', 'rg', 'ac', 'ra'), v[5].split())}
    return ['# %s (generated by csLean1 tools/cs_tube_emit_v6.py): TUBE PART of a C1 chart record, compiled compact programs' % v[0],
            'record %s sha16 %s, tag %s, chart %s, box %s' % (v[1], v[2], v[3], v[4], box)]
