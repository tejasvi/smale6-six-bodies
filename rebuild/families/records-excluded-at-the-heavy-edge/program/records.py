#!/usr/bin/env python3
"""records.py: a stored solution (RG.Eng.PCert) without its twelve polynomials, and back.
In a stored text  \\x04 K T S W seed | differences \\x04  stands for the twelve lists of terms.  K = 0 or 1: plain or huge form of the equations; T = 1: the parameters are half
the sum and half the difference of r2 and r3; S: which terms in which order (SHAPES); W: how the numbers are written (WAYS); seed: twelve short decimal numbers near the solution,
or -1: the solution before this one in the same text, taken at the new middle.  Lists of three terms were made with derivatives in double precision: the differences are
the last places of these, in units of the last of 53 binary digits.  The middle of the box is the last  pc := ..  before the mark (in a line that begins with \\x01 the first
two numbers of the line).  roots.cpp computes the polynomials."""
import re
import subprocess

SHAPES = [[(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0)], [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)], [(0, 0), (1, 0), (0, 1)]]
WAYS = {'a': '(%d, %d, (%s : Int))', 'b': '((%d : Nat), (%d : Nat), (%s : Int))'}
MIDDLE = re.compile(r'pc := [^\[]{0,40}\[\(\(?(-?\d+)\)? : Int\), \(\(?(-?\d+)\)? : Int\)\]')
MARK = re.compile('\x04([01])([01])([012])([ab.])([^\x04|]*)(?:\\|([^\x04]*))?\x04')


class Solver:
    def __init__(self, exe):
        self.p = subprocess.Popen([exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE)

    def ask(self, line):
        self.p.stdin.write((line + '\n').encode())
        self.p.stdin.flush()
        r = self.p.stdout.readline().decode().rstrip('\n')
        return None if r[:2] == 'NO' or not r else [int(x) for x in r.split(' ')]


def unit(w):
    return 1 << max(0, abs(w).bit_length() - 53)


def short(w):
    """the whole number w in units of the last of its 53 binary digits"""
    u = unit(w)
    q = (abs(w) + (u >> 1)) // u
    return q if w >= 0 else -q


def terms(shape, c, dif=None):
    """the numbers of the twelve lists out of the 72 coefficients"""
    v = [c[6 * a + SHAPES[0].index(m)] for a in range(12) for m in SHAPES[shape]]
    if shape == 2:
        d = iter(dif)
        v = [w if k % 3 == 0 else (short(w) + next(d)) * unit(w) for k, w in enumerate(v)]
    return v


def lists(shape, way, v):
    T = SHAPES[shape]
    n = len(T)
    if way == '.':                                     # in the lines of numbers of leaves.py
        return ','.join(' '.join('%d %d %d' % (*T[k], v[n * a + k]) for k in range(n)) for a in range(12))
    f = WAYS[way]
    return '[' + ', '.join('[' + ', '.join(f % (*T[k], v[n * a + k]) for k in range(n)) + ']' for a in range(12)) + ']'


def middle(text, at):
    b = text.rfind('\n', 0, at) + 1
    if text[b:b + 1] == '\x01':
        return tuple(text[b + 1:text.index('|', b)].split(' '))
    k = text.rfind('pc := ', 0, at)
    m = MIDDLE.match(text, k) if k >= 0 else None
    return m.groups() if m else None


def decode(stored, solver):
    if '\x04' not in stored:
        return stored
    out, end = [], 0
    for m in MARK.finditer(stored):
        out.append(stored[end:m.start()])
        c = solver.ask('%s %s %s %s %s' % (m[1], m[2], *middle(stored, m.start()), m[5]))
        if c is None:
            raise ValueError('a record without a solution')
        out.append(lists(int(m[3]), m[4], terms(int(m[3]), c, [int(x) for x in m[6].split(' ')] if m[6] else None)))
        end = m.end()
    out.append(stored[end:])
    return ''.join(out)
