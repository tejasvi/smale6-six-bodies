"""fast_numbers.py: the long numbers of the K and P files by the compiled program records.cpp; the same digits as numbers_of_parts.py, some hundred times faster.
Only the trees of the equations go through Python: the rows of a chart, as corner_chart_v1.py and corner_chartk_v1.py put them together, and their slopes (slope3 of gk_aa_v1.py)."""
import hashlib
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SC = 1 << 80
WX, WY = -(1 << 79), 1046960471077192669696698       # a third root of unity, in units of 2^-80
A2, A2B = (('add' if s else 'sub', ('var', 0), ('mul', ('cst', 0, SC), ('var', 1))) for s in (1, 0))


def subst(e, a):
    """the plain chart's variables 0, 1, 2, i become 2, 3, a, i + 1"""
    t = e[0]
    if t == 'var':
        return a if e[1] == 2 else ('var', e[1] + 2 if e[1] < 2 else e[1] + 1)
    return ('cst', int(e[1]), int(e[2])) if t == 'cst' else (t,) + tuple(subst(x, a) for x in e[1:])


def rows(k):
    """the seven rows of the chart with scale k (None: the plain one)"""
    F = json.load(open(os.path.join(HERE, '..', 'data', 'CE_TREES_v1.json')))['plain']['F']
    a, b = A2, A2B
    if k is not None:
        a = ('add', ('cst', WX, WY), ('mul', ('cst', 1 << (80 - k), 0), A2))
        b = ('add', ('cst', WX, -WY), ('mul', ('cst', 1 << (80 - k), 0), A2B))
    return [subst(F[0], a), subst(F[0], b)] + [subst(F[i], a) for i in range(1, 6)]


def shift(e, n):
    return ('var', e[1] + n) if e[0] == 'var' else e if e[0] == 'cst' else (e[0],) + tuple(shift(x, n) for x in e[1:])


def occurs(j, e):
    return e[1] == j if e[0] == 'var' else e[0] != 'cst' and any(occurs(j, x) for x in e[1:])


def slope(e, j, n):
    """slope3 of gk_aa_v1.py"""
    if not occurs(j, e) or e[0] == 'conj':
        return ('cst', 0, 0)
    if e[0] == 'var':
        return ('cst', SC, 0)
    if e[0] in ('add', 'sub', 'neg'):
        return (e[0],) + tuple(slope(x, j, n) for x in e[1:])
    a, b = e[1:]
    left = ('mul', slope(a, j, n), b)
    right = ('mul', shift(a, n), slope(b, j, n))
    return ('add', left, right) if occurs(j, a) and occurs(j, b) else left if occurs(j, a) else right


def chart_lines(k):
    F = rows(k)
    S = [[slope(f, 2 + j, 9) for j in range(7)] for f in F]
    number, out = {}, []

    def node(e):
        if e in number:
            return number[e]
        t = e[0]
        line = 'c %d %d' % e[1:] if t == 'cst' else 'v %d' % e[1] if t == 'var' else '%s %s' % ({'add': '+', 'sub': '-', 'mul': '*', 'neg': 'n', 'conj': 'j'}[t], ' '.join(str(node(x)) for x in e[1:]))
        number[e] = len(out)
        out.append(line)
        return number[e]
    r = [node(f) for f in F]
    s = [node(x) for row in S for x in row]
    return 'CHART %d\n%s\nROWS %s\nSLOPES %s\nSCALE %d\n' % (len(out), '\n'.join(out), ' '.join(map(str, r)), ' '.join(map(str, s)), -1 if k is None else k)


TEST = '7d0cf3880ddf16979ffe5d1a37251396bfcb0ed2294008f88501753a9ef0de8a'   # sum of the six numbers below, made by numbers_of_parts.py
TESTS = [                                             # one certificate in each of the three charts: centre, half widths, scale, solution (real, imaginary parts)
    ('-604462909807314587353088,-1813388729421943762059264',
     '604462909807314587353088,604462909807314587353088',
     '9',
     '1208939040654697943961373,1208931009979648580234407,230584905409375220648545,-337747652934803322656126,762954431685150694261318,-793179770640538617228116,30225174909816610146546',
     '0,0,1549634481059971092020439,1742392811806612803642318,475403419040528330830170,423040380275954419578388,-898443881906979496189180'),
    ('-611546459531619055173632,1020987455421409621021370',
     '2361183241434822606848,2361183241434822606848',
     '-',
     '1209622324659517550095835,1209253445516212299562685,1801013182364863056344501,755864683384730180410287,-832883450894764247404492,915602266738217665468569,-693964562982142143351561',
     '0,0,2731876582969958512830875,3188294095043666779626030,-277961111821227429400004,-294797612402782497531652,-1616193251710124435324740'),
    ('-151115727451828646838272,-7102439190235946401398784',
     '151115727451828646838272,151115727451828646838272',
     '8',
     '1209594297437137472819449,1209544980424228740002762,-3460798361517212939667287,-3472323707603474602470400,-881895092463561355217062,-878705319665655476392320,1889941931853220309974188',
     '0,0,650075716395404767440823,-564153384473974129879145,-195882986839993457922677,195412415120255891269451,-22902439218049305123484'),
]


def start(program):
    """the running program after a test, or None: then the numbers are made in Python"""
    if not program:
        return None
    n = Numbers(program)
    h = hashlib.sha256()
    try:
        for x in TESTS:
            for kind in ('Haswell', 'SkylakeX'):
                h.update(b'%x' % n.numbers(list(x) + ['0', '0', '0'], 3, kind, 8, [27], 192, 128)[0])
    except (ValueError, OSError) as e:
        h.update(repr(e).encode())
    if h.hexdigest() == TEST:
        return n
    print('the compiled program gives other digits here (sum %s): the numbers are made in Python, some minutes a file' % h.hexdigest(), file=sys.stderr)
    return None


class Numbers:
    def __init__(self, program):
        self.p = subprocess.Popen([program], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1 << 16)
        self.charts, self.state = {}, [None, None, None]

    def parent(self, line, degree, kind):
        """line: the fields of the parent in data/parents.tsv.zst from the seventh on"""
        if self.state == [line, degree, kind]:
            return
        pc, h, chart, cr, ci, v, rr, ri = line
        o = 'KIND %d\n' % {'SkylakeX': 1, 'Haswell': 0}[kind]
        if self.state[0] is None or self.state[0][2] != chart:
            if chart not in self.charts:
                self.charts[chart] = chart_lines(None if chart == '-' else int(chart))
            o += self.charts[chart]
        self.p.stdin.write(o + 'PARENT %s %d\n' % (' '.join(x.replace(',', ' ') for x in (pc, h, cr, ci)), degree))
        self.state = [line, degree, kind]

    def numbers(self, line, degree, kind, s, parts, w1, w2):
        self.parent(line, degree, kind)
        self.p.stdin.write(''.join('PART %d %d %d %d\n' % (s, j, w1, w2) for j in parts))
        self.p.stdin.flush()
        out = []
        for j in parts:
            t = self.p.stdout.readline().strip()
            if not t or t.startswith('FAULT'):
                raise ValueError('part %d: %s' % (j, t or 'the program ended'))
            out.append(int(t, 16))
        return out
