#!/usr/bin/env python3
# windows.py: the window files CORECLEB.W.<run>_<n>.<part>.All as short forms and back.
# A stored file is its text with the large definitions cut out and with \x06 for its own name (the module name without .All).  A line that begins with one of these signs stands for a definition:
#   \x01 number             outsL: the literals of the first stage, a line of data/outs.txt.xz
#   \x02 name number        a list of steps or formulas that many files share, data/blocks.txt.xz
#   \x03 i j n a b c d e f  cs_i_j: the constant 13 is n 2^72, the constants 16 17 19 20 18 15 are 2^80 / 2^(..); the constants 94 to 118 are computed
#   \x04 i j                midS_i_j, \x05 i j   midL_i_j: Taylor forms, computed
# The Taylor forms come from program/taylor.c (whole numbers only) out of the literals, the constants, the steps and the box of the leaf, all of which stand in the file.
import os
import re
import subprocess

ONE = 1 << 80
OMEGA = 1046960471077192669696698            # 2^80 sqrt(3) / 2, rounded down
KINDS = 'outsL', 'gS', 'gL', 'gB', 'fs', 'cs_', 'midS_', 'midL_'
DEF = re.compile(r'(?m)^noncomputable def ((outsL|gS|gL|gB|fs|cs_|midS_|midL_)([0-9_]*)) : ([^\n]*?) :=( |\n)((?:.*)(?:\n(?:  |   ).*)*)')
SCALES = 16, 17, 19, 20, 18, 15


# ---- the text of numbers and forms
def q(x):
    return '(%d)' % x if x < 0 else str(x)


def form(x, k):
    """a real Taylor form in k parameters: c, l, q (pairs s <= t), e"""
    pairs = [(s, t) for s in range(k) for t in range(s, k)]
    return '(⟨%s, fun t => %s else 0, fun s t => %s else 0, %d⟩ : TM)' % (q(x[0]), ' else '.join('if t = %d then %s' % (t, q(x[1 + t])) for t in range(k)),
                                                                             ' else '.join('if s = %d ∧ t = %d then %s' % (s, t, q(v)) for (s, t), v in zip(pairs, x[1 + k:-1])), x[-1])


def cform(slot, x, k, gap=' '):
    n = len(x) // 2
    return '(%d, (%s,%s%s))' % (slot, form(x[:n], k), gap, form(x[n:], k))


FORM = re.compile(r'⟨(\(?-?\d+\)?), fun t => (.*?), fun s t => (.*?), (\d+)⟩')


def read_forms(s):
    """[slot, 2 (2 + k + k (k + 1) / 2) numbers] for every entry (slot, (form, form))"""
    r = []
    v = lambda x: int(x.strip('()'))
    for a in re.finditer(r'\((\d+), \(\((⟨.*?⟩) : TM\),\s*\((⟨.*?⟩) : TM\)\)\)', s, re.S):
        x = [int(a.group(1))]
        for f in a.group(2, 3):
            m = FORM.match(f).groups()
            x += [v(m[0])] + [v(y) for y in re.findall(r'then (\(?-?\d+\)?)', m[1] + ' ' + m[2])] + [int(m[3])]
        r.append(x)
    return r


def outs_text(leaves):
    return '[\n' + ',\n'.join('  [' + ',\n   '.join(cform(x[0], x[1:], 2, '\n     ') for x in l) + ']' for l in leaves) + ']'


def outs_line(leaves):
    return '|'.join(';'.join(' '.join(map(str, x)) for x in l) for l in leaves)


def read_outs(line):
    return [[[int(y) for y in x.split(' ')] for x in l.split(';')] for l in line.split('|')]


# ---- steps
def tokens(s):
    return re.findall(r'\(|\)|-?\d+|[A-Za-z]\w*(?:\.\w+)*', s)


def parse(t, i=0):
    if t[i] == '(':
        op, a, i = t[i + 1], [], i + 2
        while t[i] != ')':
            x, i = parse(t, i)
            a.append(x)
        return (int(op) if re.fullmatch(r'-?\d+', op) else (op, *a)), i + 1
    return (int(t[i]) if re.fullmatch(r'-?\d+', t[i]) else t[i]), i + 1


def operations(text, first):
    """the steps of a list as single operations; step k puts its value at the place first + k"""
    ops, n, free = [], first, [0]

    def ex(e, z=None):
        k = e[0]
        if k == 'CE.var':
            return e[1]
        if z is None:
            free[0] += 1
            z = 2000 + free[0]
        if k == 'CE.cst':
            ops.append('k %d 0 0 %d %d' % (z, e[1], e[2]))
        elif k in ('CE.neg', 'CE.conj'):
            ops.append('%s %d %d 0' % ('n' if k == 'CE.neg' else 'j', z, ex(e[1])))
        else:
            a = ex(e[1])
            b = ex(e[2])
            ops.append('%s %d %d %d' % ({'CE.add': '+', 'CE.sub': '-', 'CE.mul': '*'}[k], z, a, b))
        return z
    for l in text.split('\n'):
        m = re.match(r'\s*Step3\.base (\(.*\)),?\]?$', l)
        if m:
            s = parse(tokens(m.group(1)))[0]
            free[0] = 0
            if s[0] == 'Step.ce':
                ex(s[1], n)
            else:
                ops.append('%s %d %d 0' % ({'Step.rcp': 'i', 'Step.sqrt': 'r'}[s[0]], n, s[1]))
            n += 1
    return ops, n


# ---- boxes
def half(box, d, right):
    c, h = list(box[0]), list(box[1])
    w, n = h[d], h[d] // 2
    c[d], h[d] = (c[d] + n, w - n) if right else (c[d] - w + n, n)
    return c, h


def leaves(t, box):
    if t == 'Tr.lf':
        return [box]
    return leaves(t[2], half(box, t[1], 0)) + leaves(t[3], half(box, t[1], 1))


def boxes_of(one):
    """the boxes of all leaves (i, j); one(name) = what stands behind := in the definition"""
    n = lambda name: int(one(name).strip('()'))
    box = ([n('cuS'), n('cvS'), n('scS'), 0], [n('huS'), n('hvS'), n('srS'), 0])
    t2 = parse(tokens('(L ' + one('t2L')[1:-1].replace(',', ' ') + ')'))[0][1:]
    return [leaves(t, b) for t, b in zip(t2, leaves(parse(tokens(one('t1')))[0], box))]


class Forms:
    """a running copy of taylor.c"""

    def __init__(self, exe):
        self.p = subprocess.Popen([exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        self.known = {}
        self.at = None

    def ask(self, s):
        self.p.stdin.write(s.encode())
        self.p.stdin.flush()
        return self.p.stdout.readline().decode().strip()

    def program(self, text, first):
        """number of a list of steps, place behind its last value"""
        k = text, first
        if k not in self.known:
            ops, n = operations(text, first)
            self.known[k] = len(self.known), n
            if self.ask('PROG %d %d\n%s\n' % (self.known[k][0], len(ops), '\n'.join(ops))) != 'OK':
                raise ValueError('program')
        return self.known[k]

    def run(self, prog, box, outs, constants):
        z = ' 0' * 9
        s = ['8 %d 0 0 %d 0 0 0 0 0 0 0 0%s 0' % (box[0][2], ONE, z), '9 %d%s 1 %d%s 1' % (-(ONE // 2), z, OMEGA, z), '10 %d%s 1 %d%s 1' % (-(ONE // 2), z, -OMEGA, z)]
        s += ['%d %d%s 0 %d%s 0' % (k, a, z, b, z) for k, a, b in constants]
        for x in outs:                                        # forms in two parameters: nothing in the third
            s.append(' '.join(map(str, [x[0]] + [y for f in (x[1:8], x[8:]) for y in (f[0], f[1], f[2], 0, f[3], f[4], 0, f[5], 0, 0, f[6])])))
        return self.ask('RUN %d %d %d %d %d\n%s\n' % (prog, *box[1][:3], len(s), '\n'.join(s)))

    def get(self, places):
        v = [int(x) for x in self.ask('GET %d %s\n' % (len(places), ' '.join(map(str, places)))).split(' ')]
        return [v[22 * k:22 * k + 22] for k in range(len(places))]


# the places of the values that a window writes down
MIDS = (121, 122, 123, 125, 127, 129, 130, 131, 132, 133, 134, 135, 136, 398, 401, 464, 503, 534, 555, 566, 575, 578, 581, 652, 653, 654, 655, 656, 657, 665, 667,
        *range(668, 685))
MIDL = 745, 747, 749, 751, 753, *range(760, 766)
HEAD = 'noncomputable def %s : %s := '
OUTS = HEAD % ('outsL', 'List (List (Nat × CTM))')
CS = 'List (Nat × (Int × Int))'
MS = 'List (Nat × CTM)'
ML = 'List (Nat × List (Nat × CTM))'
SMALL = {'cuS', 'cvS', 'scS', 'huS', 'hvS', 'srS', 't1', 't2L'}


def constants(steps, box, outs, n, scales, forms):
    """the constants of a leaf: 94 to 118 are the middles of 25 values of a run in which the scales are one and these constants nothing"""
    forms.at = None
    forms.run(steps, box, outs, [(13, ONE, 0)] + [(k, ONE, 0) for k in SCALES] + [(94 + k, 0, 0) for k in range(25)])
    return [(13, n << 72, 0)] + [(k, ONE >> a, 0) for k, a in zip(SCALES, scales)] + [(94 + k, x[0], x[11]) for k, x in enumerate(forms.get(range(162, 187)))]


def cs_text(i, j, c):
    return HEAD % ('cs_%d_%d' % (i, j), CS) + '[' + ', '.join('(%d, (%s, %s))' % (k, q(a), q(b)) for k, a, b in c) + ']'


def values(i, j, steps, box, outs, c, forms):
    """all values of leaf (i, j) into the running program, if they are not there"""
    if forms.at != (i, j):
        forms.at = None
        r = forms.run(steps, box, outs, c)
        if r != 'OK':
            raise ValueError(r)
        forms.at = i, j


def mids_text(i, j, forms):
    return HEAD % ('midS_%d_%d' % (i, j), MS) + '[' + ', '.join(cform(s, x, 3) for s, x in zip(MIDS, forms.get(MIDS))) + ']'


def midl_text(i, j, parts, forms):
    r = []
    for k, p in parts:
        a = forms.ask('GO %d\n' % p)
        if a != 'OK':
            raise ValueError(a)
        r.append('(%d, [%s])' % (k, ', '.join(cform(s, x, 3) for s, x in zip(MIDL, forms.get(MIDL)))))
    return HEAD % ('midL_%d_%d' % (i, j), ML) + '[' + ', '.join(r) + ']'


def decode(stored, own, outs_of, block_of, forms):
    """the text of a window; outs_of(k) = the literals number k, block_of(k) = the list of steps or formulas number k (k as it stands in the short form)"""
    out, one, parts, cs = [], {}, [], {}
    forms.at = None
    outs = steps = end = boxes = None
    for l in stored.split('\n'):
        z = l[:1]
        if z == '\x01':
            outs = read_outs(outs_of(l[1:]))
            l = OUTS + outs_text(outs)
        elif z == '\x02':
            name, k = l[1:].split(' ')
            b = block_of(k)
            if name == 'gS':
                steps, end = forms.program(b, 120)
            elif name.startswith('gL'):
                parts.append((int(name[2:]), forms.program(b, end)[0]))
            l = 'noncomputable def %s : %s' % (name, b)
        elif z in ('\x03', '\x04', '\x05'):
            if boxes is None:
                boxes = boxes_of(one.__getitem__)
            v = [int(x) for x in l[1:].split(' ')]
            i, j = v[:2]
            if z == '\x03':
                cs[i, j] = constants(steps, boxes[i][j], outs[i], v[2], v[3:], forms)
                l = cs_text(i, j, cs[i, j])
            else:
                values(i, j, steps, boxes[i][j], outs[i], cs[i, j], forms)
                l = mids_text(i, j, forms) if z == '\x04' else midl_text(i, j, parts, forms)
        elif l.startswith('noncomputable def '):
            name = l.split(' ', 3)[2]
            if name in SMALL:
                one[name] = l.split(' := ', 1)[1]
        out.append(l)
    return '\n'.join(out).replace('\x06', own)


# ---- the way back: how the tables were made from the texts
def encode(text, own, outs_number, block_number, forms):
    """(short form, names of the large definitions that stay as they are)"""
    D = {m.group(1): m for m in DEF.finditer(text)}
    if 'outsL' not in D or 'gS' not in D:
        return text.replace(own, '\x06'), sorted(D)
    one = lambda name: re.search(r'(?m)^noncomputable def %s : .*? := (.*)$' % name, text).group(1)
    outs = [read_forms(x) for x in re.split(r'\],\n  \[', D['outsL'].group(6))]
    boxes, new, stay, cs, parts = boxes_of(one), {}, [], {}, []
    forms.at = None
    steps, end = forms.program(D['gS'].group(0).split(' : ', 1)[1], 120)
    for name, m in D.items():
        kind, tail, old, r = m.group(2), m.group(3), m.group(0), None
        try:
            if kind == 'outsL':
                r = '\x01%s' % outs_number(outs_line(outs)) if OUTS + outs_text(outs) == old else None
            elif kind in ('gS', 'gL', 'gB', 'fs'):
                b = old.split(' : ', 1)[1]
                if kind == 'gL':
                    parts.append((int(tail), forms.program(b, end)[0]))
                r = '\x02%s %s' % (name, block_number(b))
            else:
                i, j = map(int, tail.split('_'))
                if kind == 'cs_':
                    v = [(int(a), int(x.strip('()')), int(y.strip('()'))) for a, x, y in re.findall(r'\((\d+), \((\(?-?\d+\)?), (\(?-?\d+\)?)\)\)', m.group(6))]
                    n, scales = v[0][1] >> 72, [81 - x[1].bit_length() for x in v[1:7]]
                    cs[i, j] = constants(steps, boxes[i][j], outs[i], n, scales, forms)
                    r = '\x03%d %d %d %s' % (i, j, n, ' '.join(map(str, scales))) if cs_text(i, j, cs[i, j]) == old else None
                    cs[i, j] = v
                else:
                    values(i, j, steps, boxes[i][j], outs[i], cs[i, j], forms)
                    if kind == 'midS_':
                        r = '\x04%d %d' % (i, j) if mids_text(i, j, forms) == old else None
                    else:
                        r = '\x05%d %d' % (i, j) if midl_text(i, j, parts, forms) == old else None
        except (ValueError, IndexError, KeyError) as e:
            stay.append('%s: %r' % (name, e))
            continue
        if r is None:
            stay.append(name)
        else:
            new[m.span()] = r
    out, at = [], 0
    for (a, b), r in sorted(new.items()):
        out += [text[at:a], r]
        at = b
    return (''.join(out) + text[at:]).replace(own, '\x06'), stay
