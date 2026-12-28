#!/usr/bin/env python3
"""write.py MODULE OUT       the Lean text of one module, below the folder OUT
write.py --list            the names of all modules
write.py --all OUT LANES   all of them, LANES at the same time
write.py --sums LANES      writes nothing, prints module and SHA-256 of every text

data/<chart>_<set>.xz holds the shapes of the trees of a set of modules, one line for each module or tree:
  M number                                  a module begins
  T number  eight whole numbers  shape      a theorem of this module: its number, its box at the scale 2^40, its tree
  D numbers                                 numbers that the tree above needs and that do not follow from the box, in their order
  C n a b c d  n a b c d ..                 corrections: at the n-th node with three roots (B or A, counted from 0) the four numbers are larger by a, b, c, d
The shape is read from the left, every sign begins a node:
  w x y z    the box is cut in the middle of coordinate 0 .. 3 (x, y, Re P, Im P), and the halves become theorems of their own (or are cut again)
  0 1 2 3    the same cut inside a tree
  D Q        end: this part lies wholly in a place that the theorem of the chart leaves out (README.md): P outside the disc (D), P near a special point (Q)
  G          from here on the part of the numbers that depends on x and y alone is kept
  B          the three cube roots are followed one by one: three trees come next
  S          one root is followed further: one tree comes next
  L k        end: the followed root is excluded by the test k
  A k k k    end: all three roots are excluded at once
  K k        end: Q lies in a small disc and is excluded by the test k
Tests k: l, a, b, c, m, and p, which has four numbers of its own (line D)."""
import hashlib
import json
import lzma
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import numbers_of_a_node as N  # noqa: E402

DATA = os.path.join(os.path.dirname(HERE), 'data')
TEST = {'l': 0, 'a': 1, 'b': 2, 'c': 3, 'p': 4, 'm': 5}
CUT = {c: i for i, c in enumerate('wxyz')}
CUT_IN = {c: i for i, c in enumerate('0123')}
sys.setrecursionlimit(20000)


def nat(out, v):
    while v > 127:
        out.append(v & 127 | 128)
        v >>= 7
    out.append(v)


def whole(out, v):
    nat(out, 2 * v if v >= 0 else -2 * v - 1)


def signed(v):
    return '(%d)' % v if v < 0 else '%d' % v


def halves(b, k):
    m = (b[2 * k] + b[2 * k + 1]) // 2
    left, right = list(b), list(b)
    left[2 * k + 1] = m
    right[2 * k] = m
    return m, left, right


class Tree:
    """one theorem: walks through the shape and writes the byte stream of each piece"""

    def __init__(self, chart, shape, extra, fixes):
        self.chart, self.s, self.i, self.extra, self.x, self.fixes, self.top = chart, shape, 0, extra, 0, fixes, 0

    def sign(self):
        c = self.s[self.i]
        self.i += 1
        return c

    def more(self):
        v = self.extra[self.x]
        self.x += 1
        return v

    def test(self, out):
        k = self.sign()
        out.append(TEST[k])
        if k == 'p':
            for _ in range(4):
                whole(out, self.more())

    def node(self, b, root, out):
        """root = the root that is followed, or None at the top; returns the number of ends"""
        c = self.sign()
        if c in CUT_IN:
            out += bytes((2, CUT_IN[c]))
            _, left, right = halves(b, CUT_IN[c])
            return self.node(left, root, out) + self.node(right, root, out)
        if c == 'G':
            out.append(3)
            return self.node(b, root, out)
        if c == 'D' or c == 'Q':
            out.append(0 if c == 'D' else 1)
            return 1
        if c == 'K':
            out.append(8)
            nat(out, self.more())
            self.test(out)
            return 1
        out.append({'B': 4, 'S': 5, 'A': 6, 'L': 7}[c])
        if c in 'SL':
            q, y = N.next_one(root)
        else:
            q3 = self.chart.Q3(b)
            q, y = N.first(q3)
            if self.top in self.fixes:
                f = self.fixes[self.top]
                q, y = (q[0] + f[0], q[1] + f[1]), (y[0] + f[2], y[1] + f[3])
            self.top += 1
        for v in q + y:
            whole(out, v)
        if c == 'L':
            self.test(out)
            return 1
        if c == 'A':
            for _ in range(3):
                self.test(out)
            return 3
        if c == 'S':
            return self.node(b, N.cube_root(self.chart.Q3(b), q, y), out)
        return sum(self.node(b, r, out) for r in N.three(N.cube_root(q3, q, y)))

    def theorem(self, b, piece, name):
        """the proof term of the theorem: pieces, joined along the cuts"""
        c = self.s[self.i]
        if c in CUT:
            self.i += 1
            k = CUT[c]
            m, left, right = halves(b, k)
            l = self.theorem(left, piece, name)
            return '(boxClosed_split%d_%s %s %s rfl %s %s)' % (k, name, ' '.join(map(signed, b)), signed(m), l, self.theorem(right, piece, name))
        out = bytearray()
        n = self.node(b, None, out)
        return piece(b, n, out)


OPEN = ['open Smale6AllMasses.CaseIpB2.SheetS.TM2V2', 'open Smale6AllMasses.CaseIpB2.SheetS.TM2PV1', 'open Smale6AllMasses.CaseIpB2.C1ZeroV6', 'open Smale6AllMasses.CaseIpB2.SliceCkBase']
SETS = json.load(open(os.path.join(DATA, 'sets.json')))
CHARTS = {}


def chart_of(name):
    if name not in CHARTS:
        c = json.load(open(os.path.join(DATA, 'charts.json')))[name]
        CHARTS[name] = N.Chart(c['steps'], c['geometry'], c['q3'])
    return CHARTS[name]


def modules(s):
    """number of the module and its theorems, for a set"""
    k, T = None, []
    for l in lzma.open(os.path.join(DATA, s + '.xz'), 'rt'):
        a = l.rstrip('\n').split(' ')
        if a[0] == 'M':
            if k is not None:
                yield k, T
            k, T = int(a[1]), []
        elif a[0] == 'T':
            T.append((int(a[1]), [int(v) for v in a[2:10]], a[10], [], {}))
        elif a[0] == 'D':
            T[-1][3].extend(int(v) for v in a[1:])
        else:
            v = [int(x) for x in a[1:]]
            T[-1][4].update({v[i]: v[i + 1:i + 5] for i in range(0, len(v), 5)})
    yield k, T


def text(s, k, T):
    """the Lean text of module number k of the set s"""
    e = SETS[s]
    name, tag, chart = e['chart'], e['set'], chart_of(e['chart'])
    space = 'Smale6AllMasses.CaseIpB2.SliceBndDefs.' + name
    L = ['import CaseIpB2SliceBnd%sDefs_%s' % (name, e['definitions']), '', 'set_option autoImplicit false', 'set_option maxHeartbeats 0', 'set_option Elab.async false', '', 'namespace ' + space, ''] + OPEN + ['']
    for n, b, shape, extra, fixes in T:
        t, count, ends = Tree(chart, shape, extra, fixes), [0], [0]
        thm = '%s_%s_%d' % (e['piece'], tag, n)

        def piece(b, m, out):
            j = count[0]
            count[0] += 1
            ends[0] += m
            if e['words']:
                L.append('/-- piece %d: %d leaves, %d bytes. -/' % (j, m, len(out)))
            L.extend(['theorem %s_%d : BoxClosed_%s %s :=' % (thm, j, name, ' '.join(map(signed, b))), '  Exists.intro (decodeTree 0x%x) (by decide +kernel)' % int.from_bytes(out, 'little'), ''])
            return '%s_%d' % (thm, j)

        term = t.theorem(b, piece, name)
        assert t.i == len(shape) and t.x == len(extra)
        if e['words']:
            L.append('/-- module %d of %s trees %s: %d pieces, %d leaves. -/' % (n, e['words'], tag, count[0], ends[0]))
        else:
            L.append('/-- cover piece %d: %d leaves. -/' % (n, ends[0]))
        L.extend(['theorem %s_%s_%d : BoxClosed_%s %s :=' % (e['whole'], tag, n, name, ' '.join(map(signed, b))), '  ' + term, ''])
    return '\n'.join(L + ['end ' + space, '']) + e['end']


def module_name(s, k):
    return '%s_m%04d' % (SETS[s]['module'], k)


def find(m):
    for s, e in SETS.items():
        if m.startswith(e['module'] + '_m') and m[len(e['module']) + 2:].isdigit():
            for k, T in modules(s):
                if module_name(s, k) == m:
                    return s, k, T
    sys.exit('no module of this folder: ' + m)


def one(a):
    s, k, T, out = a
    t = text(s, k, T)
    if out:
        p = os.path.join(out, module_name(s, k) + '.lean')
        with open('%s.%d' % (p, os.getpid()), 'w') as f:
            f.write(t)
        os.replace(f.name, p)
    return module_name(s, k), hashlib.sha256(t.encode()).hexdigest()


def main():
    a = sys.argv[1:]
    if a == ['--list']:
        for s in SETS:
            for k, _ in modules(s):
                print(module_name(s, k))
    elif len(a) == 3 and a[0] == '--all' or len(a) == 2 and a[0] == '--sums':
        from multiprocessing import Pool
        out = a[1] if a[0] == '--all' else None
        if out:
            os.makedirs(out, exist_ok=True)
        with Pool(int(a[-1])) as p:
            for r in p.imap_unordered(one, ((s, k, T, out) for s in SETS for k, T in modules(s))):
                print('\t'.join(r), flush=True)
    elif len(a) == 2:
        os.makedirs(a[1], exist_ok=True)
        one(find(a[0]) + (a[1],))
    else:
        sys.exit(__doc__)


if __name__ == '__main__':
    main()
