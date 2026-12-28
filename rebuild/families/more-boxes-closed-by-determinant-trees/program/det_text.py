"""Writes the Lean texts of more boxes that are closed by determinant trees (modules WSPSKite.*).

    python3 -I -B det_text.py MODULE OUT          -> OUT/<path of the module>.lean
    python3 -I -B det_text.py --table K OUT       -> all texts of table K
    python3 -I -B det_text.py --sums A B          -> nothing is written; module TAB SHA-256 of every text of the tables A .. B - 1
    python3 -I -B det_text.py --list              -> the names of all modules

A table holds the texts with marks in the place of every tree and of every shrunken box, and for each tree a short code: how the box is cut and which tests
are taken.  The code of a tree, from the root on:
  s  cut in the middle of the longest side, two trees      S<side>  the same with another side
  c  shrink the box to the part where the determinant can vanish, one tree      C<eight ends>;  the same with these ends
  z  the determinant cannot vanish        o<p>  the distance p is too long        l  the multiplier is too small        g<p>  a sign at the pair p
  t <ref> <j>  one term outweighs the others        p  sizes alone        d <ref> <m or n> <parts> .  the 8 x 8 test
  m <ref><near><perm>[w<ee>]  the 8 x 8 test where one point lies close to the centre of mass (w<ee>: the scale in the matrix is 2^ee, not 2^24)        v  a tree of the first kind inside one of the second
  <ref>  = the mass that the others are compared with, and for each mass the point used (e<k> in front, also behind l, g, p: the equation for the multiplier, if not the usual one)
  parts of d:  r<iii><perm>[l]  a combination of signs (0 .. 127), an order of the points, l = the finer estimate
               k<iii><ref><m or n>[B<eight ends>;]( - or r<perm>[l] )  the same on a smaller box
All numbers of the trees are computed from the box (witness.py)."""
import bisect
import hashlib
import json
import lzma
import math
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.setrecursionlimit(20000)
import witness as W  # noqa: E402

DATA = os.path.join(os.path.dirname(HERE), 'data')
NEXT = '\n@@@\n'
IV = r'\(IIvl\.mk (\(-\d+\)|\d+) (\(-\d+\)|\d+)\)'
BOX = r'Box4\.mk ' + ' '.join([IV] * 4)
MARK = re.compile(r'@[TWVKX]@')
OK = re.compile(r'theorem ok\d+ : (?:checkDet8Tree|BoxOK) (\d+) \(' + BOX + r'\)|theorem \S+ : Exists fun t => check(?:Det8|Dom)Tree (\d+) \(' + BOX + r'\) t = true|^kdom \S+ (\d+) \(' + BOX + r'\)', re.M)
CUT = re.compile(r'exists_checkContract(?:D8|Dom) (\d+) \(' + BOX + r'\) $')
OF = re.compile(r'BoxOK (\d+) \(' + BOX + r'\) := boxOK_of_contract \(w := $')
NEXT_OF = re.compile(r'theorem p\d+ : checkDet8Tree (\d+) \(' + BOX + r'\)')


def fi(x):
    return '(%d)' % x if x < 0 else str(x)


def tm(t):
    return '(Tm4.mk %s %s %s %s %s %s)' % tuple(map(fi, t))


def ctm(z):
    return '(CTm4.mk %s %s)' % (tm(z[0]), tm(z[1]))


def box_text(b):
    return 'Box4.mk ' + ' '.join('(IIvl.mk %s %s)' % (fi(x), fi(y)) for x, y in b)


def six(name, w):
    return '%s.mk %s' % (name, ' '.join(map(tm, w)))


def box_of(g):
    v = [int(x.strip('()')) for x in g]
    return tuple((v[2 * i], v[2 * i + 1]) for i in range(4))


def named(m):
    """row and box of a statement"""
    g = [x for x in m.groups() if x is not None]
    return int(g[0]), box_of(g[1:])


NO_R5, NO_CZ = '(%s)' % six('Ir5Wit6', [W.ZERO] * 6), ' '.join([ctm(W.CZERO)] * 4)
NO_MATRIX = '(Mat8.mk %s)' % ' '.join(['(Vec8.mk %s)' % ' '.join(['(CInt.mk 0 0)'] * 8)] * 8)


class Tree:
    """text of a tree out of its code"""
    def __init__(self, code, second=False):
        self.code, self.at, self.second = code, 0, second

    def take(self, n=1):
        x = self.code[self.at:self.at + n]
        self.at += n
        return x

    def look(self, x):
        if self.code[self.at:self.at + 1] == x:
            self.at += 1
            return True
        return False

    def ends(self):
        j = self.code.index(';', self.at)
        v = [int(x) for x in self.code[self.at:j].split(',')]
        self.at = j + 1
        return tuple((v[2 * i], v[2 * i + 1]) for i in range(4))

    def multiplier(self, p):
        eq, p.lam_ = p.lam(int(self.take()) if self.look('e') else None)
        return '(LamWit.mk (%s) %d %s)' % (six('Ir3Wit6', p.r3), eq, tm(p.lam_))

    def ref(self, p):
        x = self.multiplier(p)
        k, ix = int(self.take()), [int(x) for x in self.take(4)]
        rs, inv = p.masses(k, ix, p.lam_)
        return '(RefMassWit.mk %s %d %d %d %d %d %s %s)' % (x, k, *ix, ' '.join(map(tm, rs)), tm(inv))

    def roots(self, p):
        """1 / sqrt of the four complex distances, and with m the numbers for the matrix"""
        z = p.from_centre()
        p.y = tuple(W.inverse_root(x) for x in z)
        p.ip = W.products([W.cmul((p.m[k], W.ZERO), p.y[k]) for k in range(4)])
        t = ' '.join(map(ctm, p.y))
        if self.take() == 'n':
            return t, '%s %s' % (tm(W.ZERO), NO_R5), NO_CZ
        p.ilam, p.r5 = W.quotient(W.ONE, p.lam_), tuple(W.power(r, 1) for r in p.r2)
        p.yz = tuple(W.cquotient(p.y[k], z[k]) for k in range(4))
        return t, '%s (%s)' % (tm(p.ilam), six('Ir5Wit6', p.r5)), ' '.join(map(ctm, p.yz))

    def part(self, p, i):
        """one combination of signs"""
        perm = int(self.take())
        fine = 'true' if self.look('l') else 'false'
        _, im = W.signed(p.ip, i)
        r = W.quotient(im, W.length(p.ip, i))
        if W.hi(r) <= 0:
            return 'SurvRumpWit.mk %d %d %s 1 1 %s %s %s %s' % (i, perm, tm(r), ctm(W.CZERO), ctm(W.CZERO), NO_MATRIX, fine)
        sc = max(1, int(round(W.S / math.hypot(1.0, r[0] * W.I)))) if W.SHARP else int(round(W.S / max(1.0, abs(r[0] * W.I))))
        a, b = W.SIGNS[i]
        bn = []
        for k in range(4):
            x, y = b[k] * sc, -a[k] * sc * r[0] // W.S
            u, v = p.yz[k][0][0], p.yz[k][1][0]
            bn.append((x * u // W.S - y * v // W.S, x * v // W.S + y * u // W.S))
        w1, w2 = self.weights_of(p, perm)
        c = [complex(x * W.I, y * W.I) for x, y in bn]
        if W.SHARP:
            g, h, _, f = W.PERMS[perm]
            u, v = W.centre(w1), W.centre(w2)
            d = c[g] - c[h]
            big = max(map(W.size, (u * c[g] + v * c[h], d, p.m[f][0] * W.I * c[f], u * v * d)))
        else:
            big = max(map(W.size, c))
        cb = max(1, min(W.S * 64, int(round(W.S / max(big, 1e-6)))))
        return 'SurvRumpWit.mk %d %d %s %s %s %s %s %s %s' % (i, perm, tm(r), fi(sc), fi(cb), ctm(w1), ctm(w2), self.inverse(p, perm, w1, w2, bn, cb), fine)

    def weights_of(self, p, perm):
        g, h = W.PERMS[perm][:2]
        A, B = (p.m[g], W.ZERO), (p.m[h], W.ZERO)
        return W.cquotient(A, W.cadd(A, B)), W.cquotient(B, W.cadd(A, B))

    def inverse(self, p, perm, w1, w2, bn, cb):
        c = [x[0] for x in p.x]
        m = W.matrix(perm, [x[0] for x in p.m], ((0, 0), (W.S, 0), (c[0], c[1]), (c[2], c[3])), W.MINUS.get(p.row, ()), p.ilam[0], [x[0] for x in p.r3],
                     [x[0] for x in p.r5], (w1[0][0], w1[1][0]), (w2[0][0], w2[1][0]), bn, cb)
        return '(Mat8.mk %s)' % ' '.join('(Vec8.mk %s)' % ' '.join('(CInt.mk %s %s)' % (fi(int(round(x.real * W.S))), fi(int(round(x.imag * W.S)))) for x in r)
                                         for r in W.inverse8(m))

    def near(self, p):
        """the test where one point lies close to the centre of mass"""
        x = self.ref(p)
        k, perm, z = int(self.take()), int(self.take()), p.from_centre()
        scale = 1 << int(self.take(2)) if self.look('w') else W.S
        far = W.cmost(z[k]) ** 3 * W.S2
        es = [0 if j == k else W.root_up(-(-far // W.least(z[j]) ** 3)) for j in range(4)]
        p.ilam, p.r5 = W.quotient(W.ONE, p.lam_), tuple(W.power(r, 1) for r in p.r2)
        w1, w2 = self.weights_of(p, perm)
        inv = self.inverse(p, perm, w1, w2, [(W.S, 0) if j == k else (0, 0) for j in range(4)], scale)
        return 'DomTree.leafDomDet8 (DomDet8Wit.mk %s %s (%s) %d %d %d %s %s %s %s)' % (
            x, tm(p.ilam), six('Ir5Wit6', p.r5), k, perm, scale, ctm(w1), ctm(w2), inv, ' '.join(map(fi, es)))

    def commands(self, row, b, out):
        """the same tree as a list of commands, the parts of a box before the box itself"""
        k = self.code[self.at]
        if k in 'sS':
            self.at += 1
            a, left, right = self.halves(k, b)
            self.commands(row, left, out)
            self.commands(row, right, out)
            out.append('DomCmd.split %d' % a)
        elif k in 'cC':
            self.at += 1
            p = W.Place(row, W.clamp(row, b))
            new = W.shrink(p.box, p.determinant()) if k == 'c' else self.ends()
            self.commands(row, new, out)
            out.append('DomCmd.contract (%s) (%s)' % (six('Ir3Wit6', p.r3), box_text(new)))
        else:
            out.append('DomCmd.leaf (%s)' % self.node(row, b, True))
        return out

    def halves(self, k, b):
        a = max(range(4), key=lambda i: b[i][1] - b[i][0]) if k == 's' else int(self.take())
        m = (b[a][0] + b[a][1]) // 2
        left, right = list(b), list(b)
        left[a], right[a] = (b[a][0], m), (m, b[a][1])
        return a, tuple(left), tuple(right)

    def node(self, row, b, dom=False):
        k, kind = self.take(), 'DomTree' if dom else 'Det8Tree'
        if k == 'v':
            return 'DomTree.ofV1 (%s)' % self.node(row, b)
        if k in 'sS':
            a, left, right = self.halves(k, b)
            x = self.node(row, left, dom)
            return '%s.split %d (%s) (%s)' % (kind, a, x, self.node(row, right, dom))
        p = W.Place(row, W.clamp(row, b))
        if k in 'cC':
            new = W.shrink(p.box, p.determinant()) if k == 'c' else self.ends()
            return '%s.contractDzDet (%s) (%s) (%s)' % (kind, six('Ir3Wit6', p.r3), box_text(new), self.node(row, new, dom))
        if k == 'm':
            return self.near(p)
        return 'DomTree.ofV1 (%s)' % self.leaf(k, p) if dom else self.leaf(k, p)

    def leaf(self, k, p):
        if k == 'z':
            return 'Det8Tree.leafDzDet (%s)' % six('Ir3Wit6', p.r3)
        if k == 'o':
            return 'Det8Tree.leafO %d' % int(self.take())
        if k == 'l':
            return 'Det8Tree.leafDzLam %s' % self.multiplier(p)
        if k == 'g':
            x = self.multiplier(p)
            return 'Det8Tree.leafDzSign %s %d' % (x, int(self.take()))
        if k == 't':
            return 'Det8Tree.leafRefT1 (RefT1Wit.mk %s %s)' % (self.ref(p), self.weights(p))
        if k == 'p':
            return 'Det8Tree.leafPhiRef (PhiRefWit.mk %s)' % self.sizes(p)
        if k != 'd':
            raise ValueError(k)
        t = [self.ref(p), *self.roots(p)]
        first, second = [], []
        while not self.look('.'):
            i = None
            if self.look('r'):
                i = int(self.take(3))
                first.append(self.part(p, i))
            else:
                self.take()
                i = int(self.take(3))
                eq = self.at
                new = self.ends_after(p, i)
                self.at = eq
                q = W.Place(p.row, new)
                x = '%d (%s) %s' % (i, box_text(new), self.ref(q))
                y, z, v = self.roots(q)
                x += ' %s %s %s' % (z, y, v)
                if self.look('B'):
                    self.ends()
                o = 'Option.' if self.second else ''
                second.append('SurvContractWit.mk %s %s' % (x, o + 'none' if self.look('-') else '(%ssome (%s))' % (o, self.part(q, i)) if self.look('r') else 1 // 0))
        if self.second:
            first, second = ['(%s)' % x for x in first], ['(%s)' % x for x in second]
        return 'Det8Tree.leafDet8 (Det8LeafWit.mk %s [%s] [%s])' % (' '.join(t), ', '.join(first), ', '.join(second))

    def ends_after(self, p, i):
        """the smaller box of a part k: by the rule, or as it stands in the code behind B"""
        m = re.compile(r'(?:e\d)?\d{5}[mn]B').match(self.code, self.at)
        if m:
            self.at = m.end()
            return self.ends()
        return W.shrink(p.box, W.signed(p.ip, i)[0])

    def weights(self, p):
        j, z2 = int(self.take()), [W.add(W.sq(u), W.sq(v)) for u, v in p.from_centre()]
        us, vs = [], []
        for t in z2:
            u = (W.root_down(max(0, W.lo(t)) * W.S), W.root_up(W.hi(t) * W.S))
            us += u
            vs += [W.root_down(u[0] * W.S), W.root_up(u[1] * W.S)]
        w = [W.lo(p.m[j]) * W.S // vs[2 * j + 1]] + [0 if k == j else W.up(max(0, W.hi(p.m[k])) * W.S, vs[2 * k]) for k in range(4)]
        return ' '.join(map(fi, [j] + us + vs + w))

    def sizes(self, p):
        front, S = self.multiplier(p), W.S
        lo, hi = W.cube_root_down(max(S, W.lo(p.lam_)) * W.S2), W.cube_root_up(W.hi(p.lam_) * W.S2)
        lo = max(S, lo)
        rs, ws, S2, S3, S4 = [], [], W.S2, W.S3, W.S4
        for k in range(6):
            a, b = W.root_down(max(0, W.lo(p.r2[k])) * S), W.root_up(min(S, W.hi(p.r2[k])) * S)
            rs += [a, b]
            if k not in W.MINUS.get(p.row, ()):
                d, e = S4 + hi * a * S2 + hi * hi * a * a, S4 + lo * b * S2 + lo * lo * b * b
                ws += [a * a * S3 // d, (b * b * S3 + e - 1) // e]
            else:
                u, v = lo * a // S, W.up(hi * b)
                x, y = S2 - u * S + u * u, S2 - v * S + v * v
                d, e = max(x, y), W.THREE_Q_S2 if 2 * u <= S <= 2 * v else min(x, y)
                ws += [a * a * S // d, (b * b * S + e - 1) // e]
        return '%s %s' % (front, ' '.join(map(fi, rs + [lo, hi] + ws)))


def box_at(boxes, text, at):
    """row and box of the tree that stands at this place"""
    k = bisect.bisect_right([b[0] for b in boxes], at)
    return boxes[k if text.endswith(' : Det8Tree := ', 0, at) else k - 1][1:]


def fill(text, codes, second=False):
    """the marks of a text replaced: @T@ a tree, its box stands in the theorem in front of it, or in the next one behind a definition; @W@ and @V@ the witness and the new box of a shrinking,
    the old box stands before the mark or in the next theorem"""
    boxes = [(m.start(), *named(m)) for m in OK.finditer(text)]
    W.use(24 if second else 30)
    out, last = [], 0
    for m, c in zip(MARK.finditer(text), codes):
        out.append(text[last:m.start()])
        last = m.end()
        if m.group() in ('@T@', '@K@'):
            t, (row, b) = Tree(c, second), box_at(boxes, text, m.start())
            if m.group() == '@T@':
                out.append(t.node(row, b, text.rfind('checkDomTree', 0, m.start()) > text.rfind('checkDet8Tree', 0, m.start())))
            else:
                x = t.commands(row, b, [])
                out.append('[%s]' % ', '.join('[%s]' % ', '.join(x[i:i + 16]) for i in range(0, len(x), 16)))
            if t.at != len(c):
                raise ValueError('something left of a code')
        else:
            at = max(0, m.start() - 400)
            g = NEXT_OF.search(text, m.end()) if m.group() == '@V@' else (OF if m.group() == '@W@' else CUT).search(text, at, m.start())
            p = W.Place(int(g.group(1)), W.clamp(int(g.group(1)), box_of(g.groups()[1:])))
            new = W.shrink(p.box, p.determinant()) if c == '' else Tree(c).ends()
            r3 = six('Ir3Wit6', p.r3)
            out.append('(%s) (%s)' % (box_text(new), r3) if m.group() == '@X@' else '%s%s%s' % (r3, ') (newBox := ' if m.group() == '@W@' else ') (', box_text(new)))
    return ''.join(out) + text[last:]


def read_table(k):
    with lzma.open(os.path.join(DATA, 'tables', '%04d.xz' % k), 'rt', encoding='utf-8', newline='\n') as f:
        head, codes, texts = f.read().split('\n', 2)
    return json.loads(head), codes.split(' '), texts.split(NEXT)


def texts_of(k, only=None):
    head, codes, texts = read_table(k)
    at = 0
    for m, n, s, t in zip(head['names'], head['marks'], head['sums'], texts):
        if only is None or m == only:
            yield m, fill(t, codes[at:at + n], small(m)), s
        at += n


def small(m):
    """the texts at scale 2^24; the files R0ApH_.._D9.. and R0KhD.. have 2^30"""
    return not re.match(r'WSPSKite\.R0(ApH_\d+_\d+_\d+_\d+_D9|KhD)', m)


def index():
    return [l.rstrip('\n').split('\t') for l in open(os.path.join(DATA, 'index.tsv')) if l[0] != '#']


def main(a):
    if a == ['--list']:
        for k, _, _, _ in index():
            print('\n'.join(read_table(int(k))[0]['names']))
        return 0
    if a[0] == '--sums':
        for k in range(int(a[1]), int(a[2])):
            for m, t, _ in texts_of(k):
                print(m, hashlib.sha256(t.encode()).hexdigest(), sep='\t', flush=True)
        return 0
    if a[0] == '--table':
        found = texts_of(int(a[1]))
    else:
        first = [l[1] for l in index()]
        found = texts_of(max(0, bisect.bisect_right(first, a[0]) - 1), a[0])
    n = bad = 0
    for m, t, s in found:
        p = os.path.join(a[-1], m.replace('.', '/') + '.lean')
        os.makedirs(os.path.dirname(p), exist_ok=True)
        q = '%s.part%d' % (p, os.getpid())            # under a name of its own first, then renamed in one step
        with open(q, 'w', encoding='utf-8', newline='\n') as f:
            f.write(t)
        os.replace(q, p)
        n += 1
        if hashlib.sha256(t.encode()).hexdigest()[:8] != s:
            bad += 1
            print('other last digits than the published text: ' + m, file=sys.stderr)
    if n == 0:
        sys.exit('no such module')
    return 3 if bad else 0


if __name__ == '__main__':
    if len(sys.argv) not in (2, 3, 4) or sys.argv[1] in ('-h', '--help'):
        sys.exit(__doc__)
    sys.exit(main(sys.argv[1:]))
