"""pieces.py: the files of a cover by a tree of cuts, out of the first box and the tree.
A box has six intervals with whole numbers as ends. A tree is written in one row of signs, first the lower half of a cut, then the upper one: 0 .. 5 cut the interval with this number in two halves; k the box is closed by the tests of the
eight labels; r and one digit of base 16: closed by the region test with this number; p (in two covers only): here a tree of its own begins, a "hole"; the holes are numbered in the order of the row.
THE RULE. No file may hold more than MOST leaves (40, 24 or 12, by the cover). From the bottom up: where the two halves of a cut together have more, the larger one (the lower one when they are equal) becomes a piece of its own and counts as
one leaf, then, if need be, the other one. The pieces of a tree are numbered in the order of the row, one file a piece. A file has one of two forms: PLAIN, one theorem; or SPLIT: no theorem holds more than K = 8 leaves; from the top down the
piece is cut into parts until each has no more, every part is a theorem sub_<j>, and one term joins them to the theorem of the piece."""
import sys

sys.setrecursionlimit(100000)
K = 8
NAMES = ('a0', 'b0', 'a1', 'b1', 'a2', 'b2', 'a3', 'b3', 'a4', 'b4', 'a5', 'b5')
SPACE = 'Smale6AllMasses.CaseIpB2.NSVTreeD'; JOIN = 'Smale6AllMasses.CaseIpB2.NSVTreeSplit.split_okL'; CHECK = 'Smale6AllMasses.CaseIpB2.NSO2.TreeG.checkTreeG'
OPEN = '\nset_option autoImplicit false\nset_option maxHeartbeats 0\nset_option maxRecDepth 200000\n\nnamespace %s.%s\n\nopen Smale6AllMasses.CaseIpB2.NSO2.Tree\nopen Smale6AllMasses.CaseIpB2.NSO2.TreeG\n\n'


def halves(b, i):
    m = (b[2 * i] + b[2 * i + 1]) // 2
    return b[:2 * i + 1] + (m,) + b[2 * i + 2:], b[:2 * i] + (m,) + b[2 * i + 1:]


def box_text(b): return '({ %s } : Box6)' % ', '.join(['%s := %d' % x for x in zip(NAMES, b)])


class Tree:
    """a tree as a list of its nodes in the order of the row: sign, number, lower half, upper half, box; cut: the nodes at which a piece begins"""

    def __init__(self, code, box, most):
        self.most = most; self.sign, self.number, self.low, self.high, self.box = [], [], [], [], []; at = 0; todo = [(-1, 0, box)]
        while todo:
            above, side, b = todo.pop(); i = len(self.sign); d = code[at]; at += 1; n = 0
            if d == 'r': n = int(code[at], 16); at += 1
            elif d < '6': n = int(d); d = 's'
            self.sign.append(d); self.number.append(n); self.low.append(-1); self.high.append(-1); self.box.append(b)
            if above >= 0: (self.high if side else self.low)[above] = i
            if d == 's': u, v = halves(b, n); todo.append((i, 1, v)); todo.append((i, 0, u))
        if at != len(code): raise ValueError('signs behind the end of the tree')
        N = len(self.sign); size = [1] * N; self.cut = [d == 'p' for d in self.sign]
        for i in range(N - 1, -1, -1):
            if self.sign[i] != 's': continue
            l, r = self.low[i], self.high[i]; a = 1 if self.cut[l] else size[l]; b = 1 if self.cut[r] else size[r]
            while a + b > most:
                if a >= b and not self.cut[l]: self.cut[l] = True; a = 1
                elif not self.cut[r]: self.cut[r] = True; b = 1
                elif not self.cut[l]: self.cut[l] = True; a = 1
                else: break
            size[i] = a + b
        self.cut[0] = True; self.pieces = [i for i in range(N) if self.cut[i] and self.sign[i] != 'p']; self.place = {i: c for c, i in enumerate(self.pieces)}

    def term(self, i, top, left):
        """the tree below node i as Lean writes it; what begins another piece is .ext and goes to the list left"""
        if i != top and self.cut[i]: left.append(i); return '.ext'
        d = self.sign[i]
        if d == 'k': return '(.kill 255 .done)'
        if d == 'r': return '(.region %d)' % self.number[i]
        return '(.split %d %s %s)' % (self.number[i], self.term(self.low[i], top, left), self.term(self.high[i], top, left))

    def leaves(self, i, top, n):
        """n[x] = number of the leaves below x in the piece that begins at top"""
        n[i] = 0 if i != top and self.cut[i] else 1 if self.sign[i] != 's' else self.leaves(self.low[i], top, n) + self.leaves(self.high[i], top, n); return n[i]

    def list(self, left): return ', '.join(['(%s, 255)' % box_text(self.box[x]) for x in left])

    def parts(self, top, test):
        """the theorems sub_0, sub_1, .. of a piece, the term that joins them, the number of leaves of the largest one"""
        n = {}; self.leaves(top, top, n); subs = []; most = [0]

        def go(i, where):
            if n[i] <= K or self.sign[i] != 's' or i != top and self.cut[i]:
                left = []; t = self.term(i, top, left); j = len(subs); most[0] = max(most[0], n[i])
                subs.append('theorem sub_%d : %s Box6.lower Box6.upper (%s.boxCheck 0) %s.regionCheck %s 255 %s = (true, [%s]) := by decide +kernel\n' % (j, CHECK, test, test, where, t, self.list(left))); return 'sub_%d' % j
            a = go(self.low[i], '(Box6.lower %s %d)' % (where, self.number[i])); b = go(self.high[i], '(Box6.upper %s %d)' % (where, self.number[i]))
            return '(%s Box6.lower Box6.upper (%s.boxCheck 0) %s.regionCheck _ 255 %d _ _ _ _ _ %s %s rfl)' % (JOIN, test, test, self.number[i], a, b)

        return subs, go(top, box_text(self.box[top])), most[0]

    def text(self, name, c, form, words, test):
        """file number c of the tree. form: plain, split or hole (split, a tree with holes or of a hole); words: for the comment at its head; test: module and name space of the tests"""
        i = self.pieces[c]; left = []; t = self.term(i, i, left); n = t.count('.kill') + t.count('.region'); says = 'theorem chunk : %s.treeCheck 0 %s 255 %s = (true, [%s]) :=' % (test[1], box_text(self.box[i]), t, self.list(left))
        end = '\n\nend %s.%s\n\n#print axioms %s.%s.chunk\n' % (SPACE, name, SPACE, name)
        if form == 'hole': head = '/-\n  (2026-12-18): GENERATED by trip_tree_lean_v4.py (per-hole chunking, CH %d): %s, local chunk %d;\n  %d leaves + %d ext children, checker %s (%s)' % (self.most, words, c, n, len(left), test[0], test[1])
        else: head = '/-\n  (2026-12-17): GENERATED by trip_tree_lean_v%d.py from %s: cover chunk %d of %s,\n  %d leaves + %d ext children (chunks %s), checker %s (%s)' % (1 if form == 'plain' else 3, words[0], c, words[1], n, len(left), [self.place[x] for x in left][:20], test[0], test[1])
        if form == 'plain': return head + '.\n-/\nimport %s\n' % test[0] + OPEN % (SPACE, name) + says + ' by decide +kernel' + end
        subs, term, most = self.parts(i, test[1])
        return head + '; SPLIT PROOF: %d sub-theorems of <= %d leaves (largest %d) joined by\n  NSVTreeSplit_v1.split_okL; the chunk statement is the v2 one.\n-/\nimport %s\nimport NSVTreeSplit_v1\n' % (len(subs), K, most, test[0]) + OPEN % (SPACE, name) + '\n'.join(subs) + '\n' + says + '\n  ' + term + end

    def below(self):
        """for each piece the nodes that it leaves over, in the order of the row"""
        out = []
        for i in self.pieces:
            left = []; todo = [i]
            while todo:
                x = todo.pop()
                if x != i and self.cut[x]: left.append(x)
                elif self.sign[x] == 's': todo.append(self.high[x]); todo.append(self.low[x])
            out.append(left)
        return out

    def holes(self):
        """the places p in the order of the row: (box, way from the top: L lower half, R upper half)"""
        way = {0: ''}; out = []
        for i, d in enumerate(self.sign):
            w = way.pop(i)
            if d == 's': way[self.low[i]] = w + 'L'; way[self.high[i]] = w + 'R'
            elif d == 'p': out.append((self.box[i], w))
        return out
