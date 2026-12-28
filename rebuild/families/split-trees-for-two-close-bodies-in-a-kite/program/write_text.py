#!/usr/bin/env python3
"""write_text.py: the Lean texts HAL1L1.*, out of the tables in data/ and the numbers that numbers.py computes.
  write_text.py MODULE OUT          one text, written to OUT/<path of the module>.lean
  write_text.py --all OUT LANES     all texts
  write_text.py --sums LANES        no texts, only the SHA-256 of each (module TAB sum), to standard output
  write_text.py --list              the names of all modules
Only the standard library of Python (3.9 or later) is used."""
import sys, os, lzma, hashlib, math, multiprocessing
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import numbers_of_leaves as N
DATA = HERE + '/../data/'; S = N.S; NS = 'HAL1L1.C14.'
Q = Fr(1732050807568877, 10 ** 15); QLO, QHI = Q - Fr(1, 10 ** 14), Q + Fr(1, 10 ** 14)
B, C = (Fr(-8), Fr(8)), (Fr(0), Fr(5, 16))
RECT = {'rp': ('rp', B, (Fr(1), Fr(8))), 'pt': ('pp', B, (Fr(5, 16), Fr(1))), 'b1': ('pp', (Fr(-8), Fr(-33, 16)), C), 'nsm': ('pp', (Fr(-33, 16), Fr(-23, 16)), C), 'b2': ('pp', (Fr(-23, 16), Fr(-5, 16)), C),
        'ns0': ('pp', (Fr(-5, 16), Fr(5, 16)), C), 'b3': ('pp', (Fr(5, 16), Fr(23, 16)), C), 'nsp': ('pp', (Fr(23, 16), Fr(33, 16)), C), 'b4': ('pp', (Fr(33, 16), Fr(8)), C),
        'rpA_p': ('rp', (Fr(-8), Fr(27, 8)), (Fr(1), Fr(8))), 'rpB_p': ('rp', (Fr(29, 8), Fr(8)), (Fr(1), Fr(8))), 'rpC_p': ('rp', (Fr(27, 8), Fr(29, 8)), (Fr(1), Fr(23, 8))),
        'rpD_p': ('rp', (Fr(27, 8), Fr(29, 8)), (Fr(25, 8), Fr(8))), 'rpS_p': ('rp', (Fr(27, 8), Fr(29, 8)), (Fr(23, 8), Fr(25, 8))),
        'rpA_m': ('rp', (Fr(-8), Fr(-29, 8)), (Fr(1), Fr(8))), 'rpB_m': ('rp', (Fr(-27, 8), Fr(8)), (Fr(1), Fr(8))), 'rpC_m': ('rp', (Fr(-29, 8), Fr(-27, 8)), (Fr(1), Fr(23, 8))),
        'rpD_m': ('rp', (Fr(-29, 8), Fr(-27, 8)), (Fr(25, 8), Fr(8))), 'rpS_m': ('rp', (Fr(-29, 8), Fr(-27, 8)), (Fr(23, 8), Fr(25, 8)))}      # rectangle of W: signs of two square roots, range of the real part, range of the imaginary part
HEAD = ['set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option Elab.async false', '']


def li(x): return '(Int.ofNat (nat_lit %d))' % x if x >= 0 else '(Int.negSucc (nat_lit %d))' % (-x - 1)
def rl(v): return '(%d : ℝ)' % v.numerator if v.denominator == 1 else '((%d : ℝ) / %d)' % (v.numerator, v.denominator)
def units(v): return int(v * S)


def interval(lo, hi): return units((lo + hi) / 2), math.ceil((hi - lo) / 2 * S) + 2


class Cell:
    """one cell: a rectangle of W, an octave 2^-k <= x3 <= 2^(1-k), signs; the tiles (boxes of x3 and t) and the split tree of each"""
    def __init__(self, line):
        self.name, self.version, self.most, self.kind, bits, trees, near = line.rstrip('\n').split('\t'); self.most = int(self.most); self.old = self.version == '1'
        a = self.name.split('_'); self.fam, self.signs, self.rect, self.k = a[0], a[1], '_'.join(a[2:-1]), int(a[-1][1:]); br, (self.XA, self.XB), (self.YA, self.YB) = RECT[self.rect]
        self.template = 'HAL1L1.%s.%s_%s_%s' % (self.kind, self.fam, self.signs, br); self.new = self.kind == 'T15m'; self.x = Fr(1, 2 ** self.k); self.whole = tuple(units(v) for v in (self.XA, self.XB, self.YA, self.YB))
        self.tiles = []; self.trees = trees.split(' '); self.near = {}; it = iter(bits)
        for p in near.split(): i, n, q = p[:-1].split('/'); self.near.setdefault((int(i), int(n)), {})[int(q)] = 1 if p[-1] == '+' else -1
        def go(a, b, c, d):      # the box a <= x3 <= b, c <= t <= d: empty (t is less than x3), a tile, or cut in halves along the side that is longer, t before x3
            if c >= b: return ('empty',)
            if next(it) == '1': self.tiles.append((a, b, c, d)); return ('tile', len(self.tiles) - 1)
            if d - c >= b - a: m = (c + d) / 2; return ('t', m, go(a, b, c, m), go(a, b, m, d))
            m = (a + b) / 2; return ('x3', m, go(a, m, c, d), go(m, b, c, d))
        self.shape = go(self.x, 2 * self.x, Fr(0), 2 * self.x); assert len(self.tiles) == len(self.trees), self.name
        self.pieces()

    def pieces(self):
        """trees with more than `most` leaves are taken apart into subtrees; the pieces are shared out to files in order"""
        self.top = {}; pieces = []
        for i, bits in enumerate(self.trees):
            t = self.tree(bits); n = [0]
            def cut(t):
                if self.old or t[-1] <= self.most: n[0] += 1; pieces.append((i, n[0] - 1, t)); return ('C', n[0] - 1)
                return (t[0], t[1], cut(t[2]), cut(t[3]))
            self.top[i] = cut(t)
        self.parts = []; cur = []; m = 0
        for p in pieces:
            if cur and m + p[2][-1] > self.most: self.parts.append(cur); cur = []; m = 0
            cur.append(p); m += p[2][-1]
        if cur: self.parts.append(cur)

    def tree(self, bits):
        """leaf: ('L', number, rectangle, 1); inner node: (axis, middle, left, right, rectangle, number of leaves); cut in halves along the side that is longer against the whole"""
        it = iter(bits); n = [0]; sx = self.whole[1] - self.whole[0]; sy = self.whole[3] - self.whole[2]
        def go(a, b, c, d):
            if next(it) == '1': n[0] += 1; return ('L', n[0] - 1, (a, b, c, d), 1)
            if (b - a) * sy >= (d - c) * sx: m = (a + b) // 2; l, r = go(a, m, c, d), go(m, b, c, d); return ('X', m, l, r, (a, b, c, d), l[-1] + r[-1])
            m = (c + d) // 2; l, r = go(a, b, c, m), go(a, b, m, d); return ('Y', m, l, r, (a, b, c, d), l[-1] + r[-1])
        t = go(*self.whole); assert next(it, None) is None; return t

    def constants(self, i):
        a, b, c, d = self.tiles[i]; return [interval(a, b), interval(c, d)] + [(0, S + 2)] * 4 + [interval(QLO, QHI)]

    def cs(self, i): return 'noncomputable def cs : List (Int × Int) := [%s]' % ', '.join('(%s, %s)' % (li(c), li(e)) for c, e in self.constants(i))

    def leaves(self, i, t):
        """the leaves of a piece in order: rectangle and packed number"""
        run, tests = program(self.template); iv = self.constants(i); out = []
        def go(t):
            if t[0] != 'L': go(t[2]); go(t[3]); return
            r = N.leaf(run, tests, t[2], iv, self.near.get((i, t[1])))
            if r is None: raise ValueError('no test holds on a leaf of %s' % self.name)
            out.append((t[2], N.packed(*r)))
        go(t); return out

    # ------------------------------------------------------------------ texts
    def definitions(self):
        n = NS + self.name + '_D'; o = ['import HAL1L1.RegKitV2', 'import ' + self.template] + HEAD
        o += ['/-! # %s (hpAL1L1, generated by tools/emit_cell_v3.py): ival constants and programs of the %d tiles of cell %s. -/' % (n, len(self.tiles), self.name), '', 'namespace ' + NS + self.name, 'open Collar1.Eng Collar1.Eng3 HAL1L1.RegKitV2']
        for i in range(len(self.tiles)): o += ['namespace T%d' % i, self.cs(i), 'noncomputable def prog : List Op := setIvals %s.P0 cs' % self.template, 'end T%d' % i]
        return o + ['end ' + NS + self.name]

    def piece(self, prog, i, t, tree, ok):
        """list of leaves, one theorem for each, the tree put together and its theorem"""
        lv = self.leaves(i, t); T = self.template; o = ['noncomputable def D : List Nat := [\n  %s]' % ',\n  '.join(str(n) for b, n in lv)]; first = [0]
        o += ['theorem c%d : checkTreeP %s %s.test %s %s %s %s (leafK (D.getD %d 0)) = true := by decide +kernel' % ((q, prog, T) + tuple(li(x) for x in b) + (q,)) for q, (b, n) in enumerate(lv)]
        def both(t):
            if t[0] == 'L': first[0] += 1; return '(leafK (D.getD %d 0))' % (first[0] - 1), 'c%d' % (first[0] - 1)
            (a, b), (c, d) = both(t[2]), both(t[3]); return '(PTree.split%s %s %s %s)' % (t[0], li(t[1]), a, c), '(checkTreeP_split%s %s %s)' % (t[0], b, d)
        a, b = both(t); box = t[2] if t[0] == 'L' else t[4]
        return o + ['noncomputable def %s : PTree := %s' % (tree, a), 'theorem %s : checkTreeP %s %s.test %s %s %s %s %s = true :=\n  %s' % ((ok, prog, T) + tuple(li(x) for x in box) + (tree, b))]

    def part(self, j):
        n = '%s%s_P%d' % (NS, self.name, j); part = self.parts[j]; m = sum(t[-1] for i, c, t in part)
        if self.old:
            o = ['import HAL1L1.PackLeafV1', 'import HAL1L1.RegKitV2', 'import HAL1L1.BandTileV1', 'import ' + self.template] + HEAD
            o += ['/-! # %s (hpAL1L1, generated by tools/emit_cell_v1.py): band_v14 tile certificates of cell %s, part %d' % (n, self.name, j), '(%d tiles, %d leaves, packed).  Standard axioms only. -/' % (len(part), m), '',
                  'namespace ' + NS + self.name, 'open Collar1.Eng Collar1.Eng3 HAL1L1.PrefixTreeV1 HAL1L1.PackLeafV1 HAL1L1.RegKitV2 HAL1L1.BandTileV1', '']
            for i, c, t in part: o += ['namespace T%d' % i, self.cs(i), 'noncomputable def prog : List Op := setIvals %s.P0 cs' % self.template] + self.piece('prog', i, t, 'tree', 'tree_ok') + self.outcome(i, 'prog', 'cs') + ['end T%d' % i, '']
            return o + ['end ' + NS + self.name]
        o = ['import %s%s_D' % (NS, self.name), 'import HAL1L1.PackLeafV1'] + HEAD
        o += ['/-! # %s (hpAL1L1, generated by tools/emit_cell_v3.py): %d subtree chunks of cell %s (%d leaves, packed).' % (n, len(part), self.name, m), 'Standard axioms only. -/', '', 'namespace ' + NS + self.name, 'open Collar1.Eng Collar1.Eng3 HAL1L1.PrefixTreeV1 HAL1L1.PackLeafV1']
        for i, c, t in part: o += ['namespace T%d.K%d' % (i, c)] + self.piece('%s%s.T%d.prog' % (NS, self.name, i), i, t, 'sub', 'ok') + ['end T%d.K%d' % (i, c)]
        return o + ['end ' + NS + self.name]

    def outcome(self, i, prog, cs):
        """what the tree of a tile gives: one of the conclusions of the template at every point of the tile"""
        T = self.template; xa, xb, ya, yb = (li(v) for v in self.whole); V = 'X Y x3 t w0r w0i w1r w1i q'; R = '((%s : Int) : ℝ) / ((SE : Int) : ℝ)'; w2 = self.fam == 'W2'
        out = 'HAL1L1.BandV15mV1.OutW2V15m' if self.new else 'HAL1L1.BandOutV13.OutW2V13' if w2 else 'HAL1L1.BandOutW3V13.OutW3V13'; on = 'HAL1L1.BandAsmV2.OutcomeOnW2m' if self.new else 'HAL1L1.BandAsmV1.OutcomeOn' + self.fam
        o = ['theorem outcome (%s : ℝ)' % V, '    (hX1 : %s ≤ X) (hX2 : X ≤ %s)' % (R % xa, R % xb), '    (hY1 : %s ≤ Y) (hY2 : Y ≤ %s)' % (R % ya, R % yb), '    (hiv : IvalsIn %s [x3, t, w0r, w0i, w1r, w1i, q]) : %s %s.tp %s := by' % (cs, out, T, V),
             '  have hok : ivalsOf %s = %s := by decide +kernel' % (prog, cs), '  have hivOK : IvalOK %s [x3, t, w0r, w0i, w1r, w1i, q] := ivalOK_of_ivalsIn %s _ (by rw [hok]; exact hiv)' % (prog, prog),
             '  have hd := checkTreeP_sound_evalR %s %s.test _ hivOK tree _ _ _ _ tree_ok X Y hX1 hX2 hY1 hY2' % (prog, T), '  have hp : %s = setIvals %s.P0 %s := rfl' % (prog, T, cs), '  rw [hp, evalR_setIvals] at hd', '  exact %s.out %s hd' % (T, V),
             'theorem outcomeOn : %s %s.tp %s := by' % (on, T, ' '.join(rl(v) for v in self.tiles[i] + (self.XA, self.XB, self.YA, self.YB, QLO, QHI))), '  intro %s hX1 hX2 hY1 hY2 hx1 hx2 ht1 ht2 h0r h0i h1r h1i hq1 hq2' % V]
        o += ['  have %s : %s = %s := by norm_num [SE]' % (n, R % v, rl(s)) for n, v, s in (('eXA', xa, self.XA), ('eXB', xb, self.XB), ('eYA', ya, self.YA), ('eYB', yb, self.YB))]; e = '(by norm_num [SE]) (by norm_num [SE])'
        return o + ['  refine outcome %s (by rw [eXA]; exact hX1) (by rw [eXB]; exact hX2) (by rw [eYA]; exact hY1)' % V, '    (by rw [eYB]; exact hY2) ?_', '  unfold ' + cs, '  simp only [IvalsIn]', '  exact ⟨ival_le _ _ _ _ _ hx1 hx2 %s,' % e, '    ival_le _ _ _ _ _ ht1 ht2 %s,' % e,
                    '    ival_le_abs _ _ _ h0r %s, ival_le_abs _ _ _ h0i %s,' % (e, e), '    ival_le_abs _ _ _ h1r %s, ival_le_abs _ _ _ h1i %s,' % (e, e), '    ival_le _ _ _ _ _ hq1 hq2 %s, trivial⟩' % e]

    def closing(self):
        n = NS + self.name; T = self.template; w = 's.' + self.fam; X = self.x; np = len(self.parts)
        if self.old: o = ['import %s_P%d' % (n, j) for j in range(np)] + ['import HAL1L1.BandCoverKitV1'] + HEAD
        else: o = ['import %s_D' % n] + ['import %s_P%d' % (n, j) for j in range(np)] + ['import HAL1L1.BandCoverKitV1', 'import HAL1L1.BandTileV1', 'import HAL1L1.RegKitV2'] + (['import HAL1L1.BandAsmV2'] if self.new else []) + HEAD
        o += ['/-! # %s (hpAL1L1, generated by tools/emit_cell_v%s.py): the cell lock of %s cell %s' % (n, self.version, 'band_v15m' if self.new else 'band_v14', self.name),
              '(%d tiles in %d %s modules; x3 in [2^-%d, 2^-%d], W in [%s, %s] x [%s, %s], template %s).  Standard axioms only. -/' % (len(self.tiles), np, 'part' if self.old else 'chunk-part', self.k, self.k - 1, self.XA, self.XB, self.YA, self.YB, T), '', 'namespace ' + n]
        if not self.old:
            o += ['open Collar1.Eng Collar1.Eng3 HAL1L1.PrefixTreeV1 HAL1L1.PackLeafV1 HAL1L1.RegKitV2 HAL1L1.BandTileV1', '']; box = ' '.join(li(v) for v in self.whole)
            for i in range(len(self.tiles)):
                p = '%s.T%d' % (n, i)
                def both(t):
                    if t[0] == 'C': return '%s.K%d.sub' % (p, t[1]), '%s.K%d.ok' % (p, t[1])
                    (a, b), (c, d) = both(t[2]), both(t[3]); return '(PTree.split%s %s %s %s)' % (t[0], li(t[1]), a, c), '(checkTreeP_split%s %s %s)' % (t[0], b, d)
                a, b = both(self.top[i]); o += ['namespace T%d' % i, 'noncomputable def tree : PTree := ' + a, 'theorem tree_ok : checkTreeP %s.prog %s.test %s tree = true :=\n  %s' % (p, T, box, b)] + self.outcome(i, p + '.prog', p + '.cs') + ['end T%d' % i, '']
        o += ['open Complex HpureVirialExterior HAL1L1.BandMeanV1 HAL1L1.BandTrueV1 HAL1L1.BandOutV13 HAL1L1.BandAsmV1 HAL1L1.BandWlogV1', '', 'theorem cellOK (s : KiteSol) (hm : MaskOK %s.tp s) (hsc : s.InScope) (h2 : ‖s.W2‖ ≤ 8) (h3 : ‖s.W3‖ ≤ 8)' % T,
              '    (hpole : PoleKQ s) (hlag : LagCore s) (nT : ¬ TinyQ s %s) (nP : ¬ NearPQ s %s) (nM : ¬ NearMQ s %s)' % (w, w, w)]
        if self.fam == 'W3': o.append('    (hz2 : TinyQ s s.W2 ∨ NearPQ s s.W2 ∨ NearMQ s s.W2)')
        o += ['    (hy : ‖s.y - 1‖ ≤ 1 / 2) (hx1 : %s ≤ s.x3) (hx2 : s.x3 ≤ %s) (ht1 : 0 ≤ s.x3 - s.x2) (htx : s.x3 - s.x2 < s.x3)' % (rl(X), rl(2 * X)),
              '    (hX1 : %s ≤ %s.re) (hX2 : %s.re ≤ %s) (hY1 : %s ≤ %s.im) (hY2 : %s.im ≤ %s) :' % (rl(self.XA), w, w, rl(self.XB), rl(self.YA), w, w, rl(self.YB)), '    ‖s.W2‖ < 1 / 4 ∧ ‖s.W3‖ < 1 / 4 := by',
              '  have hq1 := HAL1L1.BandCoverKitV1.sqrt3_lo', '  have hq2 := HAL1L1.BandCoverKitV1.sqrt3_hi', '  have ht2 : s.x3 - s.x2 ≤ %s := by linarith' % rl(2 * X)]; count = [0]; f = 'HAL1L1.BandAsmV2.famW2m_of_outcome' if self.new else 'fam%s_of_outcome' % self.fam
        def go(t, box, names, d):
            p = '  ' * d
            if t[0] == 'empty': o.append(p + 'exfalso; linarith'); return
            if t[0] == 'tile':
                o.append('%sexact %s %s.tp s hm hsc h2 h3 hpole hlag (Real.sqrt 3) nT nP nM %shy %s %s hX1 hX2 hY1 hY2 hq1 hq2 T%d.outcomeOn' % (p, f, T, 'hz2 ' if self.fam == 'W3' else '',
                         ' '.join(rl(v) for v in box + (self.XA, self.XB, self.YA, self.YB, QLO, QHI)), ' '.join(names), t[1])); return
            count[0] += 1; n = count[0]; q = 2 if t[0] == 't' else 0; o.append('%srcases le_or_gt %s %s with hs%d | hs%d' % (p, '(s.x3 - s.x2)' if q else 's.x3', rl(t[1]), n, n)); o.append(p + '· -- left')
            go(t[2], box[:q + 1] + (t[1],) + box[q + 2:], names[:q + 1] + ('hs%d' % n,) + names[q + 2:], d + 1); o.extend([p + '· -- right', '%s  have hl%d := le_of_lt hs%d' % (p, n, n)])
            go(t[3], box[:q] + (t[1],) + box[q + 1:], names[:q] + ('hl%d' % n,) + names[q + 1:], d + 1)
        go(self.shape, (X, 2 * X, Fr(0), 2 * X), ('hx1', 'hx2', 'ht1', 'ht2'), 1); return o + ['', 'end ' + n, '', '#print axioms %s.cellOK' % n]

    def modules(self): return ([] if self.old else ['_D']) + ['_P%d' % j for j in range(len(self.parts))] + ['']

    def text(self, end):
        o = self.closing() if not end else self.definitions() if end == '_D' else self.part(int(end[2:])); return '\n'.join(o) + '\n'


def kept():
    """the texts that are not computed: every one behind a line with its name and the number of its lines"""
    L = lzma.open(DATA + 'kept.txt.xz', 'rt', newline='\n').read().split('\n'); i = 0; K = {}
    while i < len(L) and L[i]: a, n = L[i].split('\t'); K[a] = '\n'.join(L[i + 1:i + 1 + int(n)]); i += 1 + int(n)
    return K


KEPT = {}; PROGRAMS = {}; CELLS = {}


def program(name):
    if name not in PROGRAMS: ops, tests = N.steps(KEPT[name]); PROGRAMS[name] = (N.compiled(ops, tests), tests)
    return PROGRAMS[name]


def load():
    KEPT.update(kept())
    for l in lzma.open(DATA + 'cells.txt.xz', 'rt'): CELLS[l[:l.index('\t')]] = l


def text(module):
    if module in KEPT: return KEPT[module]
    n = module[len(NS):] if module.startswith(NS) else ''; i = n.rfind('_'); end = n[i:] if i > 0 and n[:i] in CELLS else ''; c = n[:i] if end else n
    if c not in CELLS: sys.exit('no such module here: ' + module)
    cell = Cell(CELLS[c]); return cell.text(end) if end in cell.modules() else sys.exit('no such module here: ' + module)


def write(out, module, t):
    p = out + '/' + module.replace('.', '/') + '.lean'; os.makedirs(os.path.dirname(p), exist_ok=True); q = '%s.part%d' % (p, os.getpid())
    with open(q, 'w', newline='\n') as f: f.write(t)
    os.replace(q, p)


def job(a):
    module, out = a; t = text(module)
    if out: write(out, module, t)
    return module, hashlib.sha256(t.encode()).hexdigest()


def main(a):
    if not a or a[0] in ('-h', '--help'): sys.exit(__doc__)
    load(); names = list(KEPT) + [NS + c + e for c in CELLS for e in Cell(CELLS[c]).modules()] if a[0] in ('--list', '--all', '--sums') else []
    if a[0] == '--list': print('\n'.join(names)); return
    if a[0] in ('--all', '--sums'):
        out = a[1] if a[0] == '--all' else None; n = 0
        with multiprocessing.get_context('fork').Pool(int(a[-1])) as P:
            for m, s in P.imap_unordered(job, [(m, out) for m in names]):
                n += 1
                if not out: print(m + '\t' + s, flush=True)
        print(n, 'texts', file=sys.stderr); return
    if len(a) != 2: sys.exit(__doc__)
    write(a[1], a[0], text(a[0]))


if __name__ == '__main__': main(sys.argv[1:])
