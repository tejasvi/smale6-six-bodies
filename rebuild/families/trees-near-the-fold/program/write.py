"""write.py MODULE OUT: the Lean text of MODULE, OUT/<its path>.lean.

A unit <PROGRAM>T<NAME> is a box of ten coordinates, a tree over it and lists of constants.  It has the files  .._base (constants and statement), .._c0, .._c1, ..
(the parts of the tree), the unit itself (puts the parts together) and, for most programs, .._scale (constants before and after a change of units).  Four programs have a
file <PROGRAM>Excl_<NAME>V2 for each unit as well: what the unit says about the points of the configuration space.

data/<PROGRAM>.xz   for every unit [tree, centres, half widths, two short hashes of the head, name in the head of .._scale, changing constants, input map]
data/<PROGRAM>.exp.xz   the exponents of the change of units: one byte a register (the exponent plus 208, modulo 256), all units behind each other for the first register, then for the second, ..
data/exclusions.xz  for the units with a file <PROGRAM>Excl_<NAME>V2: number of the tile, side, module and theorem with the range of the root (the text is
                    program/exclusion.txt filled with the values of the unit)
data/programs.json  for every program the words of its leaves, the constants that never change and the places of those that change

The tree is one string in the order of the text: a letter a..j = the box is halved in this coordinate, first the lower half, then the upper one; K<w> = a leaf closed by
the word number w (for each clause the number of the literal that fails), K<w>.<k> = the same with the list of constants number k; O<n> = a box that is
handed on, the n-th in the list OB;
S = the subtree behind it is one computation; C = the subtree behind it is a file of its own; F<w> = as K<w>, but with the whole program (the two programs L48 use
its first part only wherever that is enough)."""
import json
import lzma
import os
import re
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, '..', 'data')
sys.set_int_max_str_digits(0) if hasattr(sys, 'set_int_max_str_digits') else None
OFF = 1 << 512
SIDES = 'abcdefghij'
SIGNS = re.compile(r'[a-j]|[CS]|O\d+|[KF]\d+(?:\.\d+)?')
SPACE = 'P4BFD.FDA.'
OPTIONS = ['set_option autoImplicit false', 'set_option exponentiation.threshold 2048', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0',
           'set_option Elab.async false', 'set_option linter.unusedVariables false', '']
LIST = 'List (ℤ × ℤ × ℤ)'
CACHE = {}


def table(name):
    if name not in CACHE:
        with lzma.open(os.path.join(DATA, name), 'rb') as f:
            CACHE[name] = json.loads(f.read()) if not name.endswith('.exp.xz') else f.read()
    return CACHE[name]


def programs():
    if 'programs' not in CACHE:
        with open(os.path.join(DATA, 'programs.json'), encoding='utf-8') as f:
            CACHE['programs'] = json.load(f)
    return CACHE['programs']


def ll(x):
    return '[' + ', '.join(map(str, x)) + ']'


def packed(fields, wide=False):
    """whole numbers in fields of 64 (or 128) bits, each moved by 2^63 (2^127), the first one lowest"""
    n = 16 if wide else 8
    return int.from_bytes(b''.join((v + (1 << (8 * n - 1))).to_bytes(n, 'little') for v in fields), 'little')


def split_name(module):
    """module -> program, unit, part"""
    m = re.match(re.escape(SPACE) + r'(\w+?)Excl_(\w+)V2$', module)
    if m:
        e = table('exclusions.xz')
        return (m.group(1), m.group(2), 'exclusion') if m.group(1) in e and m.group(2) in e[m.group(1)]['units'] else None
    m = re.match(re.escape(SPACE) + r'(\w+?)(?:_(base|scale|c\d+))?$', module)
    if m:
        for p in programs():
            if m.group(1).startswith(p + 'T') and m.group(1)[len(p) + 1:] in table(p + '.xz'):
                return p, m.group(1)[len(p) + 1:], m.group(2) or ''
    return None


def read_tree(s):
    it = iter(SIGNS.findall(s))

    def one():
        t = next(it)
        if t in 'CS':
            return t, one()
        if t[0] == 'O':
            return 'O', int(t[1:])
        if t[0] in 'KF':
            w, _, k = t[1:].partition('.')
            return t[0], int(w), k
        return 'n', SIDES.index(t), one(), one()
    return one()


def leaves(t):
    return 0 if t[0] == 'O' else 1 if t[0] in 'KF' else leaves(t[1]) if t[0] in 'CS' else leaves(t[2]) + leaves(t[3])


def halves(cs, hs, k):
    m = hs[k] // 2
    return cs[:k] + [cs[k] - m] + cs[k + 1:], cs[:k] + [cs[k] + m] + cs[k + 1:], hs[:k] + [m] + hs[k + 1:]


class Unit:
    def __init__(self, program, name):
        self.program, self.P = program, programs()[program]
        self.tree, c, w, self.sha, self.psha, self.label, self.changing = table(program + '.xz')[name][:7]
        self.map = table(program + '.xz')[name][7:]
        self.cs, self.hs = [OFF + int(x, 16) for x in c.split()], [int(x, 16) for x in w.split()]
        self.t = read_tree(self.tree)
        self.place = name
        self.name = SPACE + program + 'T' + name
        self.base = self.name + '_base'
        self.words = self.P['words']
        self.wide = self.P.get('wide', False)            # fields of 128 bits
        self.carve = self.P['carve']                     # some boxes are handed on
        self.many = not self.changing or isinstance(self.changing[0], list)      # a list of lists of constants
        self.killed = 'QKA' if self.many else 'QK'
        self.Q = 'QO' if self.carve else 'QK'
        self.skeleton, self.parts = self.cut()
        self.first = [0]                                 # number of the first leaf of every part
        for p in self.parts:
            self.first.append(self.first[-1] + leaves(p[0]))

    # ---- constants
    def constants(self, change):
        """the list of a program with its changing places filled in"""
        v = list(self.P['constants'])
        for i, x in zip(self.P['places'], change):
            v[i] = x
        for i, j in self.P['minus']:
            v[i] = -v[j]
        return v

    def exponents(self):
        b, order = table(self.program + '.exp.xz'), list(table(self.program + '.xz'))
        return [(x + 176) % 256 - 128 for x in b[order.index(self.place)::len(order)]]

    def scaled(self):
        """constants after the change of units: exponent less the exponent of its register"""
        v, e = self.constants(self.changing), self.exponents()
        for j in range(len(v) // 3):
            v[3 * j + 2] -= e[10 + j]
        return v

    def unpack(self):
        return 'H11L.KCPackW.unpackKCW' if self.wide else 'P4BFD.KCPack.unpackKC'

    # ---- texts
    def input_map(self):
        """input i of the program is b_i + sum of A_ij y_j; only the rows 6 and 7 are more than y_i"""
        six, seven, move = self.map[0]
        A = [[(1, 0) if i == j else (0, 0) for j in range(10)] for i in range(10)]
        A[6][:4], A[7][:4] = six, seven
        b = [(0, 0)] * 6 + move + [(0, 0)] * 2
        row = lambda r: '[' + ', '.join('(%d, %d)' % tuple(z) for z in r) + ']'
        return ['/-- rows of the affine input map: input `i` of the program is `b_i + Σ_j A_ij y_j` (dyadic pairs `(num, exp)`). -/',
                'def A : List (List (ℤ × ℤ)) := [' + ',\n  '.join(map(row, A)) + ']', '', 'def b : List (ℤ × ℤ) := ' + row(b), '',
                'def m : List Bool := [true, true, true, true, false, false, true, true, false, false]', '']

    def head(self):
        return ['/-! # %s (p4bEA1 copy of p3rirL1 py/kit_emit_p3r_tree_v2.py, namespace P4BFD.FDA; py/fdx_emit_tree_v1.py): FoldD unit kill tree tree2.json (sha16 %s) on the program %s'
                % (self.name, self.sha, self.program),
                '(prog_sha16 %s); leaves CF2D.leafKPB (ctm2dFast1 variant B) with per-leaf RCKITL2.leafKD fallback, one decide +kernel per leaf,' % self.psha,
                'cover_split assembly. -/', '']

    def text_base(self):
        full = SPACE + self.program
        den = 'CNFden (den P (List.map (fun x : ℝ => (x : ℂ)) xs ++ %s.map RCKITL2.dyC)) ' + full + '.PhiG'
        n = len(self.P['constants']) // 3
        L = ['import %sProgV1' % full, 'import H11L.KCPackWV1' if self.wide else 'import P4BFD.KCPackV1', 'import %sPhiGV1' % full, 'import CF2D.MapAffV1' if self.wide else 'import CF2D.PSoundKV1',
             'import RCKitL2.LocCoreDV1', 'import TM2BoxX_tm2_v1'] + ['import H11L.PrefixLeafV1'] * self.wide + ['']
        L += OPTIONS + self.head() + ['namespace ' + self.base, 'open C116L.E3 C133R2 TM2L ' + full, '', 'noncomputable section', '']
        if self.many:
            K = [self.constants(k) for k in self.changing]
            for i, k in enumerate(K):
                L += ['def KCnat_%d : Nat := %d' % (i, packed(k)), '', 'def KC_%d : %s := P4BFD.KCPack.unpackKC %d KCnat_%d' % (i, LIST, n, i), '']
            L += ['/-- the unit constants of the killed leaves (one per distinct kpu) -/', 'def KCL : List (%s) := [%s]' % (LIST, ', '.join('KC_%d' % i for i in range(len(K)))), '',
                  'def QKA (xs : List ℝ) : Prop := ∃ K ∈ KCL, ' + den % 'K', '']
        else:
            L += ['def KCnat : Nat := %d' % packed(self.scaled() if self.P['scale'] else self.constants(self.changing), self.wide), '', 'def KC : %s := %s %d KCnat' % (LIST, self.unpack(), n), '']
            if self.map:
                L += self.input_map() + ['/-- the kill CNF at the program inputs `CF2D.affR A b ys` of the tree point `ys` -/', 'def QK (ys : List ℝ) : Prop := ' + (den % 'KC').replace(' xs ++', ' (CF2D.affR A b ys) ++'), '']
            else:
                L += ['def QK (xs : List ℝ) : Prop := ' + den % 'KC', '']
        if self.carve:
            B = {}

            def handed(t, cs, hs):
                if t[0] == 'O':
                    B[t[1]] = '(%s, %s)' % (ll(cs), ll(hs))
                elif t[0] in 'CS':
                    handed(t[1], cs, hs)
                elif t[0] == 'n':
                    a, b, h = halves(cs, hs, t[1])
                    handed(t[2], a, h)
                    handed(t[3], b, h)
            handed(self.t, self.cs, self.hs)
            L += ['/-- the boxes this carve unit hands on (E3 centres / half-sizes, 10 dims) -/', 'def OB : List (List ℕ × List ℕ) := [%s]' % ', '.join(B[n] for n in sorted(B)), '',
                  'def OQ (xs : List ℝ) : Prop := ∃ o ∈ OB, InBox o.1 o.2 xs', '', 'def QO (xs : List ℝ) : Prop := OQ xs ∨ %s xs' % self.killed, '']
        return '\n'.join(L + ['end', '', 'end %s\n' % self.base])

    def cut(self):
        """the parts of the tree with their boxes, and the skeleton above them"""
        parts = []

        def go(t, cs, hs):
            if t[0] == 'C':
                parts.append((t[1], cs, hs))
                return len(parts) - 1
            a, b, h = halves(cs, hs, t[1])
            return t[1], cs, hs, go(t[2], a, h), go(t[3], b, h)
        return go(self.t, self.cs, self.hs), parts

    def text_part(self, k):
        if k >= len(self.parts):
            return None
        full, L = SPACE + self.program, []
        number, nodes = [self.first[k]], [0]
        in_box = '∀ xs, InBox %s %s xs → %s xs :='

        def tree(t):
            return '(TreeN.leaf %s)' % ll(self.words[t[1]]) if t[0] in 'KF' else '(TreeN.node %d %s %s)' % (t[1], tree(t[2]), tree(t[3]))

        def closed(kind, t, cs, hs, first, kc):
            name = 'tK_%s%d' % (kind, first)
            test, sound = 'CF2D.leafKPK P', 'CF2D.cover_soundXPK P'
            if self.wide:
                maps = '{0}.A {0}.b {0}.m '.format(self.base)
                test, sound = 'CF2D.leafKPKMA ' + maps + 'P', 'CF2D.cover_soundXPKMA ' + maps + 'P'
                if t[0] == 'K':
                    n = self.P['prefix']
                    test, sound = 'CF2D.leafKPKMA %s(P.take %d)' % (maps, n), 'H11L.PrefixLeaf.cover_take %sP %d' % (maps, n)
            L.append('theorem %s_ok : treeCheckN (%s %s.PhiG %s) %s %s %s = true := by decide +kernel' % (name, test, full, kc, tree(t), ll(cs), ll(hs)))
            L.append('theorem %s : %s' % (name, in_box % (ll(cs), ll(hs), self.killed)))
            p = '%s %s.PhiG %s _ _ _ %s_ok xs hb' % (sound, full, kc, name)
            if self.many:
                i = int(kc[3:])
                p = 'Exists.intro %s (And.intro %sList.Mem.head _%s (%s))' % (kc, '(List.Mem.tail _ ' * i + '(', ')' * (i + 1), p)
            L.append('  fun xs hb => %s\n' % p)
            return name

        def go(t, cs, hs):
            """the name of the theorem and whether all of the box is closed"""
            first = number[0]
            if t[0] == 'O':
                L.append('theorem tO_%d : %s' % (t[1], in_box % (ll(cs), ll(hs), 'QO')))
                L.append('  fun xs hb => Or.inl (Exists.intro (%s, %s) (And.intro (by decide +kernel) hb))\n' % (ll(cs), ll(hs)))
                return 'tO_%d' % t[1], False
            if t[0] in 'KFS':
                number[0] += leaves(t)
                return closed('s' if t[0] == 'S' else 'l', t[1] if t[0] == 'S' else t, cs, hs, first, 'KC_' + t[2] if self.many else 'KC'), True
            nodes[0] += 1
            name = 'tK_n%d' % nodes[0]
            a, b, h = halves(cs, hs, t[1])
            x, y = go(t[2], a, h), go(t[3], b, h)
            all_closed = x[1] and y[1]
            q = self.killed if all_closed else 'QO'
            L.append('theorem %s : %s' % (name, in_box % (ll(cs), ll(hs), q)))
            L.append('  cover_split (Q := %s) %d (cs := %s) (hs := %s) (by decide) %s %s\n' % (q, t[1], ll(cs), ll(hs), wrap(x, all_closed), wrap(y, all_closed)))
            return name, all_closed

        def wrap(x, plain):
            return x[0] if plain or not x[1] else '(fun xs hb => Or.inr (%s xs hb))' % x[0]

        t, cs, hs = self.parts[k]
        me = '%s_c%d' % (self.name, k)
        top = go(t, cs, hs)
        L.append('theorem chunk_root : %s %s' % (in_box % (ll(cs), ll(hs), self.Q), wrap(top, not self.carve)))
        return '\n'.join(['import ' + self.base, ''] + OPTIONS + ['namespace ' + me, 'open C116L.E3 C133R2 TM2L %s %s' % (full, self.base), '', 'noncomputable section', ''] + L
                         + ['', 'end', '', 'end %s\n' % me])

    def text_unit(self):
        full, q = SPACE + self.program, self.base + '.' + self.Q
        L = ['import %s_c%d' % (self.name, k) for k in range(len(self.parts))] + [''] + OPTIONS + self.head() + ['namespace ' + self.name, 'open C116L.E3 C133R2 TM2L %s %s' % (full, self.base), '',
                                                                                                            'noncomputable section', '']
        n = [0]

        def go(s):
            if isinstance(s, int):
                return '%s_c%d.chunk_root' % (self.name, s)
            k, cs, hs, a, b = s
            a, b = go(a), go(b)
            n[0] += 1
            L.append('theorem tK_a%d : ∀ xs, InBox %s %s xs → %s xs :=' % (n[0], ll(cs), ll(hs), q))
            L.append('  cover_split (Q := %s) %d (cs := %s) (hs := %s) (by decide) %s %s\n' % (q, k, ll(cs), ll(hs), a, b))
            return 'tK_a%d' % n[0]
        top = go(self.skeleton)
        says = '**carve tree %s**: every point of the root box lies in a handed-on box (OQ) or satisfies' if self.carve else '**tree %s**: every point of the root box satisfies'
        L.append('/-- %s the kill CNF of program %s -/' % (says % self.sha, self.program))
        L.append('theorem tK_root : ∀ xs, InBox %s %s xs → %s xs := %s' % (ll(self.cs), ll(self.hs), q, top))
        return '\n'.join(L + ['', 'end', '', 'end ' + self.name, '', '#print axioms %s.tK_root\n' % self.name])

    def text_scale(self):
        me, full, n = self.name + '_scale', SPACE + self.program, len(self.P['constants']) // 3
        test, sound = ('FoldE1.ScaleX.allOKX', 'FoldE1.ScaleX.den_scale_certX') if self.wide else ('P4BFD.Scale.allOK', 'P4BFD.Scale.den_scale_cert')
        return '\n'.join((['import FoldE1.ScaleXV1', 'import H11L.KCPackWV1'] if self.wide else ['import P4BFD.ScaleCertV1']) + [
            'import ' + self.base, '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0',
            'set_option linter.unusedVariables false', '',
            '/-! # %s (p4bEA1, py/fdx_emit_scale_v2.py): hat / raw certificate of unit %s (E per register, raw constants; P4BFD.Scale.den_scale_cert). -/' % (me, self.label), '',
            'namespace ' + me, 'open TM2L %s %s' % (full, self.base), '', 'noncomputable section', '',
            'def KCrawNat : Nat := %d' % packed(self.constants(self.changing), self.wide), '', 'def KCraw : %s := %s %d KCrawNat' % (LIST, self.unpack(), n), '',
            'def Enat : Nat := %d' % packed(self.exponents()), '',
            '/-- the exponent of register r (fields of 64 bits, offset 2^63; registers past the end read -2^63, never used) -/',
            'def E (r : ℕ) : ℤ := P4BFD.KCPack.unZ (Enat / 2 ^ (64 * r) % 18446744073709551616)', '',
            'theorem hX : P4BFD.Scale.zeroOK E 10 = true := by decide +kernel', '', 'theorem hK : P4BFD.Scale.kcOK E 10 KC KCraw = true := by decide +kernel', '',
            'theorem hA : %s E %d P = true := by decide +kernel' % (test, 10 + n), '', 'theorem KC_len : KC.length = %d := by decide +kernel' % n, '',
            '/-- **every register of the hat run is 2^(-E r) times the register of the raw run** -/', 'theorem hat_raw (xs : List ℝ) (hxs : xs.length = 10) : ∀ r,',
            '    (den P (List.map (fun x : ℝ => (x : ℂ)) xs ++ KC.map RCKITL2.dyC)).getD r 0 =',
            '      (2 : ℂ) ^ (-(E r)) * (den P (List.map (fun x : ℝ => (x : ℂ)) xs ++ KCraw.map RCKITL2.dyC)).getD r 0 :=',
            '  ' + sound + ' P _ KC KCraw E (by rw [List.length_map, hxs]; exact hX) (by rw [List.length_map, hxs]; exact hK)',
            '    (by rw [List.length_map, hxs, KC_len]; exact hA)', '', 'end', '', 'end ' + me, '', '#print axioms %s.hat_raw\n' % me])


# ---- the exclusions: a unit's statement carried over to the points of the configuration space

def ratio(x):
    return '(%d / %d : ℝ)' % (x.numerator, x.denominator) if x.denominator != 1 else '(%d : ℝ)' % x.numerator


def pair(x):
    return '⟨%d, %d⟩' % (x.numerator, x.denominator - 1)


def exclusion_values(u, k, version):
    """what a file .._Excl_.. takes from its unit; k = [number of the piece, side, sign, module and theorem with the range of the root]"""
    core, side, sign, module, theorem = k
    c = [Fraction(x - OFF, 1 << 64) for x in u.cs]
    w = [Fraction(x, 1 << 64) for x in u.hs]
    a, b = u.changing
    v = {'MORE': "hhd' " if u.program.endswith('H') else '', 'ME': SPACE + '%sExcl_%sV%d' % (u.program, u.place, version), 'TREE': u.name, 'P': SPACE + u.program, 'MODULE': 'FDW.' + module, 'THEOREM': theorem, 'A2': '(%d, %d, -41)' % (-a, -b), 'A1': '(%d, %d, -41)' % (a, b),
         'A': str(a), 'B': str(b), 'CORE': 'CORE k = %d, side = %d, s25 = %+d' % (core, side, sign), 'VARIANTS': 'v = %s of' % [16 * side + 2 * (1 - sign) + f for f in range(4)],
         'TILE': 'H11FD.tileOf %d (H11FD.tile4 (H11FD.FDD.coreBox %d))' % (side, core), 'S': '(%d : ℂ)' % sign, 'BOX': 'InBox %s %s xs' % (ll(u.cs), ll(u.hs)),
         'COORDINATES': '\n'.join('private theorem cv%d : C116L.E3.val %d = %s := by norm_num [C116L.E3.val, C116L.E3.B]\nprivate theorem hw%d : ((%d : ℕ) : ℝ) / 2 ^ 64 = %s := by norm_num'
                                  % (i, u.cs[i], ratio(c[i]), i, u.hs[i], ratio(w[i])) for i in range(10)),
         'SIDES': '[' + ', '.join('(%s, %s)' % (pair(c[i] - w[i]), pair(c[i] + w[i])) for i in range(4)) + ']'}
    names = (('a', '%s ≤ r13 (toV2 cz) :='), ('b', 'r13 (toV2 cz) ≤ %s :=')), (('a', '%s ≤ r23 (toV2 cz) :='), ('b', 'r23 (toV2 cz) ≤ %s :=')), \
            (('a', '%s ≤ ((toV2 cz).sg * (toV2 cz).xi3).re :='), ('b', '((toV2 cz).sg * (toV2 cz).xi3).re ≤ %s :=')), (('a', '%s ≤ ((toV2 cz).sg * (toV2 cz).xi3).im :='), ('b', '((toV2 cz).sg * (toV2 cz).xi3).im ≤ %s :='))
    for i in range(4):
        v['I%d' % i] = 'have h%d := hmem %d (%s, %s) rfl' % (i, i, pair(c[i] - w[i]), pair(c[i] + w[i]))
        for (n, form), x in zip(names[i], (c[i] - w[i], c[i] + w[i])):
            v['H%d%s' % (i, n)] = 'have h%d%s : %s' % (i, n, form % ratio(x))
    return v


def variant_values(k, f):
    core, side, sign = k[:3]
    s = (1 - sign) // 2
    v = 16 * side + 4 * s + f
    x = {'v1': 'CORE k = %d, v = %d' % (core, v), 'v2': 'theorem excl_v%d ' % v, 'v3': 'kp 2 %d %d %d = ' % (core, side, s), 'v4': '32 * %d + %d' % (core, v), 'v5': '⟨%d, by decide⟩' % f}
    for n, y in (('T', side), ('C', 0), ('S', s), ('K', f // 2), ('D', f % 2), ('P', side)):
        x['e' + n] = 'have e%s : H11FD.v%s %d = %d := by decide' % (n, n, v, y)
    return x


def exclusion(u, k, version):
    if 'exclusion' not in CACHE:
        with open(os.path.join(HERE, 'exclusion.txt'), encoding='utf-8') as f:
            CACHE['exclusion'] = f.read()
    fill = lambda t, v: re.sub(r'<<(\w+)>>', lambda m: v[m.group(1)], t)
    a, rest = CACHE['exclusion'].split('<<EACH>>')
    each, z = rest.split('<<END>>')
    n = 16 * k[1] + 2 * (1 - k[2])
    z = re.sub(r'(?m)^#print axioms (<<ME>>\.excl_v)\d+\n', '', z) + ''.join('#print axioms <<ME>>.excl_v%d\n' % (n + f) for f in range(4))
    v = exclusion_values(u, k, version)
    return fill(a, v) + ''.join(fill(each, variant_values(k, f)) for f in range(4)) + fill(z, v)


def text(module):
    a = split_name(module)
    if a is None:
        return None
    if CACHE.get('unit', (None, None))[0] != a[:2]:
        CACHE['unit'] = a[:2], Unit(a[0], a[1])
    u = CACHE['unit'][1]
    if a[2] == 'exclusion':
        e = table('exclusions.xz')[a[0]]
        k = e['units'][a[1]]
        return exclusion(u, k[:2] + [e['sign']] + k[2:], 2)
    if a[2] == '':
        return u.text_unit()
    if a[2] == 'base':
        return u.text_base()
    if a[2] == 'scale':
        return u.text_scale() if u.P['scale'] else None
    return u.text_part(int(a[2][1:]))


def main():
    module, out = sys.argv[1:3]
    t = text(module)
    if t is None:
        sys.exit('no such module in this folder: ' + module)
    path = os.path.join(out, module.replace('.', '/') + '.lean')
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w', encoding='utf-8', newline='\n') as f:
        f.write(t)


if __name__ == '__main__':
    main()
