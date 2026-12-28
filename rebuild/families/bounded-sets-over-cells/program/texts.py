"""texts.py: the Lean texts. head_part.txt and head_cell.txt hold the stored head comments of the two kinds of files."""
import os

HERE = os.path.dirname(os.path.abspath(__file__))
HEAD = {}
for k in ('part', 'cell'):
    with open(os.path.join(HERE, 'head_%s.txt' % k), encoding='utf-8') as f:
        HEAD[k] = f.read().rstrip('\n')
OPTIONS = 'set_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option Elab.async false\n'
CHOICE = ('clr', 'cli', 'rl', 'cwr', 'cwi', 'rww', 'c3r', 'c3i', 'r3')


class Family:
    """the eight families by their letter; they differ in the number of the writer, the libraries and some names"""
    TABLE = {'B': (1, '', 2, 3, 'EXCL WALL'), 'C': (2, '12', 3, 3, 'EXCL EXCL3 WALL3'), 'D': (3, '123', 4, 4, 'EXCL EXCL3 WALL3'),
             'F': (5, '12345', 6, 4, 'EXCL EXCL3 OUT4 NONE5 WALL3'), 'G': (6, '123456', 7, 4, 'EXCL EXCL3 OUT4 NONE5 WALL3 TRIP'),
             'H': (7, '1234567', 8, 4, 'EXCL EXCL3 OUT4 NONE5 WALL3 TRIP WALLS'), 'I': (8, '1234568', 9, 9, 'EXCL EXCL3 OUT4 NONE5 WALL3 TRIP'),
             'J': (9, '123456789', 10, 9, 'EXCL EXCL3 OUT4 NONE5 WALL3 TRIP')}

    def __init__(self, letter, square):
        self.letter = letter
        self.writer, libraries, self.n, self.aux, counted = self.TABLE[letter]
        first = letter == 'B'
        self.library, self.counted = 'E5PF.BddCoverV1' if first else 'E5PF.BddV' + libraries[-1], counted.split()
        self.opens = 'open HpZ1.E5LimitCertV1 E5PF.LimitCertV2 %s HpureE3Zone2 WallE1 WallGen\n' % (
            'E5PF.LimitLocV1 E5PF.BddV1 E5PF.BddCoverV1' if first else ' '.join('E5PF.BddV' + c for c in libraries))
        self.number = '' if first else str(self.n)
        self.square = square
        self.w = '(%d) (%d) (%d) ' % square if square else ''
        self.regular = '3' if letter == 'C' else '4'                                          # excl3, wall3 or excl4, wall4
        self.glue = {'wall': 'wallGlue%d' % self.aux, 'scaled': 'wallGlueS9' if self.aux == 9 else 'wallGlueS',
                     'trip': 'tripGlue9' if self.aux == 9 else 'tripGlue'}

    def long(self, cell):
        """the name of the cell as the head comments give it"""
        return ('Wbf' if cell[0] == 'S' else 'Wmm') + cell if self.letter == 'B' else cell

    def leaf(self, kind, i):
        return 'BLeaf%s.%s' % (self.number, {'excl': 'excl C%d', 'wall': 'wall C%d K%d L%d S%d', 'excl3': 'excl%s X%%d' % self.regular, 'wall3': 'wall%s X%%d S%%d' % self.regular,
                                        'out4': 'out4 X%d', 'none5': 'none5 X%d', 'trip': 'trip X%d T%d', 'wallS': 'wallS X%d S%d'}[kind]
                               % ((i,) * (4 if kind == 'wall' else 2 if kind in ('wall3', 'trip', 'wallS') else 1)))

    def theorem(self, kind, i, b):
        return 'theorem P%d : LeafAt%s %s(%s) %s :=\n' % (i, self.number, self.w, self.leaf(kind, i), at(b))

    def enclosed(self, i):
        return '(by decide +kernel : aux%dChk %sX%d = true)' % (self.aux, self.w, i)


def row(xs):
    return '[' + ', '.join('(%d)' % x for x in xs) + ']'


def table(m):
    return '[' + ', '.join(row(r) for r in m) + ']'


def choice(e, form=''):
    s = '{ ' + ', '.join('%s := (%d)' % p for p in zip(CHOICE, e[1:])) + ', inK := %s }' % ('true' if e[0] == 'inK' else 'false')
    return '(%s.%s %s)' % (form, e[0], s) if form else s


def bounds(b):
    return 'x2lo := (%d), x2hi := (%d), x3lo := (%d), x3hi := (%d)' % tuple(b)


def ball(t):
    return 'CBall.mk (%d) (%d) (%d) (%d)' % tuple(t)


def at(b):
    return '(%d) (%d) (%d) (%d)' % tuple(b)


def pairs(r):
    return ', '.join('((%d), (%d))' % tuple(x) for x in r)


def certificate(i, b, roots, signs):
    return ('noncomputable def C%d : LCert :=\n  { %s, car := (%d), cai := (%d), ra := (%d), cbr := (%d), cbi := (%d), rb := (%d),\n    cpp := %s,\n'
             '    cpm := %s,\n    cmp := %s,\n    cmm := %s }\n') % ((i, bounds(b)) + tuple(roots) + tuple(choice(e) for e in signs))


def excl(y, i, b, roots, signs):
    return [certificate(i, b, roots, signs),
            y.theorem('excl', i, b) + '  ⟨(by decide +kernel : checkLim2 KEX C%d = true), rfl, rfl, rfl, rfl⟩\n' % i]


def enclosure(y, i, b, E, others):
    f = (('pc', row(E.pc)), ('h', row(E.h)), ('Y', table(E.Y)), ('cNR', row(E.c[:10])), ('cNI', row(E.c[10:])), ('VN', table(E.V)),
         ('rNR', row(E.r[:10])), ('rNI', row(E.r[10:])), ('Z', table(E.Z)), ('rF', row(E.f)))
    four = len(others) == 4
    form = '' if y.letter == 'C' else 'OCase5' if four or y.aux == 9 else 'OCase'
    names = ('cpp', 'cpm', 'cmp', 'cmm')[4 - len(others):]
    return ('noncomputable def A%d : E5PF.AuxLocV1.AuxLeaf := {\n    %s }\n\nnoncomputable def X%d : Aux%d :=\n  { %s, A := A%d,\n    %s }\n'
            % (i, ',\n    '.join('%s := %s' % p for p in f), i, 5 if four else y.aux, bounds(b), i,
               ',\n    '.join('%s := %s' % (n, choice(e, form)) for n, e in zip(names, others))))


def excl3(y, i, b, E, others):
    return [enclosure(y, i, b, E, others), y.theorem('excl3', i, b) + '  ⟨⟨%s,\n' % y.enclosed(i)
            + '    (by decide +kernel : notZeroSq (cR X{0}.A 5) (cIm X{0}.A 5) (rF X{0}.A 5) = true)⟩,\n    rfl, rfl, rfl, rfl⟩\n'.format(i)]


def out4(y, i, b, E, others):
    return [enclosure(y, i, b, E, others), y.theorem('out4', i, b) + '  ⟨⟨%s,\n' % y.enclosed(i)
            + '    (by decide +kernel : sqDisj (cR X{0}.A 3) (cIm X{0}.A 3) (rF X{0}.A 3) {1}= true)⟩,\n    rfl, rfl, rfl, rfl⟩\n'.format(i, y.w)]


def none5(y, i, b, E, all4):
    return [enclosure(y, i, b, E, all4),
            y.theorem('none5', i, b) + '  ⟨(by decide +kernel : aux5Chk %sX%d = true), rfl, rfl, rfl, rfl⟩\n' % (y.w, i)]


def strip(i, S, chart):
    R = '[' + ', '.join('[' + pairs(r) + ']' for r in S['R']) + ']'
    return ['noncomputable def S%d_x0 : WBoxD := ⟨%s, %s, (%d), (%d), %s⟩\n' % (i, R, row(S['d']), S['qn'], S['qd'], table(S['n'])),
            ('noncomputable def S%d : WStrip where\n  x2B := CBall.mk (%d) (%d) 0 0\n  cuts3 := %s\n  hB := %s\n  Ku := %s\n  ucuts := %s\n  Kc := [%s]\n'
             '  pins := []\n  boxes := [S%d_x0]\n') % (i, S['x2'][0], S['x2'][1], row(S['x3'][:2]), ball(S['hb']), ball(S['u']), row(S['u'][:2]),
                                                    ', '.join(ball(k) for k in S['ks']), i),
            ("theorem S{0}_ok : WallGenD.chkDStrip {1} S{0} = true :=\n"
             "  WallGenD.chkDStrip_of_parts {1} S{0} 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)\n"
             "    (fun k hk j hj j' hj' => by\n      interval_cases k; interval_cases j; interval_cases j'\n"
             "      exact (by decide +kernel : WallGenD.chkBoxD {1} (S{0}.gbox 0 0 0) = true))\n").format(i, chart)]


def wall3(y, i, b, E, others, S, kind='wall3'):
    return [enclosure(y, i, b, E, others)] + strip(i, S, 'WallE5.C5' if kind == 'wall3' else 'WallE5S.C5S') + [
        y.theorem(kind, i, b) + '  ⟨⟨%s, S%d_ok,\n    (by decide +kernel : %s X%d S%d = true)⟩, rfl, rfl, rfl, rfl⟩\n'
        % (y.enclosed(i), i, y.glue['wall' if kind == 'wall3' else 'scaled'], i, i)]


def wall(y, i, b, roots, signs, K, L, S):
    """the leaf wall of the first family: the inner box K, the box L of the solution of five equations, the strip"""
    names = ('W2r', 'W2i', 'W3r', 'W3i', 'v02r', 'v02i', 'v03r', 'v03i', 'rW2', 'rW3', 'rv02', 'rv03')
    f = (('pc', row(L.pc)), ('h', row(L.h)), ('Y', table(L.Y)), ('cKR', row(L.k[:5])), ('cKI', row(L.k[5:])), ('rK', row(L.rk)), ('cNR', row(L.c[:5])),
         ('cNI', row(L.c[5:])), ('VN', table(L.V)), ('rNR', row(L.r[:5])), ('rNI', row(L.r[5:])), ('rT', row(L.f)), ('Z', table(L.Z)))
    return [certificate(i, b, roots, signs),
            'noncomputable def K%d : LBox :=\n  { %s }\n' % (i, ', '.join('%s := (%d)' % p for p in zip(names, K))),
            'noncomputable def L%d : LocLeafL := {\n    %s }\n' % (i, ',\n    '.join('%s := %s' % p for p in f))] + strip(i, S, 'WallE5.C5') + [
        y.theorem('wall', i, b) + ('  ⟨⟨(by decide +kernel : checkLim2 K{0} C{0} = true), (by decide +kernel : locLimChk L{0} = true), S{0}_ok,\n'
                                   '    (by decide +kernel : wallGlue C{0} K{0} L{0} S{0} = true)⟩, rfl, rfl, rfl, rfl⟩\n').format(i)]


def trip(y, i, b, E, others, t):
    return [enclosure(y, i, b, E, others),
            ('noncomputable def T%d : HpZ1.TripleCertV1.TripCert where\n  x2B := ⟨%s⟩\n  x3B := ⟨%s⟩\n  R0 := (%d)\n  c := ![%s]\n  d := ![%s]\n'
             '  Rm := ![%s]\n  qn := (%d)\n  qd := (%d)\n  w := ![%s]\n  wr := ![%s]\n  r1 := (0)\n')
            % (i, row(t['x2'])[1:-1], row(t['x3'])[1:-1], t['r0'], pairs(t['c']), row(t['d'])[1:-1], ', '.join('![%s]' % pairs(r) for r in t['R']),
               t['qn'], t['qd'], ', '.join('!' + row(r) for r in t['w']), row(t['wr'])[1:-1]),
            y.theorem('trip', i, b) + ('  ⟨⟨%s,\n    (by decide +kernel : HpZ1.TripleCertV2.chkTrip2 T%d HB0 = true),\n'
                                       '    (by decide +kernel : %s X%d T%d = true)⟩, rfl, rfl, rfl, rfl⟩\n') % (y.enclosed(i), i, y.glue['trip'], i, i)]


def part(y, cell, number, first, last, leaves):
    """the file of some leaves in a row; leaves = their pieces of text"""
    head = HEAD['part'] % (y.letter, '%s_D%02d' % (cell, number), y.writer,
                           '' if y.letter == 'B' else 'v3 ' if y.letter == 'C' else 'piece-aware v%d ' % y.writer, first, last, y.long(cell))
    return '\n'.join(['import ' + y.library, '', OPTIONS, head, '', 'namespace E5PF%s.%s' % (y.letter, cell), '', y.opens]
                     + leaves + ['end E5PF%s.%s' % (y.letter, cell), ''])


def whole(y, cell, box, files, tree, proof, counts):
    """the file that puts the cover of a cell together"""
    a, b, c, d = box
    own = 'E5PF%s.%s' % (y.letter, cell)
    head = HEAD['cell'] % (y.letter, cell, y.writer, 'the E5 piece of any E5 box with W3 square W3sq' if y.square else 'any E5 piece', y.long(cell), a, b, c, d,
                           sum(counts.values()), ', '.join('%d %s' % (counts.get(k, 0), k) for k in y.counted))
    q = '    ∀ %s ∈ Set.Icc (((%d : Int) : ℝ) / ((L8B.F1.Iv.SC : Int) : ℝ)) (((%d : Int) : ℝ) / ((L8B.F1.Iv.SC : Int) : ℝ)),\n'
    piece = '\n    (hB : B.W3c = HA1.GK.cval (%d) (%d) ∧ B.rW3 = (((%d : Int) : ℝ) / ((L8B.F1.Iv.SC : Int) : ℝ))) :\n' % y.square if y.square else ' :\n'
    return '\n'.join(['\n'.join('import %s_D%02d' % (own, k) for k in range(files)), '', OPTIONS, head, '', 'namespace ' + own, '', y.opens,
                      'noncomputable def T : BT%d :=\n  %s\n' % (y.n, tree),
                      'theorem cover : CoverOK%s %sT %s :=\n  %s\n' % (y.number, y.w, at(box), proof),
                      'theorem bdd (B : HpZ1.E5PieceV1.E5Box)' + piece + q % ('x', a, b) + '  ' + q % ('y', c, d)
                      + '        Bornology.IsBounded {z : Fin 7 → ℂ | L8B.Persist.IsZero2 HpureF7PersistBridge.F7_poly (x : ℂ) (y : ℂ) z ∧\n'
                      '          (((x, y), z) : (ℝ × ℝ) × (Fin 7 → ℂ)) ∈ HpZ1.E5PieceV1.E5Piece [B]} :=\n  bdd_cell%d B %s%sT %s cover%s\n'
                      % (y.n, y.w, 'hB ' if y.square else '', at(box), ' (by decide)' if y.letter == 'B' else ''), 'end ' + own, '', '#print axioms %s.bdd' % own, ''])
