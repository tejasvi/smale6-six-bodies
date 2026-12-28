"""lean_text.py: the Lean text of every file of a box. A box is one line of data/boxes.tsv and one line of data/numbers.tsv.xz (see tables.py)."""
import exact as E

CHUNK = 48          # tubes in one file
HEAD = 'set_option autoImplicit false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n'


def nat(x):
    return 'nat_lit 0x%x' % x if x > 1 << 60 else str(x)


def pair(p, wd):
    return '(%s, %s)' % (nat(E.pack(p[0], wd)), nat(E.pack(p[1], wd)))


def whole(x):
    return '(Int.ofNat (nat_lit %d))' % x if x >= 0 else '(Int.negSucc (nat_lit %d))' % (-x - 1)


class Box:
    def __init__(self, row, numbers, shapes):
        self.shapes = shapes
        self.name, self.cell, self.phase, self.sides, self.source, orders, s0, self.tree, self.kills, self.cuts = row.split('\t')
        self.LR, self.LM, self.deg, self.degY = map(int, orders.split())
        self.s0, self.full = int(s0), 'NPPRS.' + self.name
        self.router = 'NPRLF2MQ.%s.%s' % ('WBFm' if self.cell.startswith('PFeMpFm') else 'WBFp', self.cell)
        take = map(int, numbers.split(' ')).__next__
        lst = lambda n: [take() for _ in range(n)]
        n, k = len(E.monos(self.deg)), len(E.monos(self.degY))
        self.rad, self.rin = lst(24), lst(24)
        self.boxes = [(take(), take()) for _ in range(3)]
        self.cen = [(lst(n), lst(n)) for _ in range(12)]
        self.Y = [[(lst(k), lst(k)) for _ in range(12)] for _ in range(12)]
        self.C = E.Certificate(self.deg, self.cen, self.rin, self.boxes)
        self.squares, self.tree_text = self.walk()
        self.count = len(self.squares)
        self.cut = self.split()

    def walk(self):
        """the squares with a tube, in their order, and the text of the tree; '.' no solution, 't' tube, 'c' four quarters"""
        it, sq = iter(self.tree), []

        def go(a, b, s):
            x = next(it)
            if x == '.':
                return '.out'
            if x == 't':
                sq.append((a, b, s))
                return '(.tube %d)' % (len(sq) - 1)
            g = s // 2
            return '(.cut %s)' % ' '.join([go(a + i * g, b + j * g, g) for i in (-1, 1) for j in (-1, 1)])
        return sq, go(0, 0, self.s0)

    def split(self):
        """for every tube the tree of cuts of its box: None = a part, (direction, left, right)"""
        it = iter(self.cuts)

        def go():
            x = next(it)
            return None if x == '-' else (int(x), go(), go())
        return [go() for _ in range(self.count)]

    def tube_name(self, i):
        return '%sT%d.T%d' % (self.full, i // CHUNK, i)

    # ---- the files
    def text(self, end):
        """end = what follows the name of the box in the name of the module"""
        if end in ('Ch', 'ChH', 'ChJ', 'ChJ_ok', 'E'):
            return self.shape(end)
        if end == 'Q':
            return self.certificate()
        if end == 'R':
            return self.region()
        if end == 'X':
            return self.together()
        if end == self.cell + 'PH':
            return self.closing()
        if end[0] == 'T' and end[1:].isdigit():
            return self.tubes(int(end[1:]))
        raise SystemExit('no such file: ' + self.full + end)

    def ends(self):
        return ['Ch', 'ChH', 'ChJ', 'ChJ_ok', 'E', 'Q', 'R', 'X', self.cell + 'PH'] + ['T%d' % c for c in range((self.count + CHUNK - 1) // CHUNK)]

    def shape(self, kind, **more):
        t = self.shapes[kind]
        for k, v in list(more.items()) + [('N', self.full), ('n', self.name), ('M', self.router), ('c', self.cell), ('p', self.phase), ('k', str(self.count)), ('B', self.sides), ('LR', str(self.LR)), ('LM', str(self.LM)), ('deg', str(self.deg)), ('degY', str(self.degY))]:
            t = t.replace('{%s}' % k, v)
        return t

    def certificate(self):
        q, ch = self.full + 'Q', self.full + 'Ch'
        nats = lambda v: '[%s]' % ', '.join(map(nat, v))
        return '\n'.join(['import PKL.CertF', 'import ' + ch, 'import %sJ' % ch, '', HEAD, '/-! # %s: light whole-box certificates (pkl_emit_v2.py)' % q, '* C0: %s -/' % self.source, '', 'namespace ' + q,
                          'open MixTM5 MixTMKitsW192', '', 'namespace C0', 'noncomputable def radN : List Nat := ' + nats(self.rad), 'noncomputable def rinN : List Nat := ' + nats(self.rin),
                          'noncomputable def pcs : List (List ((Nat × Nat × Nat) × Int)) := [%s]' % ', '.join(
                              '[((0, 0, 0), (%d)), ((%d, %d, %d), (%d))]' % (c, i == 0, i == 1, i == 2, h) for i, (c, h) in enumerate(self.boxes)),
                          'noncomputable def parSt : List (List (Nat × Nat)) := [%s]' % ', '.join(['[]'] * 12), 'noncomputable def lamSt : List (List (Nat × Nat)) := []',
                          'noncomputable def cenSt : List (List (Nat × Nat)) := [%s]' % ',\n  '.join('[%s]' % pair(p, 96) for p in self.cen),
                          'noncomputable def ySt : List (List (List (Nat × Nat))) := [%s]' % ',\n  '.join('[%s]' % ', '.join('[%s]' % pair(p, 96) for p in r) for r in self.Y),
                          'theorem ok : PKL.Fast.certOKF K%d K%d 10 6 96 (monos %d) (monos %d) pcs parSt lamSt cenSt ySt radN rinN 12 %s.body %s.outB %sJ.prog2 %sJ.out2 = true := by decide +kernel' % (
                              self.LR, self.LM, self.deg, self.degY, ch, ch, ch, ch), 'end C0', '', 'end ' + q, ''])

    def region(self):
        r, c, C = self.full + 'R', self.full + 'Q.C0.', self.C
        return '\n'.join(['import NPNP.TubesL', 'import %sQ' % self.full, '', HEAD, 'namespace ' + r, 'open MixTM5 MixTMKitsW192', '', 'namespace W',
                          'noncomputable def B : List Nat := [%s]' % ', '.join(nat(C.V[j]) for j in range(2, 6)),
                          'noncomputable def sq : List (Int × Int × Nat) := [%s]' % ',\n  '.join('(%s, %s, %s)' % (whole(a), whole(b), nat(s)) for a, b, s in self.squares),
                          'noncomputable def tr : NPNP.QT := ' + self.tree_text,
                          'theorem fm : NPNP.formN 12 %sparSt %scenSt = true := by decide +kernel' % (c, c),
                          'theorem sz : NPNP.sizeOK %d 96 %scenSt %srinN B = true := by decide +kernel' % (self.deg, c, c),
                          'theorem rg : NPNP.regOK %d 96 %scenSt %srinN %s %s (%s) (%s) (%s) sq tr = true := by decide +kernel' % (
                              self.deg, c, c, whole(C.D0[0]), whole(C.D0[1]), nat(C.eD[0]), nat(C.eD[1]), nat(self.s0)), 'end W', '', 'end ' + r, ''])

    def tubes(self, k):
        full, q, w, m, key = self.full, self.full + 'Q.C0.', self.full + 'R.W.', '%sT%d' % (self.full, k), 'NPRLMP2.LKeyFS6MP.k9'
        L = ['import PKL.RecL', 'import NPNP.TubesL', 'import KT4S.SplitL', 'import NPRLMP2.LKeyFS6MP', 'import %sQ' % full, 'import %sR' % full, '', HEAD, 'namespace ' + m, 'open MixTM5 MixTMKitsW192', '']
        if CHUNK * k >= self.count:
            raise SystemExit('no such file: ' + m)
        for i in range(CHUNK * k, min(self.count, CHUNK * k + CHUNK)):
            cen, rin = self.C.tube(*self.squares[i])
            rec = self.C.record(cen, rin)
            kill = '(KT4X.kill %s %d)' % (key, int(self.kills[i], 16))
            L += ['namespace T%d' % i, 'noncomputable def st : List (List (Nat × Nat)) := [%s]' % ', '.join('[%s]' % pair(p, 96) for p in cen),
                  'noncomputable def rd : List Nat := [%s]' % ', '.join(map(nat, rin)), 'noncomputable def r : KT4L.Rec := ' + self.record(rec),
                  'noncomputable def b : Nat := nat_lit 0x%x' % E.rectangle(rec),
                  'theorem tk : NPNP.tubeOK %d 96 %scenSt %srinN %sB (%ssq.getD %d (0, 0, 0)) st rd = true := by decide +kernel' % (self.deg, q, q, w, w, i),
                  'theorem cv : PKL.convOK K%d %d 96 %spcs (List.replicate 7 []) st rd r = true := by decide +kernel' % (self.LR, self.deg, q)]
            if self.cut[i] is None:
                L += ['theorem ts : PKL.tstA %s r [%s] b = true := by decide +kernel' % (key, kill[1:-1])]
            else:
                parts = []
                t = self.parts(rec, self.cut[i], [c - h for c, h in zip(*rec[:2])], [c + h for c, h in zip(*rec[:2])], parts)
                L += parts + ['noncomputable def p : KT4S.PT := %s\n' % t, 'theorem ts : KT4S.tstS %s r %s p b = true := by decide +kernel' % (key, kill)]
            L += ['end T%d' % i, '']
        return '\n'.join(L + ['end ' + m, ''])

    def record(self, rec):
        c, h, rows, radii = rec
        return '⟨nat_lit 0x%x, nat_lit 0x%x, [%s], []⟩' % (E.pack192(c), E.pack192(h, False), ',\n  '.join('nat_lit 0x%x' % (E.pack192(z) | r << 3840) for z, r in zip(rows, radii)))

    def parts(self, rec, t, lo, hi, out):
        """the parts of a record, every cut in the middle: their definitions go to out, the tree is returned"""
        if t is None:
            out.append('noncomputable def p%d : KT4L.Rec := %s' % (len(out), self.record(E.part(rec, lo, hi))))
            return '(.leaf 0 p%d)' % (len(out) - 1)
        k, a, b = t
        x = (lo[k] + hi[k]) // 2
        put = lambda v: [x if i == k else y for i, y in enumerate(v)]
        a = self.parts(rec, a, lo, put(hi), out)
        return '(.cut %d (nat_lit %d) %s %s)' % (k, x + E.OFF, a, self.parts(rec, b, put(lo), hi, out))

    def cases(self, f):
        return '\n'.join('  | ⟨%d, _⟩ => %s' % (i, f(i)) for i in range(self.count))

    def together(self):
        n, t = range(self.count), self.tube_name
        lst = lambda s: '[%s]' % ', '.join('%s.%s' % (t(i), s) for i in n)
        return self.shape('X', imports='\n'.join('import %sT%d' % (self.full, c) for c in range((self.count + CHUNK - 1) // CHUNK)), r=lst('r'), b=lst('b'), st=lst('st'), rd=lst('rd'),
                          kc='[%s]' % ', '.join(str(int(x, 16)) for x in self.kills), tk=self.cases(lambda i: t(i) + '.tk'), cv=self.cases(lambda i: t(i) + '.cv'),
                          ts=self.cases(lambda i: '%s %s.ts' % ('PKL.tstA_facts' if self.cut[i] is None else 'KT4S.tstS_facts', t(i))))

    def closing(self):
        return self.shape('PH', tests='\n'.join('theorem tsP_%d : PKL.tstA NPRLMP2.LKeyFS6MP.k9 %s.r [%s.%s] %s.b = true := by decide +kernel' % (i, self.tube_name(i), self.router, self.phase, self.tube_name(i))
                                                for i in range(self.count)), facts=self.cases(lambda i: 'PKL.tstA_facts tsP_%d' % i))
