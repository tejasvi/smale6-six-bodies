#!/usr/bin/env python3
"""print_set.py TABLE OUTDIR [MODULE ..]

Writes the Lean files of ONE set of the family NPXLC1.OAP from its table (plain text; "-" reads the table from standard input).
Without MODULE all files of the set are written, else only the named ones (for instance NPXLC1.OAP.r1sE.C00092G.L0RecV1).

The lines of a table:
  set      name of the set | name of B | version of the kind table (3, 4, 5) | root | versions named in the head lines of leaf, cross and piece files
  shape    records a ChB file | pairs a SepB file | records of B a part of a Cross file
  classes  numbers of the classes of the records of B
  tree     the binary tree: (.node c left right) halves parameter c, (.leaf l)
  box C C C | H H H     centre and half width over 2^60, of B and then of every leaf
  u / t    a record in Lean's form (structure TubeC: kind, cen, rad, Y, seed, atoms, keys), #abc for the hexadecimal number abc and ~5 for the
           literal 5; u is the record RU, t the records RC0, RC1, ..
  k / n / s   a row of the three matrices KSM, KNM, SGM
  leaf     number | name of its record file | kind of its records | CNA, HNA, KAF, BNDU
  x        a row of the matrix KSX
  text NAME N      a file that is given as it stands, N lines
"""
import os
import re
import sys

LAY = 'LAY_n3d8s184'
HDR = 'set_option autoImplicit false\nset_option maxRecDepth 100000\n'
HDR0 = HDR + 'set_option maxHeartbeats 0\n'
DK = 'by decide +kernel'
HEX, LIT = re.compile(r'#([0-9a-f]+)'), re.compile(r'~(\d+)')
TABLES = {'3': ('NPBS3P.CT.TabCornWP3V3.tab_n3d8', '', 'NPBS3P.TabCornWP3V3', 'NPBS3P.KS5.KT_W', 'NPBS3P.KTCornWP3V3'),
          '4': ('NPBS3P.CT.TabCornWP3V4.tab_n3d8', '', 'NPBS3P.TabCornWP3V4', 'NPBS3P.KS6.KT_W', 'NPBS3P.KTCornWP3V4'),
          '5': ('NPBS3P.CT.TabCornWP3V5.tab_n3d8', '.toMask', 'NPBS3P.TabCornWP3V5', 'NPBS3P.KS7.KT_W', 'NPBS3P.KTCornWP3V5')}


def tube(s):
    return LIT.sub(r'(nat_lit \1)', HEX.sub(r'(nathex% "\1")', s))


def ints(xs):
    return '[' + ', '.join('(Int.ofNat (nat_lit %d))' % x if x >= 0 else '(Int.negSucc (nat_lit %d))' % (-x - 1) for x in map(int, xs)) + ']'


def nats(xs):
    return '[' + ', '.join('(nat_lit %s)' % x for x in xs) + ']'


def mat(rows):
    return '[' + ',\n  '.join('[' + ', '.join(r) + ']' for r in rows) + ']'


def bools(rows):
    return mat([['true' if x == '1' else 'false' for x in r] for r in rows])


def cuts(n, k):
    return [(a, min(k, n - a)) for a in range(0, n, k)]


class Set:
    def __init__(self, t):
        self.__dict__.update(t)
        self.TABP, mask, self.TABMOD, self.KT, self.KTMOD = TABLES[self.w]
        self.TAB = self.TABP + mask
        self.new = self.w != '3'
        self.x = '4' if self.new else '3'
        self.NS = 'NPXLC1.OAP.%s.%s' % (self.name, self.btag)
        self.op = 'open PTM PTMCore1 SPSP1.D3PTM SPSP3.D3PTMB NPXLC1.OptA' + (' NPXLC1.OptA5' if self.new else '')
        self.fa = 'NPXLC1.OptA5.' if self.new else ''
        self.nB = len(self.B['t'])
        self.nX = len(self.leaves[0]['t'])
        self.chunks = cuts(self.nB, self.ch)
        self.groups, cur, cnt = [], [], 0
        for i in range(self.nB):
            cur.append(i)
            cnt += self.nB - 1 - i
            if cnt >= self.sepp:
                self.groups.append(cur)
                cur, cnt = [], 0
        if cur:
            self.groups.append(cur)

    def names(self):
        w, x = self.w, self.x
        out = ['RecBV1', 'JoinBXV1', 'JoinBTW%sV1' % w, 'PieceW%sV1' % w] + ['ChB%dW%sV1' % (c, w) for c in range(len(self.chunks))]
        out += ['SepB%dV1' % g for g in range(len(self.groups))]
        for l in range(len(self.leaves)):
            out += ['L%dRecV1' % l, 'L%dXV%s' % (l, x), 'L%dCrossV%s' % (l, x), 'L%dTW%sV1' % (l, w)]
        have = set(out)
        return out + [k for k in self.lit if k not in have]

    def text(self, k):
        if k in self.lit:
            return self.lit[k]
        m = re.match(r'^L(\d+)(Rec|X|Cross|TW)', k)
        if m:
            return {'Rec': self.lrec, 'X': self.lx, 'Cross': self.lcross, 'TW': self.ltw}[m.group(2)](int(m.group(1)))
        m = re.match(r'^(ChB|SepB)(\d+)', k)
        if m:
            return {'ChB': self.chb, 'SepB': self.sepb}[m.group(1)](int(m.group(2)))
        return {'R': self.recb, 'P': self.piece}[k[0]]() if k[0] != 'J' else self.joinbx() if k == 'JoinBXV1' else self.joinbt()

    def mod(self, m):
        return '%s.%s' % (self.NS, m)

    def ax(self, ns, names):
        return ''.join('#print axioms %s.%s\n' % (ns, n) for n in names)

    def data(self, r):
        """centre, half width, records and matrices of B or of a leaf"""
        s = 'def CS : List Int := %s\ndef HS : List Nat := %s\n\n' % (ints(r['cs']), nats(r['hs']))
        s += 'theorem box_ok : boxB %s CS HS = true := %s\n\ntheorem cs3 : CS.length = 3 := rfl\n\n' % (LAY, DK)
        s += 'noncomputable def RU : TubeC := %s\n\ntheorem ukind : RU.kind = 19 := rfl\n\n' % tube(r['u'])
        s += ''.join('noncomputable def RC%d : TubeC := %s\n\n' % (i, tube(q)) for i, q in enumerate(r['t']))
        s += 'noncomputable def R : List TubeC := [%s]\n\n' % ', '.join('RC%d' % i for i in range(len(r['t'])))
        return s + 'def KSM : List (List Nat) := %s\n\ndef KNM : List (List Nat) := %s\n\ndef SGM : List (List Bool) := %s\n\n' % (
            mat(r['k']), mat(r['n']), bools(r['s']))

    def recb(self):
        s = 'import PTMCore1.RBCoreV2\nimport PTMCore1.LayV1\n\n%s\n' % HDR
        s += '/-! # %s (npbXLchart1, gen/gen_optA_v1.py): B record %s root %s of set %s: the %d NON-XL tubes (classes %s), u-tube kind 19 -/\n\n' % (
            self.mod('RecBV1'), self.bt, self.root, self.name, self.nB, self.classes)
        return s + 'namespace %s.B\n\nopen PTM PTMCore1\n\n%send %s.B\n' % (self.NS, self.data(self.B), self.NS)

    def chb(self, c):
        a, k = self.chunks[c]
        s = 'import %s\nimport %s\n\n%s\nnamespace %s.B\n\nopen PTM PTMCore1\n\n' % (self.mod('RecBV1'), self.KTMOD, HDR0, self.NS)
        for i in range(a, a + k):
            s += 'theorem t%d : chunkBC %s %s (pins %s CS HS) R %d 1 = true := %s\n\n' % (i, LAY, self.KT, LAY, i, DK)
        return s + 'end %s.B\n\n' % self.NS + self.ax(self.NS + '.B', ['t%d' % i for i in range(a, a + k)])

    def sepb(self, g):
        s = 'import %s\nimport PTMCore1.LeafCoreV2\nimport SPSP1.D3PTMSepRowsV1\n\n%s\nnamespace %s.B\n\nopen PTM PTMCore1 SPSP1.D3PTM\n\n' % (
            self.mod('RecBV1'), HDR0, self.NS)
        for i in self.groups[g]:
            s += 'theorem s%d : sepRB %s (keysOfC %s R) %d KSM %d 1 = true := %s\n\n' % (i, LAY, LAY, self.nB, i, DK)
        return s + 'end %s.B\n\n' % self.NS + self.ax(self.NS + '.B', ['s%d' % i for i in self.groups[g]])

    def joinbx(self):
        n, K = self.nB, '(keysOfC %s R)' % LAY
        s = ''.join('import %s\n' % self.mod('SepB%dV1' % g) for g in range(len(self.groups))) + 'import LGB.LeafNbV4\n\n%s\n' % HDR0
        s += '/-! # %s (npbXLchart1, gen/gen_optA_v1.py): table-free checks of B %s -/\n\n' % (self.mod('JoinBXV1'), self.bt)
        s += 'namespace %s.B\n\nopen PTM PTMCore1 SPSP1.D3PTM SPSP3.D3PTMB\n\n' % self.NS
        s += 'theorem hlen : R.length = %d := %s\n\ntheorem r0 : sepRB %s %s %d KSM 0 1 = true := s0\n\n' % (n, DK, LAY, K, n)
        for i in range(1, n):
            s += 'theorem r%d : sepRB %s %s %d KSM 0 %d = true := @sepRB_cat %s %s %d KSM %d 0 1 r%d s%d\n\n' % (i, LAY, K, n, i + 1, LAY, K, n, i, i - 1, i)
        s += 'theorem sep_ok : sepB %s %s (pairsOf R.length KSM) = true := by\n  rw [hlen]\n  exact sepB_pairsOf_of_rows r%d\n\n' % (LAY, K, n - 1)
        s += 'theorem sepS_ok : sepSB %s %s (quadsOf R.length KNM SGM) = true := %s\n\n' % (LAY, K, DK)
        s += 'theorem side_ok : sideB 19 (fun _ => []) R RU = true := %s\n\n' % DK
        return s + 'end %s.B\n\n' % self.NS + self.ax(self.NS + '.B', ['sep_ok', 'sepS_ok', 'side_ok'])

    def chain(self, n):
        """the single statements joined to one about the list"""
        P, KT = '(pins %s CS HS)' % LAY, self.KT
        s = 'theorem c1 : chunkBC %s %s %s R 0 1 = true := t0\n\n' % (LAY, KT, P)
        for i in range(1, n):
            s += 'theorem c%d : chunkBC %s %s %s R 0 %d = true := @chunkBC_cat %s %s %s R %d 0 1 c%d t%d\n\n' % (i + 1, LAY, KT, P, i + 1, LAY, KT, P, i, i, i)
        s += 'theorem chunk_all : chunkBC %s %s %s R 0 R.length = true := by\n  rw [hlen]\n  exact c%d\n\n' % (LAY, KT, P, n)
        s += 'theorem tubeU_ok : tubeBC %s %s %s RU = true := %s\n\n' % (LAY, KT, P, DK)
        s += 'theorem menu_ok : menuSideB %s.specM R = true := %s\n\n' % (self.TAB, DK)
        return s + 'theorem hks_ok : hksBNb2 R KSM KNM SGM %s.ckT %s.xdT = true := %s\n\n' % (self.TAB, self.TAB, DK)

    def joinbt(self):
        s = ''.join('import %s\n' % self.mod('ChB%dW%sV1' % (c, self.w)) for c in range(len(self.chunks)))
        s += 'import %s\nimport %s\n\n%s\n' % (self.mod('JoinBXV1'), self.TABMOD, HDR0)
        s += 'namespace %s.B\n\nopen PTM PTMCore1 SPSP1.D3PTM SPSP3.D3PTMB\n\n' % self.NS + self.chain(self.nB)
        return s + 'end %s.B\n\n' % self.NS + self.ax(self.NS + '.B', ['chunk_all', 'tubeU_ok', 'menu_ok', 'hks_ok'])

    # ---- the leaves
    def lrec(self, l):
        L = self.leaves[l]
        kind = '%d XL tubes kind %s' % (len(L['t']), L['kind']) if self.new else '6 XL tubes'
        s = 'import PTMCore1.RBCoreV2\nimport PTMCore1.LayV1\n\n%s\n' % HDR
        s += '/-! # %s (npbXLchart1, gen/gen_optA_v%s.py): leaf %d of B %s = %s (%s, u-tube kind 19, frame map, cross keys) -/\n\n' % (
            self.mod('L%dRecV1' % l), self.gen[0], l, self.bt, L['path'], kind)
        s += 'namespace %s.L%d\n\nopen PTM PTMCore1\n\n' % (self.NS, l) + self.data(L)
        s += 'def CNA : List Int := %s\ndef HNA : List Int := %s\ndef KAF : Nat := %s\ndef BNDU : Nat := %s\n\n' % (ints(L['cn']), ints(L['hn']), L['kaf'], L['bnd'])
        return s + 'def KSX : List (List Nat) := %s\n\nend %s.L%d\n' % (mat(L['x']), self.NS, l)

    def lhead(self, l, doc=''):
        return 'import %s\nimport %s\nimport NPXLC1.OptA.TabV%s\n\n%s\n%snamespace %s.L%d\n\n%s\n\n' % (
            self.mod('L%dRecV1' % l), self.mod('RecBV1'), self.x, HDR0, doc, self.NS, l, self.op)

    def lx(self, l):
        L, BN, LN = self.leaves[l], self.NS + '.B', '%s.L%d' % (self.NS, l)
        s = self.lhead(l) + 'theorem hlen : R.length = %d := %s\n\n' % (len(L['t']), DK)
        s += 'theorem kinds_ok : R.all (fun r => r.kind == %s) = true := %s\n\n' % (L['kind'], DK)
        s += 'theorem side_ok : sideB 19 (fun _ => []) R RU = true := %s\n\n' % DK
        s += 'theorem sep_ok : sepB %s (keysOfC %s R) (pairsOf R.length KSM) = true := %s\n\n' % (LAY, LAY, DK)
        s += 'theorem sepS_ok : sepSB %s (keysOfC %s R) (quadsOf R.length KNM SGM) = true := %s\n\n' % (LAY, LAY, DK)
        s += 'theorem aff_ok : affB %s.CS %s.HS CS HS CNA HNA KAF = true := %s\n\n' % (BN, BN, DK)
        s += 'theorem t0_ok : crossT0BV %s (decTube %s %s.RU).cen (decTube %s RU).cen CNA HNA KAF BNDU = true := %s\n\n' % (LAY, LAY, BN, LAY, DK)
        s += 'theorem r0_ok : R.all (fun r => Nat.ble ((decTube %s r).rad.getD 0 0 + BNDU) ((decTube %s %s.RU).rad.getD 0 0)) = true := %s\n\n' % (LAY, LAY, BN, DK)
        return s + 'end %s\n\n' % LN + self.ax(LN, ['kinds_ok', 'side_ok', 'sep_ok', 'sepS_ok', 'aff_ok', 't0_ok', 'r0_ok'])

    def lcross(self, l):
        BN, LN, c, nX = self.NS + '.B', '%s.L%d' % (self.NS, l), self.chx, len(self.leaves[l]['t'])
        nC = (self.nB + c - 1) // c
        s = self.lhead(l, '/-! # %s (npbXLchart1, gen/gen_optA_v%s.py): leaf %d cross check (crossSepB2: degree-0 test first) in %d chunks of %d B tubes -/\n\n' % (
            self.mod('L%dCrossV%s' % (l, self.x)), self.gen[1], l, nC, c))
        K = '%s (keysOfC %s R) (keysOfC %s %s.R) CNA HNA KAF' % (LAY, LAY, LAY, BN)
        A = '%s %d %s.R.length KSX' % (K, nX, BN)
        s += ''.join('theorem x%d : crossChunk2B %s %d %d = true := %s\n\n' % (i, A, i, c, DK) for i in range(nC))
        ch = '%sfa_zero (fun c => crossChunk2B %s c %d = true)' % (self.fa, A, c)
        for i in range(nC):
            ch = '%sfa_succ (%s) x%d' % (self.fa, ch, i)
        s += 'theorem chunks_ok : ∀ c < %d, crossChunk2B %s c %d = true :=\n  %s\n\n' % (nC, A, c, ch)
        s += 'theorem hm : %s.R.length ≤ %d * %d := %s\n\n' % (BN, nC, c, DK)
        s += 'theorem cross_ok : crossSepB2 %s (pairsXV %d %s.R.length KSX) = true :=\n  crossSepB2_of_chunks hm chunks_ok\n\n' % (K, nX, BN)
        return s + 'end %s\n\n' % LN + self.ax(LN, ['chunks_ok', 'cross_ok'])

    def ltw(self, l):
        L, LN = self.leaves[l], '%s.L%d' % (self.NS, l)
        s = 'import %s\nimport %s\nimport %s\n\n%s\nnamespace %s\n\n%s\n\n' % (self.mod('L%dXV%s' % (l, self.x)), self.KTMOD, self.TABMOD, HDR0, LN, self.op)
        for i in range(len(L['t'])):
            s += 'theorem t%d : chunkBC %s %s (pins %s CS HS) R %d 1 = true := %s\n\n' % (i, LAY, self.KT, LAY, i, DK)
        s += self.chain(len(L['t']))
        s += 'theorem rule_ok : %scrossRuleB %s.ckT %s.xdT %s %s.B.R KSX %d = true := %s\n\n' % (
            self.fa, self.TAB, self.TAB, L['kind'], self.NS, len(L['t']), DK)
        return s + 'end %s\n\n' % LN + self.ax(LN, ['chunk_all', 'tubeU_ok', 'menu_ok', 'hks_ok', 'rule_ok'])

    # ---- the piece
    def piece(self):
        w, x, nL, new, pin = self.w, self.x, len(self.leaves), self.new, self.w == '5'
        kind = self.leaves[0]['kind']
        s = 'import %s\n' % self.mod('JoinBTW%sV1' % w)
        s += ''.join('import %s\nimport %s\n' % (self.mod('L%dTW%sV1' % (l, w)), self.mod('L%dCrossV%s' % (l, x))) for l in range(nL))
        s += 'import %s\n%s\n%s\n' % (self.TABMOD, 'import NPXLC1.OptA.TabPinV1\nimport HK2.NearG.PMCornerBoxV1\n' if pin else 'import NPXLC1.OptA.TabV%s\n' % x, HDR0)
        s += ('/-! # %s (npbXLchart1, gen/gen_optA_v%s.py): the option-(a) piece of class-split set %s / B %s (%d B tubes + %d leaves x %d XL tubes%s)\n'
              'over %s: `piece : RGK1.D3G.PieceC (CHTail.LC.LeadCoreS 1)`, inBase `InBoxNbG4 HK2.Band.gW B.CS B.HS`, Rel `LGB.RelGL 1 (-1) HK2.Band.gW`. -/\n\n') % (
            self.mod('PieceW%sV1' % w), self.gen[2], self.name, self.bt, self.nB, nL, self.nX,
            '' if not new else ', per-leaf xkL in {13,15%s}' % (',17' if pin else ''), self.TAB)
        s += 'namespace %s\n\n%s\n\ndef TREE : SplitT := %s\n\n' % (self.NS, self.op.replace('D3PTMB ', 'D3PTMB LGB '), self.tree)

        def ll(f):
            return '[' + ', '.join('L%d.%s' % (l, f) for l in range(nL)) + ']'
        if new:
            s += 'def XKL : List Nat := [%s]\n' % ', '.join(L['kind'] for L in self.leaves)
        for c, n, ty, f in (('', 'CSL', '(List Int)', 'CS'), ('', 'HSL', '(List Nat)', 'HS'), ('noncomputable ', 'RLL', '(List TubeC)', 'R'),
                            ('noncomputable ', 'RUL', 'TubeC', 'RU'), ('', 'KSML', '(List (List Nat))', 'KSM'), ('', 'KNML', '(List (List Nat))', 'KNM'),
                            ('', 'SGML', '(List (List Bool))', 'SGM'), ('', 'CNL', '(List Int)', 'CNA'), ('', 'HNL', '(List Int)', 'HNA'),
                            ('', 'KL', 'Nat', 'KAF'), ('', 'BNDL', 'Nat', 'BNDU'), ('', 'KSXL', '(List (List Nat))', 'KSX')):
            s += '%sdef %s : List %s := %s\n' % (c, n, ty, ll(f))
        s += ('\nnoncomputable def MR : MergeR :=\n  ⟨B.CS, B.HS, B.R, B.RU, B.KSM, B.KNM, B.SGM, %s, %d, TREE, %d, fun l => CSL.getD l [], fun l => HSL.getD l [],\n'
              '    fun l => RLL.getD l [], fun l => RUL.getD l default, fun l => KSML.getD l [], fun l => KNML.getD l [],\n'
              '    fun l => SGML.getD l [], fun l => CNL.getD l [], fun l => HNL.getD l [], fun l => KL.getD l 0, fun l => BNDL.getD l 0,\n'
              '    fun l => KSXL.getD l []⟩\n\n') % ('fun l => XKL.getD l 13' if new else kind, self.nX, nL)
        s += 'theorem split_ok : splitOK TREE B.CS B.HS = true := %s\n\n' % DK
        s += 'theorem leaves_ok : leavesOf TREE B.CS B.HS = (List.range %d).map (fun l => (l, CSL.getD l [], HSL.getD l [])) := by\n  decide +kernel\n\n' % nL
        s += 'theorem lay_ok : LayOK %s := ⟨%s_ok, by decide, by decide⟩\n\n' % (LAY, LAY)
        if new:
            s += 'theorem xk_all : ∀ l, MR.xkL l < 19 := xkL_lt_of_all (by decide : XKL.all (fun k => Nat.blt k 19) = true) (by decide : 13 < 19)\n\n'
        s += ('theorem bchk : BChk %s MR :=\n  ⟨B.box_ok, B.cs3, B.side_ok, B.menu_ok, B.chunk_all, B.tubeU_ok, B.ukind, B.sep_ok, B.sepS_ok, B.hks_ok,\n'
              '    %s, split_ok, leaves_ok, by decide +kernel⟩\n\n') % (self.TAB, 'xk_all' if new else '(show %s < 19 by decide)' % kind)
        for l in range(nL):
            s += ('theorem lchk%d : LeafChk %s MR %d :=\n  ⟨' % (l, self.TAB, l)
                  + ', '.join('L%d.%s' % (l, f) for f in ('box_ok', 'cs3', 'hlen', 'side_ok', 'menu_ok', 'chunk_all', 'tubeU_ok', 'ukind')) + ',\n    '
                  + ', '.join('L%d.%s' % (l, f) for f in ('kinds_ok', 'sep_ok', 'sepS_ok', 'hks_ok', 'aff_ok', 'cross_ok', 't0_ok', 'r0_ok', 'rule_ok')) + '⟩\n\n')
        ch = '%sfa_zero (fun l => LeafChk %s MR l)' % (self.fa, self.TAB)
        for l in range(nL):
            ch = '%sfa_succ (%s) lchk%d' % (self.fa, ch, l)
        s += 'theorem hLf : ∀ l < MR.nL, LeafChk %s MR l :=\n  %s\n\n' % (self.TAB, ch)
        head = '/-- **the option-(a) piece of B %s** -/\nnoncomputable def piece : RGK1.D3G.PieceC (CHTail.LC.LeadCoreS 1) :=\n' % self.bt
        data = 'theorem piece_data : piece.inBase = InBoxNbG4 HK2.Band.gW B.CS B.HS ∧ piece.Rel = RelGL 1 (-1) HK2.Band.gW :=\n'
        if pin:
            A = '%s MR lay_ok rfl rfl hpin bchk hLf' % self.TABP
            s += 'theorem dom_ok : HK2.NearG.PMC.inCornerDomWB B.CS B.HS = true := %s\n\n' % DK
            s += ('theorem hpin : ∀ P, InBoxNbG4 HK2.Band.gW MR.csB MR.hsB P → HK2.NearG.PMC.CornerDomW P :=\n'
                  '  HK2.NearG.PMC.inCornerDomW_of_B (cs := B.CS) (hs := B.HS) rfl dom_ok\n\n')
            s += '%s  MergeR.piecePin %s\n\n%s  ⟨(MergeR.piecePin_data %s).1, (MergeR.piecePin_data %s).2.1⟩\n\n' % (head, A, data, A, A)
        else:
            A = '%s MR lay_ok rfl rfl bchk hLf' % self.TAB
            s += '%s  MergeR.piece %s\n\n%s  MergeR.piece_data %s\n\n' % (head, A, data, A)
        return s + 'end %s\n\n' % self.NS + self.ax(self.NS, (['dom_ok', 'hpin'] if pin else []) + ['bchk', 'hLf', 'piece', 'piece_data'])


def read_table(lines):
    t = dict(leaves=[], lit={})
    cur = None
    it = iter(lines)
    for ln in it:
        k, _, v = ln.rstrip('\n').partition(' ')
        if k in ('k', 'n', 's', 'x'):
            cur[k].append(v.split())
        elif k == 't':
            cur['t'].append(v)
        elif k == 'u':
            cur['u'] = v
        elif k == 'box':
            a, b = v.split(' | ')
            cur['cs'], cur['hs'] = a.split(), b.split()
        elif k == 'leaf':
            a = v.split(' | ')
            m = a[3].split()
            cur = dict(t=[], k=[], n=[], s=[], x=[], path=a[1], kind=a[2], cn=m[:3], hn=m[3:6], kaf=m[6], bnd=m[7])
            t['leaves'].append(cur)
        elif k == 'set':
            a = v.split(' | ')
            t.update(name=a[0], btag=a[1], bt=a[1][:-1] if a[1].endswith('G') else a[1], w=a[2], root=a[3], gen=a[4].split())
            cur = t['B'] = dict(t=[], k=[], n=[], s=[])
        elif k == 'shape':
            t['ch'], t['sepp'], t['chx'] = map(int, v.split())
        elif k in ('classes', 'tree'):
            t[k] = v
        elif k == 'text':
            nm, n = v.split()
            t['lit'][nm] = '\n'.join([next(it).rstrip('\n') for _ in range(int(n))])
        elif k:
            raise SystemExit('unknown line in the table: ' + ln[:60])
    return t


def main():
    src, out, only = sys.argv[1], sys.argv[2], sys.argv[3:]
    b = Set(read_table(sys.stdin if src == '-' else open(src, encoding='utf-8')))
    known = b.names()
    want = [m[len(b.NS) + 1:] for m in only] if only else known
    d = os.path.join(out, *b.NS.split('.'))
    os.makedirs(d, exist_ok=True)
    for k in want:
        if k not in known:
            raise SystemExit('the set %s has no file %s' % (b.NS, k))
        with open(os.path.join(d, k + '.lean'), 'w', encoding='utf-8', newline='\n') as g:
            g.write(b.text(k))


if __name__ == '__main__':
    main()
