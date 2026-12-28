#!/usr/bin/env python3
"""print_row.py TABLE OUTDIR [MODULE ..]

Writes the Lean files of ONE row of the family PMSLAB from its table (plain text; "-" reads the table from standard input).
Without MODULE all files of the row are written, else only the named ones (for instance PMSLAB.PW_d1_1o2_3o4RecV1).

The lines of a table:
  row      name | PW, QW or UW | root | name of the record file | records a Li file | pairs a Sep file
  light    numbers of the records that stand in the files Li
  box C C C | H H H     centre and half width over 2^60
  u / t    a record in Lean's form (structure TubeC: kind, cen, rad, Y, seed, atoms, keys), #abc for the hexadecimal number abc and ~5 for the
           literal 5; u is the record RU, t the records RC0, RC1, ..
  k / n / s   a row of the three matrices KSM, KNM, SGM
  group    class:number of its record, .. ; the lines that follow are the parts of the box for these classes (file Bx, one file Fr a part)
  part C C C | H H H    one part of the box
  f        a record on this part, one for every class of the group, in the order of the classes
  hol A | A A A A A     in place of records: the numbers of the statement holS on this part
  mir N N B | R ..      in place of records: the numbers of the statement chkS on this part
  mirror   class:number | degree | N N .. | B .. | R ..      the numbers of the statement chk or chk2 (file Mi)
  text NAME N      a file that is given as it stands, N lines
"""
import os
import re
import sys

LAY = 'LAY_n3d8s184'
OPT = 'set_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n'
OPT6 = OPT.replace('100000', '1000000')
L3 = '⟨PTMCut.LAY_n3d3s152_ok, by decide, by decide⟩ PTMCut.cut_3_8'
L8 = '⟨LAY_n3d8s184_ok, by decide, by decide⟩ (by decide +kernel)'
DK = '(by decide +kernel)'
HEX, LIT = re.compile(r'#([0-9a-f]+)'), re.compile(r'~(\d+)')
SGW = {212: (3, 0, 0, 0, 3, 0, 0, 0), 214: (3, 0, 0, 4, 5, 4, 4, 2), 216: (3, 0, 0, 2, 1, 2, 2, 4)}


def tube(s):
    return LIT.sub(r'(nat_lit \1)', HEX.sub(r'(nathex% "\1")', s))


def kind(s):
    return int(s[1:s.index(',')])


def lit(x):
    return '(nat_lit %s)' % x


def ints(xs):
    return '[' + ', '.join('(Int.ofNat (nat_lit %d))' % x if x >= 0 else '(Int.negSucc (nat_lit %d))' % (-x - 1) for x in xs) + ']'


def nats(xs):
    return '[' + ', '.join(lit(x) for x in xs) + ']'


def mat(rows):
    return '[' + ',\n  '.join('[' + ', '.join(r) + ']' for r in rows) + ']'


class Row:
    def __init__(self, t):
        self.__dict__.update(t)
        B = self.base
        self.ns = 'PMSLAB.' + self.mod
        self.K = len(self.t)
        self.KT, self.NM = 'PMC1.KS3.KT_' + B, 'PMZ.%s5' % B
        self.TAB, self.TABMOD, self.KTMOD = 'PMC1.CT.TabCornF3%sPMV1.tab_n3d8' % B, 'PMC1.TabCornF3%sPMV1' % B, 'PMC1.KTCornF3%s' % B
        self.open = {}                               # number of the tube of an open class -> how it is shut
        for g, G in enumerate(self.groups):
            G['x'] = any('f' not in p for p in G['parts'])
            for c, i in G['cls']:
                self.open[i] = ('size' if G['x'] else 'fresh', c, g)
        for j, m in enumerate(self.mirrors):
            self.open[m['i']] = ('mirror', m['c'], j)
        self.size = any(v[0] == 'size' for v in self.open.values())
        self.lights = [self.light[a:a + self.chl] for a in range(0, len(self.light), self.chl)]
        lset = set(self.light)
        self.usual = [i for i in range(self.K) if i not in self.open and i not in lset]
        self.sep, cur, cnt = [], [], 0
        for i in range(self.K):
            cur.append(i)
            cnt += self.K - 1 - i
            if cnt >= self.sepp:
                self.sep.append(cur)
                cur, cnt = [], 0
        if cur:
            self.sep.append(cur)

    def mods(self):
        return ['Fr%d_%d' % (g, j) for g, G in enumerate(self.groups) for j in range(len(G['parts']))] + ['Mi%d' % m['i'] for m in self.mirrors]

    def names(self):
        out = ['Rec'] + ['Sep%d' % g for g in range(len(self.sep))] + ['Ch%d' % i for i in self.usual] + ['Li%d' % c for c in range(len(self.lights))]
        out = [k + 'V1' for k in out + ['Ro%d' % i for i in self.open] + ['Bx%d' % g for g in range(len(self.groups))] + self.mods() + ['F']]
        return out + [k for k in self.lit if k not in out]

    def text(self, k):
        if k in self.lit:
            return self.lit[k]
        m = re.match(r'^(Rec|Sep|Ch|Li|Ro|Bx|Fr|Mi|F)(\d*)(?:_(\d+))?V1$', k)
        a = [int(x) for x in m.groups()[1:] if x]
        return {'Rec': self.rec, 'Sep': self.sepf, 'Ch': self.chf, 'Li': self.lif, 'Ro': self.rof, 'Bx': self.bxf, 'Fr': self.frf, 'Mi': self.mif, 'F': self.fv}[m.group(1)](*a)

    # ---- records and ordinary checks
    def rec(self):
        s = 'import PTMCore1.RBCoreV2\nimport PTMCore1.LayV1\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\n\n'
        s += '/-! # %sRecV1 (pmCorner1, gen/emit_tab_leaf_corner_pm_v1.py): root %s of %s\n%d class records, 1 u-tube record (kind 19). -/\n\n' % (
            self.ns, self.root, self.src, self.K)
        s += 'namespace %s\n\nopen PTM PTMCore1\n\ndef CS : List Int := %s\ndef HS : List Nat := %s\n\n' % (self.ns, ints(self.cs), nats(self.hs))
        s += 'theorem box_ok : boxB %s CS HS = true := by decide +kernel\n\nnoncomputable def RU : TubeC := %s\n\n' % (LAY, tube(self.u))
        s += ''.join('noncomputable def RC%d : TubeC := %s\n\n' % (i, tube(q)) for i, q in enumerate(self.t))
        s += 'noncomputable def R : List TubeC := [%s]\n\n' % ', '.join('RC%d' % i for i in range(self.K))
        s += 'def KSM : List (List Nat) := %s\n\ndef KNM : List (List Nat) := %s\n\n' % (mat(self.k), mat(self.n))
        return s + 'def SGM : List (List Bool) := %s\n\nend %s\n' % (mat([['true' if x == '1' else 'false' for x in r] for r in self.s]), self.ns)

    def sepf(self, g):
        s = 'import %sRecV1\nimport PTMCore1.LeafCoreV2\nimport SPSP1.D3PTMSepRowsV1\n\n%snamespace %s\n\nopen PTM PTMCore1 SPSP1.D3PTM\n\n' % (self.ns, OPT, self.ns)
        s += ''.join('theorem s%d : sepRB %s (keysOfC %s R) %d KSM %d 1 = true := by decide +kernel\n\n' % (i, LAY, LAY, self.K, i) for i in self.sep[g])
        return s + 'end %s\n\n' % self.ns + ''.join('#print axioms %s.s%d\n' % (self.ns, i) for i in self.sep[g])

    def chf(self, i):
        return ('import %sRecV1\nimport %s\n\n%snamespace %s\n\nopen PTM PTMCore1\n\ntheorem t%d : chunkBC %s %s (pins %s CS HS) R %d 1 = true := by decide +kernel\n\n'
                'end %s\n\n#print axioms %s.t%d\n') % (self.ns, self.KTMOD, OPT, self.ns, i, LAY, self.KT, LAY, i, self.ns, self.ns, i)

    def lif(self, c):
        B, I = self.base, self.lights[c]
        s = 'import %sRecV1\nimport PMZ.LeafZV3\n' % self.ns + ''.join('import PMZ.O%sK%dV1\n' % (B, k) for k in sorted({kind(self.t[i]) for i in I}))
        s += '\n%snamespace %s\nopen PTM PTMCore1 PMZ\n' % (OPT, self.ns)
        for i in I:
            KN = 'PMZ.%sO.K%d' % (B, kind(self.t[i]))
            s += ('theorem t%d : ZO %s %s CS HS RC%d := by\n  first\n    | exact ZO_of_cut PMZ.%sO.closed (%s.F.cut _ CS HS RC%d %s %s %s %s)\n'
                  '    | exact ZO_of_cut PMZ.%sO.closed (%s.R128.cut _ CS HS RC%d %s %s %s %s)\n    | exact ZO_of_tube %s\n') % (
                i, LAY, self.KT, i, B, KN, i, L3, DK, DK, DK, B, KN, i, L8, DK, DK, DK, DK)
        return s + 'end %s\n' % self.ns + ''.join('#print axioms %s.t%d\n' % (self.ns, i) for i in I)

    # ---- open classes
    def rof(self, i):
        NM = self.NM
        return ('import %sRecV1\nimport PMZ.Part%s5V3\n\n%snamespace %s\nopen PTM PTMCore1 PMZ\n/-- the row tube of an open class, without its exclusion -/\n'
                'noncomputable def RN%d : TubeC := { RC%d with atoms := [] }\ntheorem o%d : ZN %s %s CS HS RC%d := %s.row0 rfl rfl (by\n'
                '  first | exact %s.G5.F.cut _ _ _ _ %s %s %s %s | exact %s.G5.R128.cut _ _ _ _ %s %s %s %s)\nend %s\n#print axioms %s.o%d\n') % (
            self.ns, self.base, OPT, self.ns, i, i, i, LAY, self.KT, i, NM, NM, L3, DK, DK, DK, NM, L8, DK, DK, DK, self.ns, self.ns, i)

    def tree(self, P, c, h, S):
        """the parts as a tree of halvings of the box"""
        if len(S) == 1 and P[S[0]]['cs'] == c and P[S[0]]['hs'] == h:
            return '(.leaf %d)' % S[0]
        for a in range(3):
            if h[a] % 2:
                continue
            q = h[a] // 2
            lo = [i for i in S if P[i]['cs'][a] + P[i]['hs'][a] <= c[a]]
            up = [i for i in S if P[i]['cs'][a] - P[i]['hs'][a] >= c[a]]
            if lo and up and len(lo) + len(up) == len(S):
                h2 = h[:a] + [q] + h[a + 1:]
                try:
                    return '(.node %d %s %s)' % (a, self.tree(P, c[:a] + [c[a] - q] + c[a + 1:], h2, lo), self.tree(P, c[:a] + [c[a] + q] + c[a + 1:], h2, up))
                except ValueError:
                    pass
        raise ValueError('the parts are no tree of halvings')

    def bxf(self, g):
        G, ns = self.groups[g], self.ns
        P = G['parts']
        return ('import PMZ.KillZV3\nimport %sRecV1\n\n%snamespace %s\nopen PTM PTMCore1 PMZ\n/-- the parts of the row box for the classes %s -/\n'
                'def PB%d : List (List Int × List Nat) := [%s]\ndef PT%d : HTree := %s\ntheorem tree_ok%d : treeB PB%d PT%d CS HS = true := by decide +kernel\n'
                'theorem PB_len%d : PB%d.length = %d := by decide +kernel\nend %s\n#print axioms %s.tree_ok%d\n') % (
            ns, OPT, ns, ' '.join(str(c) for c, _ in G['cls']), g, ',\n  '.join('(%s, %s)' % (ints(p['cs']), nats(p['hs'])) for p in P), g,
            self.tree(P, self.cs, self.hs, list(range(len(P)))), g, g, g, g, g, len(P), ns, ns, g)

    def place(self, p):
        """a part in the coordinates of the row box: offsets, factors, power of two"""
        k = 0
        while any((p['cs'][i] - self.cs[i]) * 2 ** k % self.hs[i] or p['hs'][i] * 2 ** k % self.hs[i] for i in range(3)):
            k += 1
        return [(p['cs'][i] - self.cs[i]) * 2 ** k // self.hs[i] for i in range(3)], [p['hs'][i] * 2 ** k // self.hs[i] for i in range(3)], k

    def hyp(self, i):
        return '(hKT : KindsOK %s %s) (hlt : RC%d.kind < %s.length)' % (LAY, self.KT, i, self.KT)

    def shut(self, i):
        return '%s (%s.getD RC%d.kind default) CS HS (decTube %s RC%d) (fun A => menuB %s.S5 A = true)' % (LAY, self.KT, i, LAY, i, self.NM)

    def frf(self, g, j):
        G, ns, B, NM, KT = self.groups[g], self.ns, self.base, self.NM, self.KT
        p = G['parts'][j]
        cn, hn, k = self.place(p)
        b = '(PB%d.getD %d ([], [])).1 (PB%d.getD %d ([], [])).2' % (g, j, g, j)
        head = 'import %sBx%dV1\nimport %sV%d\n\n%snamespace %s\nopen PTM PTMCore1 PMZ SPSP1.D3PTM\n'
        if 'f' not in p:
            i = G['cls'][0][1]
            q = '%d_%d_%d' % (g, j, i)
            s = head % (ns, g, 'PMH.Part' + B, 1, OPT6, ns)
            if 'hol' in p:
                a, r = p['hol']
                s += 'theorem x%s : PMH.holS %s %s %s CS HS RC%d %s %s %d %s %s = true := by decide +kernel\n' % (
                    q, LAY, 'true' if B == 'QW' else 'false', lit(a), i, ints(cn), ints(hn), k, b, ' '.join(lit(x) for x in r))
            else:
                a, r = p['mir']
                s += 'theorem x%s : PMH.%s.chkS %s (%s, %s) %s CS HS RC%d %s %s %s %d %s = true := by decide +kernel\n' % (
                    q, B, nats(SGW[212]), lit(a[0]), lit(a[1]), lit(a[2]), i, nats(r), ints(cn), ints(hn), k, b)
            s += 'theorem z%s (h0 : ZN %s %s CS HS RC%d) %s :\n    PMH.KillMX %s (PMH.%s.XX RC%d.kind) (PMM.Pos2 (1, 0)) %s :=\n  %s\n' % (
                q, LAY, KT, i, self.hyp(i), self.shut(i), B, i, b, ('PMH.%s.hol box_ok rfl x%s h0 hKT hlt' if 'hol' in p else 'PMH.%s.mirS box_ok rfl x%s hKT hlt') % (B, q))
            return s + 'end %s\n#print axioms %s.z%s\n' % (ns, ns, q)
        s = head % (ns, g, 'PMZ.Part%s5' % B, 3, OPT, ns)
        for (c, i), f in zip(G['cls'], p['f']):
            q = '%d_%d_%d' % (g, j, i)
            outs = {int(x) for x in re.findall(r'\.out (\d+)', f)}
            lt = next(a for a, S in (('a', {1, 2, 3, 4, 12}), ('b', {4, 7, 8, 9, 10, 11}), ('c', {0, 1, 2, 3, 4})) if outs <= S)
            KK = '%s.K5%s' % (NM, lt)
            s += 'noncomputable def F%s : TubeC := %s\ntheorem c%s : %s.F.rest %s F%s = true := by decide +kernel\n' % (q, tube(f), q, KK, b, q)
            s += ('theorem f%s : PTMCut.CutR %s %s.KT %s.MT%s %s F%s := by\n  first | exact %s.F.cut _ _ _ _ %s %s %s c%s | exact %s.R128.cut _ _ _ _ %s %s %s c%s\n'
                  % (q, LAY, NM, NM, lt, b, q, KK, L3, DK, DK, q, KK, L8, DK, DK, q))
            s += 'theorem p%s : partB %s %s %s.S5 CS HS RC%d %s F%s %s %s %d = true := by decide +kernel\n' % (q, LAY, KT, NM, i, b, q, ints(cn), ints(hn), k)
            s += 'theorem z%s (h0 : ZN %s %s CS HS RC%d) %s :\n    KillM %s %s :=\n  %s.part %s.closed%s f%s rfl p%s h0 box_ok hKT hlt\n' % (
                q, LAY, KT, i, self.hyp(i), self.shut(i), b, NM, NM, lt.upper(), q, q)
        return s + 'end %s\n' % ns + ''.join('#print axioms %s.z%d_%d_%d\n' % (ns, g, j, i) for _, i in G['cls'])

    def mif(self, i):
        m = next(m for m in self.mirrors if m['i'] == i)
        c, B, ns, two = m['c'], self.base, self.ns, len(m['b']) == 2
        LL = 'PTMCut.LAY_n3d%ds152' % m['deg']
        N, b = [lit(x) for x in m['N']], [lit(x) for x in m['b']]
        s = 'import %sRecV1\nimport PMM.Mir%sV1\n\n%snamespace %s\nopen PTM PTMCore1 PMZ\n/-- class %d: the %smirror check of its row tube -/\n' % (
            ns, B, OPT6, ns, c, 'two-stage ' if two else '')
        s += 'theorem m%d : PMM.%s.%s %s %s %s CS HS RC%d %s = true := by decide +kernel\n' % (
            i, B, 'chk2' if two else 'chk', LL, nats(SGW[c - c % 2]),
            '(%s, %s) (%s, %s) %s %s (nat_lit 6) (nat_lit 4)' % (*N, *b) if two else '(%s, %s) %s' % (*N, *b), i, nats(m['R']))
        s += ('theorem k%d %s : PMM.KillMQ %s (PMM.Pos2 (1, 0)) CS HS :=\n  PMM.%s.%s ⟨%s_ok, by decide, by decide⟩ PTMCut.cut_%d_8 rfl box_ok rfl m%d hKT hlt\n'
              'end %s\n#print axioms %s.k%d\n') % (i, self.hyp(i), self.shut(i).replace('menuB', 'SPSP1.D3PTM.menuB'), B, 'mir2' if two else 'mir', LL, m['deg'], i, ns, ns, i)
        return s

    # ---- the piece
    def excluded(self, i):
        """the statement y.. of one of the classes that do not stand in the files Li and Ch"""
        how, c, g = self.open[i]
        B, KT, TAB, hy = self.base, self.KT, self.TAB, self.hyp(i)
        end = '    rw [← S5_ok] at h\n    exact h⟩\n\n'
        if how == 'mirror':
            return ('/-- class %d: excluded by the mirror check on the whole row box -/\ntheorem y%d : PMM.ZFQ %s %s %s.specM (PMM.Pos2 (1, 0)) CS HS RC%d :=\n'
                    '  Or.inr ⟨o%d, fun hKT hlt => by\n    have h := k%d hKT hlt\n' % (c, i, LAY, KT, TAB, i, i, i)) + end
        P = self.groups[g]['parts']
        n = len(P)
        if how == 'size':
            q = 'PMH.KMX_ %s (PMH.%s.XX RC%d.kind) (PMM.Pos2 (1, 0)) PB%d 0' % (self.shut(i), B, i, g)
            one = [('(z%d_%d_%d o%d hKT hlt)' if 'f' not in p else '(PMH.killMX_K (z%d_%d_%d o%d hKT hlt))') % (g, j, i, i) for j, p in enumerate(P)]
            t = 'theorem w%d_1 %s : %s 1 := PMH.KMX_one %s\n' % (i, hy, q, one[0])
            t += ''.join('theorem w%d_%d %s : %s %d := PMH.KMX_cat (w%d_%d hKT hlt) (PMH.KMX_one (a := 0 + %d) %s)\n' % (i, j + 1, hy, q, j + 1, i, j, j, one[j]) for j in range(1, n))
            return t + ('\n/-- class %d: excluded by its %d parts -/\ntheorem y%d : PMH.ZFX %s %s %s.specM PMH.%s.XX (PMM.Pos2 (1, 0)) CS HS RC%d :=\n  Or.inr ⟨o%d, fun hKT hlt => by\n'
                        '    have h := PMH.killMX_all (w%d_%d hKT hlt) PB_len%d rfl (by decide) tree_ok%d\n' % (c, n, i, LAY, KT, TAB, B, i, i, i, n, g, g)) + end
        q = 'KM_ %s PB%d 0' % (self.shut(i), g)
        t = 'theorem w%d_1 %s : %s 1 := KM_one (z%d_0_%d o%d hKT hlt)\n' % (i, hy, q, g, i, i)
        t += ''.join('theorem w%d_%d %s : %s %d := KM_cat (w%d_%d hKT hlt) (KM_one (a := 0 + %d) (z%d_%d_%d o%d hKT hlt))\n' % (i, j + 1, hy, q, j + 1, i, j, j, g, j, i, i) for j in range(1, n))
        return t + ('\n/-- class %d: excluded by its %d fresh tubes -/\ntheorem y%d : ZF %s %s %s.specM CS HS RC%d :=\n  Or.inr ⟨o%d, fun hKT hlt => by\n'
                    '    have h := killM_all (w%d_%d hKT hlt) PB_len%d rfl (by decide) tree_ok%d\n' % (c, n, i, LAY, KT, TAB, i, i, i, n, g, g)) + end

    def one(self, i):
        """one class in the form in which the list is joined"""
        how = self.open.get(i, ('',))[0]
        lset = set(self.light)
        s = '(ZC_F y%d)' % i if how else '(ZC_ord t%d)' % i if i in lset else '(ZC_of_chunk t%d)' % i
        if self.mirrors or self.size:
            s = '(PMM.ZCQ_F y%d)' % i if how == 'mirror' else '(PMM.ZCQ_of %s)' % s
        if self.size:
            s = '(PMH.ZCX_F y%d)' % i if how == 'size' else '(PMH.ZCX_of %s)' % s
        return s

    def fv(self):
        ns, B, K, KT, TAB, size, mir = self.ns, self.base, self.K, self.KT, self.TAB, self.size, bool(self.mirrors)
        lset = set(self.light)
        s = ''.join('import %s%s%dV1\n' % (ns, 'Ro' if i in self.open else 'Ch', i) for i in range(K) if i not in lset)
        s += ''.join('import %sSep%dV1\n' % (ns, g) for g in range(len(self.sep))) + 'import %s\n' % self.TABMOD
        s += ''.join('import %sLi%dV1\n' % (ns, c) for c in range(len(self.lights))) + ''.join('import %s%sV1\n' % (ns, m) for m in self.mods())
        s += 'import PMZ.LeafZV3\nimport PMZ.Part%s5V3\n\n%s' % (B, OPT)
        s += '/-! # %sV1 (pmCorner1, gen/emit_tab_leaf_corner_pm_v2.py): the corner piece of root %s of %s -/\n\n' % (ns, self.root, self.src)
        s += 'namespace %s\n\nopen PTM PTMCore1 SPSP1.D3PTM SPSP3.D3PTMB PMZ\n\ntheorem S5_ok : %s.specM 5 = %s.S5 := rfl\n\n' % (ns, TAB, self.NM)
        s += ''.join(self.excluded(i) for i in sorted(self.open))
        A = '%s %s %s.specM' % (LAY, KT, TAB)
        if size:
            st, cat = 'PMH.ZCX %s PMH.%s.XX (PMM.Pos2 (1, 0))' % (A, B), '@PMH.ZCX_cat %s PMH.%s.XX (PMM.Pos2 (1, 0))' % (A, B)
        elif mir:
            st, cat = 'PMM.ZCQ %s (PMM.Pos2 (1, 0))' % A, '@PMM.ZCQ_cat %s (PMM.Pos2 (1, 0))' % A
        else:
            st, cat = 'ZC ' + A, '@ZC_cat ' + A
        s += 'theorem c1 : %s CS HS R 0 1 := %s\n\n' % (st, self.one(0))
        s += ''.join('theorem c%d : %s CS HS R 0 %d := %s CS HS R %d 0 1 c%d %s\n\n' % (i + 1, st, i + 1, cat, i, i, self.one(i)) for i in range(1, K))
        s += 'theorem hlen : R.length = %d := by decide +kernel\n\n' % K
        s += 'theorem chunk_all : %s CS HS R 0 R.length := by\n  rw [hlen]\n  exact c%d\n\n' % (st, K)
        s += 'theorem tubeU_ok : tubeBC %s %s (pins %s CS HS) RU = true := by decide +kernel\n\n' % (LAY, KT, LAY)
        s += 'theorem side_ok : sideB %s.nK (fun _ => []) R RU = true := by decide +kernel\n\n' % TAB
        s += 'theorem menu_ok : menuSideB %s.specM R = true := by decide +kernel\n\n' % TAB
        KY = '(keysOfC %s R)' % LAY
        s += 'theorem r0 : sepRB %s %s %d KSM 0 1 = true := s0\n\n' % (LAY, KY, K)
        s += ''.join('theorem r%d : sepRB %s %s %d KSM 0 %d = true := @sepRB_cat %s %s %d KSM %d 0 1 r%d s%d\n\n' % (i, LAY, KY, K, i + 1, LAY, KY, K, i, i - 1, i) for i in range(1, K))
        s += 'theorem sep_ok : sepB %s %s (pairsOf R.length KSM) = true := by\n  rw [hlen]\n  exact sepB_pairsOf_of_rows r%d\n\n' % (LAY, KY, K - 1)
        s += 'theorem sepS_ok : sepSB %s %s (quadsOf R.length KNM SGM) = true := by decide +kernel\n\n' % (LAY, KY)
        s += 'theorem hks_ok : hksBNb2 R KSM KNM SGM %s.ckT %s.xdT = true := by decide +kernel\n\n' % (TAB, TAB)
        s += 'theorem lay_ok : LayOK %s := ⟨%s_ok, by decide, by decide⟩\n\n' % (LAY, LAY)
        call = 'PMH.pieceOfTabX PMH.%s.tab' % B if size else ('PMM.pieceOfTabQ ' if mir else 'PMZ.pieceOfTabZB ') + TAB
        pos = '(PMM.%s.pos (by decide)) ' % B if size or mir else ''
        pos += 'PMH.%s.hX ' % B if size else ''
        s += 'theorem count_ok : 120 ≤ R.length := by\n  rw [hlen]\n  all_goals decide\n\nnoncomputable def piece : RGK1.D3G.PieceC (CHTail.LC.LeadCoreS 1) :=\n'
        s += '  %s lay_ok rfl box_ok rfl R RU side_ok menu_ok %schunk_all tubeU_ok rfl KSM KNM SGM sep_ok sepS_ok hks_ok count_ok\n\nend %s\n\n' % (call, pos, ns)
        return s + ''.join('#print axioms %s.%s\n' % (ns, x) for x in ('chunk_all', 'tubeU_ok', 'side_ok', 'menu_ok', 'sep_ok', 'sepS_ok', 'hks_ok', 'piece'))


def read_table(lines):
    t = dict(t=[], k=[], n=[], s=[], groups=[], mirrors=[], lit={}, light=[])
    it = iter(lines)
    for ln in it:
        k, _, v = ln.rstrip('\n').partition(' ')
        a = v.split(' | ')
        if k == 't':
            t['t'].append(v)
        elif k in ('k', 'n', 's'):
            t[k].append(v.split())
        elif k == 'f':
            t['groups'][-1]['parts'][-1].setdefault('f', []).append(v)
        elif k == 'part':
            t['groups'][-1]['parts'].append(dict(cs=[int(x) for x in a[0].split()], hs=[int(x) for x in a[1].split()]))
        elif k == 'group':
            t['groups'].append(dict(cls=[tuple(int(y) for y in x.split(':')) for x in v.split()], parts=[]))
        elif k == 'hol':
            t['groups'][-1]['parts'][-1]['hol'] = (a[0], a[1].split())
        elif k == 'mir':
            t['groups'][-1]['parts'][-1]['mir'] = (a[0].split(), a[1].split())
        elif k == 'mirror':
            c, i = a[0].split(':')
            t['mirrors'].append(dict(c=int(c), i=int(i), deg=int(a[1]), N=a[2].split(), b=a[3].split(), R=a[4].split()))
        elif k == 'row':
            t.update(mod=a[0], base=a[1], root=a[2], src=a[3], chl=int(a[4]), sepp=int(a[5]))
        elif k == 'light':
            t['light'] = [int(x) for x in v.split()]
        elif k == 'box':
            t['cs'], t['hs'] = [int(x) for x in a[0].split()], [int(x) for x in a[1].split()]
        elif k == 'u':
            t['u'] = v
        elif k == 'text':
            nm, n = v.split()
            t['lit'][nm] = '\n'.join([next(it).rstrip('\n') for _ in range(int(n))])
        elif k:
            raise SystemExit('unknown line in the table: ' + ln[:60])
    return t


def main():
    src, out, only = sys.argv[1], sys.argv[2], sys.argv[3:]
    b = Row(read_table(sys.stdin if src == '-' else open(src, encoding='utf-8')))
    known = b.names()
    want = [m[len(b.ns):] for m in only] if only else known
    os.makedirs(os.path.join(out, 'PMSLAB'), exist_ok=True)
    for k in want:
        if k not in known:
            raise SystemExit('the row %s has no file %s' % (b.mod, k))
        with open(os.path.join(out, 'PMSLAB', b.mod + k + '.lean'), 'w', encoding='utf-8', newline='\n') as g:
            g.write(b.text(k))


if __name__ == '__main__':
    main()
