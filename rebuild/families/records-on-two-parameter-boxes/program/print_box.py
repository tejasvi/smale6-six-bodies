#!/usr/bin/env python3
"""print_box.py TABLE OUTDIR [MODULE ..]

Writes the Lean files of ONE box of the family PPAC from its table (plain text; "-" reads the table from standard input).
Without MODULE all files of the box are written, else only the named ones (for instance PPAC.P000F7S00Recs0).

The lines of a table:
  box NAME | module that the files import | further open namespaces | number of families | name of the record list
  limits   heartbeat limits of Data, PairK, CkB, Leaf and the recursion limit of Leaf ("-" = no such line)
  shape    records a Recs file | records a check file | form of the file PairK (0 none, 1, cp:4:4 or pc:4:4) | then twice 1 or 0: the LPr files
           import PPA1.AllBChunkV1, the definition pairL has its third line
  family   family of every group            group / kill   group and test number of every record
  w0 w1 r0 r1   cell range of every record in the two parameters
  leafbox  six numbers that stand for a group without a record in a piece
  r        one record, 860 whole numbers in the order of the fields: pc 3, h 3, cR 7, cI 7, V 14 x 3, rR 7, rI 7, Y 14 x 14, Y1 3 x 14 x 14
  u        the same fields with n = 2, 90 numbers, for the file UDat
  cut R A..        row R of the LPr files is proved in chunks that begin at 0, A, ..
  ckb FORM A..     the lists in CkB are proved in chunks that begin at 0, A, ..
  piece NAME | cells | records of the cell | 90 numbers of its own ("-" = those of UDat) | escape records of the cell
  escape, egroup, ekill, ew0 .., er    the same for the second list of records (files ERecs, EData, ECk, ELPr, ELPs, ECkB, ELeaf)
  text NAME N      a file that is given as it stands, N lines
"""
import os
import sys

SC = 1 << 80
HDR = 'set_option autoImplicit false\nset_option maxHeartbeats 400000\nset_option Elab.async false\n'
OPENS = ('open HA1.GK L8B.F1.Iv CHTail.LC D3Mult.D3Inst CHTail.URoot D3TH2.Fibre2 CHTail.GK CHTail.Twin HAL1.LP1 HRA1.RA '
         'HRA1.LP1C PPA1')
FK = 'import NPAL1.FastKrawTV2'
CKT = '  NPAL1.FK2.kcheckT_of_TF2 _ (by decide +kernel)'
CKP = '  NPAL1.FK2.posT_of_TF2 _ _ (by decide +kernel)'
DK = '  decide +kernel'
NCLS = 108
CAP = 'PPA1.AllBChunk.allB_'


# ---------------------------------------------------------------- whole numbers and lists in Lean's form
def num(x):
    return '.negSucc %d' % (-int(x) - 1) if x[0] == '-' else '.ofNat ' + x


def l1(xs):
    return '[' + ', '.join(xs) + ']'


def l2(xs, w):
    return '[' + ', '.join(['[' + ', '.join(xs[i:i + w]) + ']' for i in range(0, len(xs), w)]) + ']'


def record(r, n):
    """the record structure of n complex unknowns from its numbers"""
    x = [num(a) for a in r]
    m = 2 * n
    p, out = 0, []
    for k in (3, 3, n, n):
        out.append(l1(x[p:p + k]))
        p += k
    v = l2(x[p:p + 3 * m], 3)
    p += 3 * m
    rr, ri = l1(x[p:p + n]), l1(x[p + n:p + 2 * n])
    p += 2 * n
    y = l2(x[p:p + m * m], m)
    p += m * m
    y1 = '[' + ', '.join(l2(x[p + k * m * m:p + (k + 1) * m * m], m) for k in range(3)) + ']'
    return '{ pc := %s, h := %s, cR := %s, cI := %s, V := %s, rR := %s, rI := %s, Y := %s, Y1 := %s }' % (*out, v, rr, ri, y, y1)


def blocks(name, items, typ):
    b = ['[' + ', '.join(items[i:i + 12]) + ']' for i in range(0, len(items), 12)] or ['[]']
    return 'def %s : List %s := ' % (name, typ) + ' ++ ('.join(b) + ')' * (len(b) - 1)


def tree(var, vals, lo, hi):
    """a table as a balanced tree"""
    if hi - lo == 1:
        return vals[lo]
    mid = (lo + hi) // 2
    return '(if %s < %d then %s else %s)' % (var, mid, tree(var, vals, lo, mid), tree(var, vals, mid, hi))


def quot(p, form='(%d / %d : ℚ)'):
    """p / 2^80 in lowest terms, as a rational of Lean or as a pair of whole numbers"""
    if p == 0:
        return form % (0, 1)
    k = min((p & -p).bit_length() - 1, 80)
    return form % (p >> k, 1 << (80 - k))


# ---------------------------------------------------------------- the files of a box
class Box:
    def __init__(self, t):
        self.__dict__.update(t)
        self.ns = 'PPAC.' + self.mod
        self.bare = 'grp' not in t                # only files that are given as they stand
        if self.bare:
            return
        self.R, self.G = len(self.grp), len(self.fam)
        n1 = self.root == 'N1'
        b = 'b' if self.pmod == 'PPA1C.PieceAV11' else ''
        self.mkT = 'mkTAN' if n1 else 'mkTAF' + b
        self.mkU = 'mkUAN' if n1 else 'mkUAF'
        self.kinds = 'kindsN1' if n1 else 'kindsF1' + b
        self.comm = 'commN2' if n1 else 'commF2'
        self.pdef = 'pieceBN3D' if n1 else 'pieceBF3D' + b
        self.op = OPENS + self.extra + '\n'
        self.eop = OPENS + self.extra + ' PPGE1\n'
        self.key = 'keyN1' if n1 else 'keyF1' if '.K1' in self.extra else None
        first = {}
        for i, g in enumerate(self.grp):
            first.setdefault(g, i)
        ef = {}
        for i, g in enumerate(self.esc['grp'] if self.esc else []):
            ef.setdefault(g, i)
        self.gbox = [(self.rec[first[g]] if g in first else self.esc['rec'][ef[g]])[:6] for g in map(str, range(self.G))]

    # names of all files
    def names(self):
        if self.bare:
            return list(self.lit)
        R, pf, rch = self.R, self.pf, self.rch
        nf = (R + pf - 1) // pf
        out = ['Recs%d' % c for c in range((R + rch - 1) // rch)] + ['Data']
        out += ['UDat'] if self.ud else []
        out += ['PairK'] if self.pairk != '0' else []
        out += ['%s%d' % (k, i) for k in ('CkT', 'CkP', 'LPr') for i in range(nf)] + ['CkB', 'Leaf']
        out += [p['name'] for p in self.pieces]
        E = self.esc
        if E:
            RE = len(E['grp'])
            out += ['ERecs%d' % c for c in range((RE + rch - 1) // rch)] + ['EData', 'ECkB', 'ELeaf']
            out += ['ECk%d' % i for i in range((RE + E['pf'] - 1) // E['pf'])]
            for i in range((RE + E['lpf'] - 1) // E['lpf']):
                out.append('%s%d' % (E['lname'], i))
                if i in E['blocked']:
                    out += ['%s%db%03d' % (E['lname'], i, k) for k in range(len(self.block_rows(i)))]
        have = set(out)
        return out + [k for k in self.lit if k not in have]

    def text(self, k):
        if k in self.lit:
            return self.lit[k]
        for p in self.pieces:
            if p['name'] == k:
                return self.piece(p)
        s = k.rstrip('0123456789')
        i = int(k[len(s):] or 0)
        if s.endswith('b') and s.startswith('EL'):
            return self.block_file(int(s[len(self.esc['lname']):-1]), i)
        if s in ('ELPr', 'ELPs'):
            return self.block_join(i) if i in self.esc['blocked'] else self.elp(i)
        return {'Recs': self.recs, 'ERecs': self.erecs, 'CkT': self.ckt, 'CkP': self.ckp, 'LPr': self.lpr, 'ECk': self.eck}[s](i) if s in (
            'Recs', 'ERecs', 'CkT', 'CkP', 'LPr', 'ECk') else {'Data': self.data, 'UDat': self.udat, 'PairK': self.pairk_file, 'CkB': self.ckb,
                                                              'Leaf': self.leaf, 'EData': self.edata, 'ECkB': self.eckb, 'ELeaf': self.eleaf}[s]()

    def end(self, f, ns=None):
        return '\n'.join(f + ['end %s' % (ns or self.ns), ''])

    def beats(self, k):
        v = self.limits[k]
        return '' if v == '-' else 'set_option maxHeartbeats %s\n' % v

    # ---- records and tables
    def recs(self, c):
        f = ['import ' + self.pmod, '', HDR, 'namespace ' + self.ns, '', self.op, 'noncomputable section', '']
        f += ['noncomputable def d%d : RecD3 := %s' % (i, record(self.rec[i], 7)) for i in range(c * self.rch, min(self.R, (c + 1) * self.rch))]
        return self.end(f + ['', 'end', ''])

    def udat(self):
        u = [num(a) for a in self.ud[:6]]
        return self.end(['import ' + self.pmod, '', HDR, 'namespace ' + self.ns, '', self.op, 'noncomputable section', '',
                         'def cenU : Nat → Int := fun t => %s.getD t 0' % l1(u[:3]), 'def widU : Nat → Int := fun t => %s.getD t 0' % l1(u[3:]),
                         'def udat : RecD3 := %s' % record(self.ud, 2), '', 'end', ''])

    def data(self):
        R, G, nf, T = self.R, self.G, self.nfam, self.mkT
        d = ['import %sRecs%d' % (self.ns, c) for c in range((R + self.rch - 1) // self.rch)] + [
            'import ' + self.pmod, 'import HRA1.PairLeafV1', '', HDR + self.beats(0),
            '/-! # %s (kL16ift1 emit_ppa_v1): %d PP-A %s records of %s in %d (family, box) groups, and the u-disc -/'
            % (self.ns, R, self.root, self.src, G), '', 'namespace ' + self.ns, '', self.op, 'noncomputable section', '']
        FG, FF = '(Fin %d)' % G, '(Fin %d)' % nf

        def byrec(lst, name, vals, typ, ltyp, dflt):
            d.append(blocks(lst, vals, ltyp))
            d.append('def %s (r : Nat) : %s := if r < %d then %s else %s' % (name, typ, R, tree('r', vals, 0, R), dflt))

        def bygrp(lst, name, vals, typ, ltyp):
            d.append(blocks(lst, vals, ltyp))
            d.append('def %s (a : Fin %d) : %s := if a.val < %d then %s else 0' % (name, G, typ, G, tree('a.val', vals, 0, G)))
        bygrp('famL', 'famG', self.fam, 'Fin %d' % nf, FF)
        byrec('grpL', 'grpOf', self.grp, 'Fin %d' % G, FG, '0')
        byrec('kcLL', 'kcL', self.kc, 'Nat', 'Nat', '0')
        for nm, v in (('ta', self.w0), ('tb', self.w1), ('ma', self.r0), ('mb', self.r1)):
            byrec(nm + 'LL', nm + 'Of', v, 'Nat', 'Nat', '0')
        for nm, v in self.ranges():
            bygrp(nm + 'L', nm + 'G', [quot(x) for x in v], 'ℚ', 'ℚ')
        d.append('')
        byrec('leafL', 'leafD', ['d%d' % i for i in range(R)], 'RecD3', 'RecD3', 'd0')
        A, B = '(%s (famG (grpOf r)) (leafD r)).toKDataA' % T, "(%s (famG (grpOf r')) (leafD r')).toKDataA" % T
        d += ['/-- records whose cell-index ranges overlap in w and in rb (only those can meet in a piece) -/',
              "def compat (r r' : Nat) : Bool := decide (max (taOf r) (taOf r') < min (tbOf r) (tbOf r')) &&",
              "  decide (max (maOf r) (maOf r') < min (mbOf r) (mbOf r'))",
              "/-- the pair check of records r, r': same group / common unknowns, or cross-family w-scaled slots -/",
              "def pairL (r r' : Nat) : Bool :=", '  pairOK %s %s' % (A, B),
              "      (decide (grpOf r = grpOf r')) (%s (famG (grpOf r)) (famG (grpOf r'))) 7 sgF ||" % self.comm,
              '    crossOKB %s %s' % (A, B), self.keyline(), '', 'end', '']
        return '\n'.join('noncomputable ' + x if x.startswith('def ') else x for x in self.end(d).split('\n'))

    def ranges(self):
        """the ranges of the two parameters for every group"""
        box = [[int(x) for x in b] for b in self.gbox]
        return (('rlo', [max(0, b[0] - b[3]) for b in box]), ('rhi', [b[0] + b[3] for b in box]),
                ('rblo', [max(0, b[1] - b[4]) for b in box]), ('rbhi', [b[1] + b[4] for b in box]))

    def keyline(self):
        a = ("(%s (famG (grpOf r))) (%s (famG (grpOf r')))" % (self.key, self.key) if self.key else
             "((famG (grpOf r)).val + 7) ((famG (grpOf r')).val + 7)")
        return ('      ' + a + " (max (rloG (grpOf r)) (rloG (grpOf r'))) (min (rhiG (grpOf r)) (rhiG (grpOf r')))"
                " (max (rbloG (grpOf r)) (rbloG (grpOf r'))) (min (rbhiG (grpOf r)) (rbhiG (grpOf r')))" + (
                    " ||\n    pneOK (%s (famG (grpOf r)) (leafD r)).toKDataA (%s (famG (grpOf r')) (leafD r')).toKDataA %s (min (rhiG (grpOf r)) (rhiG (grpOf r')))"
                    % (self.mkT, self.mkT, a) if self.pne else ''))

    def pairk_file(self):
        return self.pairk_own() if self.pairk == '1' else self.pairk_fr()

    def pairk_fr(self):
        """the longer form of the file PairK; cp or pc: the order of its two halves"""
        ns, G, T = self.ns, self.G, self.mkT
        order, s1, s2 = self.pairk.split(':')
        q = [nm + 'G' for nm, _ in self.ranges()]
        L = ['import %sData' % ns, 'import SPSP4.PPAKEq4V1', 'import SPSP4.PPAK5FrV1', 'import SPSP4.BTreeV1', '', 'set_option autoImplicit false',
             'set_option maxHeartbeats 0', 'set_option maxRecDepth 200000', 'set_option Elab.async false', '',
             '/-! # generated by spsplane4 tools/gen_pairk_v4.py from %sData: fast tables, Fr bound tables, BT record lookup, compatF, pair twin '
             'pairLK (crossOKBF5, order %s, slots %s %s). -/' % (ns, order, s1, s2), '', 'namespace ' + ns, '', self.op]
        for nm, v in self.ranges():
            L += ['noncomputable def %sGFr (a : Fin %d) : SPSP4.PPAK.Fr := if a.val < %d then %s else SPSP4.PPAK.fq (%sG a)'
                  % (nm, G, G, tree('a.val', [quot(x, '((%d : Int), %d)') for x in v], 0, G), nm), '']
        A, B = '(%s (famG (grpOf r)) (leafD r)).toKDataA' % T, "(%s (famG (grpOf r')) (leafD r')).toKDataA" % T
        key = self.keyline().strip().replace('(max (', '(SPSP4.PPAK.fmax (').replace('(min (', '(SPSP4.PPAK.fmin (')
        for x in q:
            key = key.replace('(%s (' % x, '(%sFr (' % x)
        a = ("SPSP4.PPAK.pairOKK %s %s\n      (decide (grpOf r = grpOf r')) (%s (famG (grpOf r)) (famG (grpOf r'))) 7 sgF" % (A, B, self.comm))
        b = 'SPSP4.PPAK5.crossOKBF5 SPSP4.PPAK4.formBK %s %s %s %s\n      %s' % (s1, s2, A, B, key)
        L += ["noncomputable def compatF (r r' : Nat) : Bool := decide (max (taOf r) (taOf r') < min (tbOf r) (tbOf r')) &&",
              "  decide (max (maOf r) (maOf r') < min (mbOf r) (mbOf r'))",
              "/-- the pair check of records r, r': same group / common unknowns, or cross-family w-scaled slots -/", '',
              "noncomputable def pairLK (r r' : Nat) : Bool :=", '  ' + (b + ' ||\n    ' + a if order == 'cp' else a + ' ||\n    ' + b), '']
        for x in q:
            L += ['theorem %sFr_tab : ((List.finRange %d).all fun a => decide (%sFr a = SPSP4.PPAK.fq (%s a))) = true := by decide +kernel' % (x, G, x, x),
                  'theorem %sFr_eq (a : Fin %d) : %sFr a = SPSP4.PPAK.fq (%s a) := by' % (x, G, x, x), '  have t := %sFr_tab' % x,
                  '  simp only [List.all_eq_true, List.mem_finRange, decide_eq_true_eq, true_implies, forall_const] at t', '  exact t a', '']
        L += ['theorem compatF_eq : compatF = compat := by', "  funext r r'", '  simp only [compatF, compat]', '',
              'theorem pairLK_eq : pairLK = pairL := by', "  funext r r'",
              '  simp only [pairLK, pairL, SPSP4.PPAK.pairOKK_eq, %s, ← SPSP4.PPAK5.fq_max, ← SPSP4.PPAK5.fq_min, SPSP4.PPAK5.crossOKBF5_fq, '
              'SPSP4.PPAK5.crossOKBG5_eq, SPSP4.PPAK.crossOKBG_formBK4]' % ', '.join(x + 'Fr_eq' for x in q)]
        L += ['  all_goals exact Bool.or_comm _ _'] if order == 'cp' else []
        return '\n'.join(L + ['', 'end ' + ns, ''])

    def pairk_own(self):
        A, B = '(%s (famG (grpOf r)) (leafD r)).toKDataA' % self.mkT, "(%s (famG (grpOf r')) (leafD r')).toKDataA" % self.mkT
        return '\n'.join([
            'import %sData' % self.ns, 'import SPSP4.PPAKEq4V1', '', HDR + self.beats(1),
            '/-! # %s.PairK: the K twin of `pairL` (spsplane4 SPSP4.PPAK: unreduced Int / Nat fractions, proved equal), for the' % self.ns,
            'LPr rows `rw [← pairLK_eq]; decide +kernel` (kL16ift1 emit_ppa_v9). -/', '', 'namespace ' + self.ns, '', self.op,
            'noncomputable section', '', '/-- K twin of `pairL` -/', "def pairLK (r r' : Nat) : Bool :=", '  SPSP4.PPAK.pairOKK %s %s' % (A, B),
            "      (decide (grpOf r = grpOf r')) (%s (famG (grpOf r)) (famG (grpOf r'))) 7 sgF ||" % self.comm,
            '    SPSP4.PPAK.crossOKBG SPSP4.PPAK4.formBK %s %s' % (A, B), self.keyline(), '', 'end', '',
            'theorem pairLK_eq : pairLK = pairL := by', "  funext r r'",
            '  simp only [pairLK, pairL, SPSP4.PPAK.pairOKK_eq, SPSP4.PPAK.crossOKBG_formBK4]', '', 'end ' + self.ns, '',
            '#print axioms %s.pairLK_eq' % self.ns, ''])

    # ---- checks
    def rows(self, i):
        return range(i * self.pf, min(self.R, (i + 1) * self.pf))

    def head(self, imps, op=None):
        return imps + ['', HDR, 'namespace ' + self.ns, '', op or self.op]

    def ckt(self, i):
        f = self.head([FK, 'import %sData' % self.ns])
        for r in self.rows(i):
            f += ['theorem ckT%d : (%s (famG (grpOf %d)) (leafD %d)).kcheckT = true :=' % (r, self.mkT, r, r), CKT, '']
        return self.end(f)

    def ckp(self, i):
        f = self.head([FK, 'import %sData' % self.ns])
        for r in self.rows(i):
            f += ['theorem ckP%d : (%s (famG (grpOf %d)) (leafD %d)).posT ((%s (famG (grpOf %d))).kill (kcL %d)) = true :='
                  % (r, self.mkT, r, r, self.kinds, r, r), CKP, '']
        return self.end(f)

    def lpr(self, i):
        R = self.R
        f = self.head(['import %s%s' % (self.ns, 'PairK' if self.pairk != '0' else 'Data')] + (['import PPA1.AllBChunkV1'] if self.chunks else []))
        prf = DK if self.pairk == '0' else '  rw [← pairLK_eq]; decide +kernel' if self.pairk == '1' else '  rw [← compatF_eq, ← pairLK_eq]; decide +kernel'
        for r in self.rows(i):
            body = "!decide (%d < r') || !compat %d r' || pairL %d r'" % (r, r, r)
            cut = self.cuts.get(r)
            if not cut:
                f += ["theorem ckLP%d : allB %d (fun r' => %s) = true := by" % (r, R, body), prf, '']
                continue
            parts = list(zip([0] + cut, cut + [R]))
            for k, (a, b) in enumerate(parts):
                f += ['theorem ckLP%dc%d : allB %d (fun k => !decide (%d < %d + k) || !compat %d (%d + k) || pairL %d (%d + k)) = true := by'
                      % (r, k, b - a, r, a, r, a, r, a), prf, '']
            term = CAP + 'zero _'
            for k, (a, b) in enumerate(parts):
                term = CAP + "add (fun r' => %s) %d %d\n    (%s) ckLP%dc%d" % (body, a, b - a, term, r, k)
            f += ["theorem ckLP%d : allB %d (fun r' => %s) = true :=" % (r, R, body), '  ' + term, '']
        return self.end(f)

    def inu(self, rv, j):
        u = '(%s udat).toKDataA' % self.mkU
        return '(boxInR %s.toKDataA %s %d || boxInRA %s.toKDataA %s %d)' % (rv, u, j, rv, u, j)

    def ucheck(self):
        return ['theorem ckU : (%s udat).kcheckT = true :=' % self.mkU, CKT, '',
                'theorem ckUs : shapeOK (%s udat).toKDataA 3 cenU widU = true := by' % self.mkU, DK, '']

    def ckb(self):
        R = self.R
        form, cut = self.ckbcut if self.ckbcut else (None, [])
        parts = list(zip([0] + cut, cut + [R]))

        def rv(r):
            return '(%s (famG (grpOf %s)) (leafD %s))' % (self.mkT, r, r)

        def nz(r):
            return ('nzE %s.toKDataA (%s (famG (grpOf %s))).ex &&\n    nzE %s.toKDataA (%s (famG (grpOf %s))).ey'
                    % (rv(r), self.kinds, r, rv(r), self.kinds, r))

        def cin(r):
            return self.inu(rv(r), 0) + ' && ' + self.inu(rv(r), 1)

        def chunked(name, tag, body):
            f = []
            for k, (a, b) in enumerate(parts):
                f += ['theorem %s%d : allB %d (fun k => %s) = true := by' % (tag, k, b - a, body('(%d + k)' % a)), DK, '']
            term = CAP + 'zero _'
            for k, (a, b) in enumerate(parts):
                term = CAP + 'add (fun r => %s) %d %d\n    (%s) %s%d' % (body('r'), a, b - a, term, tag, k)
            return f + ['theorem %s : allB %d (fun r => %s) = true :=' % (name, R, body('r')), '  ' + term, '']

        def whole(name, body):
            return ['theorem %s : allB %d (fun r => %s) = true := by' % (name, R, body('r')), DK, '']
        f = [FK, 'import %sData' % self.ns] + (['import %sUDat' % self.ns] if self.ud else []) + (['import PPA1.AllBChunkV1'] if form else [])
        f += ['', HDR + self.beats(2), 'namespace ' + self.ns, '', self.op]
        if self.ud:
            f += self.ucheck() + (chunked('ckIn', 'ckInc', cin) if form == 'c' else whole('ckIn', cin))
        f += chunked('ckNz', 'ckNzc' if form == 'c' else 'ckNz_c', nz) if form else whole('ckNz', nz)
        return self.end(f)

    def match(self, n, pref, v):
        return ['  | %d, _ => %s%d' % (i, pref, i) for i in range(n)] + ['  | _ + %d, h => absurd h (by omega)' % n, '']

    def leaf(self):
        R, K = self.R, self.kinds
        RV = '(%s (famG (grpOf r)) (leafD r))' % self.mkT
        nf = (R + self.pf - 1) // self.pf
        f = ['import %s%s%d' % (self.ns, k, i) for k in ('CkT', 'CkP', 'LPr') for i in range(nf)] + ['import %sCkB' % self.ns, '', HDR + self.beats(3)]
        f += [] if self.limits[4] == '-' else ['set_option maxRecDepth %s' % self.limits[4], '']
        f += ['namespace ' + self.ns, '', self.op, 'noncomputable section', '',
              'theorem leafT : ∀ r < %d, %s.kcheckT = true := fun r hr =>' % (R, RV), '  match r, hr with'] + self.match(R, 'ckT', 'r')
        f += ['theorem leafP : ∀ r < %d, %s.posT ((%s (famG (grpOf r))).kill (kcL r)) = true :=' % (R, RV, K), '  fun r hr =>',
              '  match r, hr with'] + self.match(R, 'ckP', 'r')
        f += ["theorem leafPr : ∀ r < %d, allB %d (fun r' => !decide (r < r') || !compat r r' || pairL r r') = true :=" % (R, R), '  fun r hr =>',
              '  match r, hr with'] + self.match(R, 'ckLP', 'r')
        if self.ud:
            f += ['theorem leafIn : ∀ r < %d, %s = true ∧' % (R, self.inu(RV, 0)), '    %s = true := fun r hr => by' % self.inu(RV, 1),
                  '  have e := allB_spec %d _ ckIn r hr' % R, '  simpa only [Bool.and_eq_true] using e', '']
        f += ['theorem leafNz : ∀ r < %d, nzE %s.toKDataA (%s (famG (grpOf r))).ex = true ∧' % (R, RV, K),
              '    nzE %s.toKDataA (%s (famG (grpOf r))).ey = true := fun r hr => by' % (RV, K),
              '  have e := allB_spec %d _ ckNz r hr' % R, '  simpa only [Bool.and_eq_true] using e', '', 'end', '']
        return self.end(f)

    # ---- one piece
    def piece(self, p):
        G, R, E = self.G, self.R, self.esc
        sel, selx = p['rec'], p['esc']
        KK, KX = len(sel), len(selx)
        pns = '%s.%s' % (self.ns, p['name'])
        present = {self.grp[i] for i in sel} | ({E['grp'][i] for i in selx} if E else set())
        lb = [num(x) for x in self.leafbox] if self.leafbox else None
        cen, wid = [], []
        for g in range(G):
            b = [num(x) for x in self.gbox[g]] if str(g) in present else lb
            cen.append(l1(b[:3]))
            wid.append(l1(b[3:]))
        ul, uc, cin = [], [], '    (fun n hn => leafIn (idx n) (idx_lt n hn))'
        if p['u']:
            u = [num(a) for a in p['u'][:6]]
            rn = '(%s (famG (tagN n)) (dat n))' % self.mkT
            ul = ['def udat : RecD3 := %s' % record(p['u'], 2), 'def cenU : Nat → Int := fun t => %s.getD t 0' % l1(u[:3]),
                  'def widU : Nat → Int := fun t => %s.getD t 0' % l1(u[3:]), '']
            uc = self.ucheck() + ['theorem ckInP : allB %d (fun n => %s && %s) = true := by' % (KK, self.inu(rn, 0), self.inu(rn, 1)), DK, '']
            cin = '    (fun n hn => by\n      have e := allB_spec %d _ ckInP n hn\n      simpa only [Bool.and_eq_true] using e)' % KK
        el, ep = [], []
        if E:
            RE = len(E['grp'])
            el = [blocks('idxEL', [str(i) for i in selx], 'Nat'), 'def idxE : Nat → Nat := fun n => idxEL.getD n 0',
                  'def gEN : Nat → Fin %d := fun n => grpOfE (idxE n)' % G, 'def kcEN : Nat → Nat := fun n => kcLE (idxE n)',
                  'def datEN : Nat → RecD3 := fun n => leafDE (idxE n)', '',
                  'theorem ckIdxE : allB %d (fun n => decide (idxE n < %d)) = true := by' % (KX, RE), DK, '',
                  'theorem ckSE : allB %d (fun n => shapeOK (mkTE (datEN n)).toKDataA 3 (cenK (gEN n)) (widK (gEN n))) = true := by' % KX, DK, '',
                  'theorem ckMonoE : allB %d (fun i => !decide (i + 1 < %d) || decide (idxE i < idxE (i + 1))) = true := by' % (KX, KX), DK, '',
                  'theorem ckCompatE : allB %d (fun i => allB %d (fun j => !decide (i < j) || compatE (idxE i) (idxE j))) = true := by' % (KX, KX),
                  DK, '', 'theorem ckCompatX : allB %d (fun i => allB %d (fun j => compatET (idx i) (idxE j))) = true := by' % (KK, KX), DK, '',
                  'theorem idxE_lt (n : Nat) (hn : n < %d) : idxE n < %d := by' % (KX, RE), '  have e := allB_spec %d _ ckIdxE n hn' % KX,
                  '  simpa using e', '']
            ep = ['theorem ckPrE_all : ∀ i < %d, allB %d (fun j => !decide (i < j) || pairLE (idxE i) (idxE j)) = true :=' % (KX, KX),
                  '  pairs_of_leaf pairLE compatE idxE leafPrE idxE_lt (mono_of_check idxE %d ckMonoE)' % KX,
                  '    (compat_of_check compatE idxE %d ckCompatE)' % KX, '',
                  'theorem ckPrX_all : ∀ i < %d, allB %d (fun j => pairLET (idx i) (idxE j)) = true :=' % (KK, KX),
                  '  cross_of_leaf pairLET compatET idx idxE leafPrX idx_lt idxE_lt ckCompatX', '']
        f = [FK, 'import %sLeaf' % self.ns] + (['import %sELeaf' % self.ns] if E else []) + [
            '', HDR, '/-! # %s: the PP-A %s record piece of %s on cell(s) %s (kL16ift1 emit_ppa_v1%s) -/' % (
                pns, self.root, self.mod, p['cells'], '; escape tubes ppgFam1 emit_ppa_v15e' if E else ''), '',
            'namespace ' + pns, '', (self.eop if E else self.op) + 'open ' + self.ns, '', 'noncomputable section', '',
            blocks('idxL', [str(i) for i in sel], 'Nat'), 'def idx : Nat → Nat := fun n => idxL.getD n 0',
            'def tagN : Nat → Fin %d := fun n => grpOf (idx n)' % G, 'def kcN : Nat → Nat := fun n => kcL (idx n)',
            'def dat : Nat → RecD3 := fun n => leafD (idx n)',
            'def cenK : Fin %d → Nat → Int := fun a t => (%s.getD a.val []).getD t 0' % (G, l1(cen)),
            'def widK : Fin %d → Nat → Int := fun a t => (%s.getD a.val []).getD t 0' % (G, l1(wid)), ''] + ul + uc + el + [
            'theorem ckIdx : allB %d (fun n => decide (idx n < %d)) = true := by' % (KK, R), DK, '',
            'theorem ckS : allB %d (fun n => shapeOK (%s (famG (tagN n)) (dat n)).toKDataA 3 (cenK (tagN n)) (widK (tagN n))) = true := by'
            % (KK, self.mkT), DK, '',
            'theorem ckMono : allB %d (fun i => !decide (i + 1 < %d) || decide (idx i < idx (i + 1))) = true := by' % (KK, KK), DK, '',
            'theorem ckCompat : allB %d (fun i => allB %d (fun j => !decide (i < j) || compat (idx i) (idx j))) = true := by' % (KK, KK), DK, '',
            'theorem ckRho : allB %d (fun n => rhoBoxOK false (cenK (tagN n)) (widK (tagN n)) (rloG (tagN n)) (rhiG (tagN n))) = true := by' % KK,
            DK, '', 'theorem ckRb : allB %d (fun n => rbBoxOK (cenK (tagN n)) (widK (tagN n)) (rbloG (tagN n)) (rbhiG (tagN n))) = true := by' % KK,
            DK, '', 'theorem idx_lt (n : Nat) (hn : n < %d) : idx n < %d := by' % (KK, R), '  have e := allB_spec %d _ ckIdx n hn' % KK,
            '  simpa using e', '',
            'theorem ckPr_all : ∀ i < %d, allB %d (fun j => !decide (i < j) || pairL (idx i) (idx j)) = true :=' % (KK, KK),
            '  pairs_of_leaf pairL compat idx leafPr idx_lt (mono_of_check idx %d ckMono) (compat_of_check compat idx %d ckCompat)' % (KK, KK),
            ''] + ep + [
            '/-- **the PP-A piece** -/', 'def piece : RGK1.D3G.PieceC (LeadCoreS 1) :=',
            '  %s famG cenK widK rloG rhiG rbloG rbhiG %d tagN kcN dat udat cenU widU' % ('pieceBN3DX' if E else self.pdef, KK),
            '    (fun n hn => leafT (idx n) (idx_lt n hn))', '    (fun n hn => allB_spec %d _ ckS n hn) ckU ckUs' % KK, cin,
            '    (fun n hn => leafNz (idx n) (idx_lt n hn))', '    (fun n hn => leafP (idx n) (idx_lt n hn))',
            '    (fun n hn => allB_spec %d _ ckRho n hn)' % KK, '    (fun n hn => allB_spec %d _ ckRb n hn)' % KK]
        f += ['    ckPr_all %d gEN kcEN datEN' % KX, '    (fun n hn => leafTE (idxE n) (idxE_lt n hn))',
              '    (fun n hn => allB_spec %d _ ckSE n hn)' % KX, '    (fun n hn => leafInE (idxE n) (idxE_lt n hn))',
              '    (fun n hn => leafNzE (idxE n) (idxE_lt n hn))', '    (fun n hn => leafPE (idxE n) (idxE_lt n hn))',
              '    ckPrE_all ckPrX_all (by norm_num)', ''] if E else ['    ckPr_all (by norm_num)', '']
        f += ['example : RGK1.D3G.PieceC (LeadCoreS 1) := piece', '', 'end', '', 'end ' + pns, '', '#print axioms %s.piece' % pns, '']
        return '\n'.join(f)

    # ---- records of the escape chart
    def erecs(self, c):
        E = self.esc
        f = ['import PPGE1.PieceEXV1', '', HDR, 'namespace ' + self.ns, '', self.eop, 'noncomputable section', '']
        f += ['noncomputable def ed%d : RecD3 := %s' % (i, record(E['rec'][i], 7)) for i in range(c * self.rch, min(len(E['grp']), (c + 1) * self.rch))]
        return self.end(f + ['', 'end', ''])

    def edata(self):
        E, G, RE, T = self.esc, self.G, len(self.esc['grp']), self.mkT
        d = ['import %sERecs%d' % (self.ns, c) for c in range((RE + self.rch - 1) // self.rch)] + [
            'import %sData' % self.ns, 'import PPGE1.CrossLeafV1', '', HDR + ('' if E['beats'] == '-' else 'set_option maxHeartbeats %s\n' % E['beats']),
            '/-! # %s: %d escape records (PPGE1, chart PNaE) of %s (emit_ppa_v15e) -/' % (self.ns, RE, self.src), '', 'namespace ' + self.ns, '',
            self.eop, 'noncomputable section', '', blocks('leafLE', ['ed%d' % i for i in range(RE)], 'RecD3'),
            'def leafDE : Nat → RecD3 := fun e => leafLE.getD e ed0', blocks('grpLE', E['grp'], '(Fin %d)' % G),
            'def grpOfE : Nat → Fin %d := fun e => grpLE.getD e 0' % G, blocks('kcLLE', E['kc'], 'Nat'),
            'def kcLE : Nat → Nat := fun e => kcLLE.getD e 0']
        for nm, k in (('ta', 'w0'), ('tb', 'w1'), ('ma', 'r0'), ('mb', 'r1')):
            d += [blocks(nm + 'LLE', E[k], 'Nat'), 'def %sOfE : Nat → Nat := fun e => %sLLE.getD e 0' % (nm, nm)]
        d += ['/-- escape records whose cell ranges overlap -/',
              "def compatE (e e' : Nat) : Bool := decide (max (taOfE e) (taOfE e') < min (tbOfE e) (tbOfE e')) &&",
              "  decide (max (maOfE e) (maOfE e') < min (mbOfE e) (mbOfE e'))",
              '/-- an ordinary record and an escape record whose cell ranges overlap -/',
              'def compatET (r e : Nat) : Bool := decide (max (taOf r) (taOfE e) < min (tbOf r) (tbOfE e)) &&',
              '  decide (max (maOf r) (maOfE e) < min (mbOf r) (mbOfE e))', '/-- the pair check of two escape records (all seven unknowns) -/',
              "def pairLE (e e' : Nat) : Bool :=",
              "  pairOK (mkTE (leafDE e)).toKDataA (mkTE (leafDE e')).toKDataA (decide (grpOfE e = grpOfE e')) (fun c => decide (c < 7)) 7 sgF",
              '/-- the cross check of an ordinary record and an escape record -/', 'def pairLET (r e : Nat) : Bool :=',
              '  pairOK (%s (famG (grpOf r)) (leafD r)).toKDataA (mkTE (leafDE e)).toKDataA false (fun c => decide (c < 2)) 7 sgF ||' % T,
              '    crossOKE (%s (famG (grpOf r)) (leafD r)).toKDataA (mkTE (leafDE e)).toKDataA (keyN1 (famG (grpOf r)))' % T,
              '      (rloG (grpOf r)) (rhiG (grpOf r)) (rbloG (grpOf r)) (rbhiG (grpOf r))', '', 'end', '']
        return '\n'.join('noncomputable ' + x if x.startswith('def ') else x for x in self.end(d).split('\n'))

    def erows(self, i, n):
        return range(i * n, min(len(self.esc['grp']), (i + 1) * n))

    def eck(self, i):
        f = self.head([FK, 'import %sEData' % self.ns], self.eop)
        for e in self.erows(i, self.esc['pf']):
            f += ['theorem ckTE%d : (mkTE (leafDE %d)).kcheckT = true :=' % (e, e), CKT, '',
                  'theorem ckPE%d : (mkTE (leafDE %d)).posT (killPNaE (kcLE %d)) = true :=' % (e, e, e), CKP, '']
        return self.end(f)

    def row(self, e, which, r=None):
        """the two rows of an escape record"""
        if which == 'E':
            r = r or "e'"
            return "!decide (%d < %s) || !compatE %d %s || pairLE %d %s" % (e, r, e, r, e, r)
        r = r or 'r'
        return '!compatET %s %d || pairLET %s %d' % (r, e, r, e)

    def elp(self, i):
        f = self.head(['import %sEData' % self.ns], self.eop)
        for e in self.erows(i, self.esc['lpf']):
            f += ["theorem ckLPE%d : allB %d (fun e' => %s) = true := by" % (e, len(self.esc['grp']), self.row(e, 'E')), DK, '',
                  'theorem ckLPX%d : allB %d (fun r => %s) = true := by' % (e, self.R, self.row(e, 'X')), DK, '']
        return self.end(f)

    def block_rows(self, i):
        """files whose rows are proved in parts of 32: one part a file"""
        out = []
        for e in self.erows(i, self.esc['lpf']):
            for w, n in (('E', len(self.esc['grp'])), ('X', self.R)):
                out += [(e, w, k, min(32, n - 32 * k)) for k in range((n + 31) // 32)]
        return out

    def block_file(self, i, j):
        e, w, k, n = self.block_rows(i)[j]
        v = "e'" if w == 'E' else 'r'
        f = self.head(['import %sEData' % self.ns], self.eop)
        f += ['theorem ckLP%s%d_b%d : allB %d (fun %s => %s) = true := by' % (w, e, k, n, v, self.row(e, w, '(32 * %d + %s)' % (k, v))), DK, '']
        return self.end(f)

    def block_join(self, i):
        E, blk = self.esc, 'PPAC.%sBlk' % self.mod.split('S')[0]
        f = ['import %sEData' % self.ns, 'import %sV1' % blk] + ['import %s%s%db%03d' % (self.ns, E['lname'], i, j) for j in range(len(self.block_rows(i)))]
        f = self.head(f, self.eop)
        for e in self.erows(i, E['lpf']):
            for w, n in (('E', len(E['grp'])), ('X', self.R)):
                K = (n + 31) // 32
                f += ['theorem ckLP%s%d : allB %d (fun %s => %s) = true :=' % (w, e, n, "e'" if w == 'E' else 'r', self.row(e, w)),
                      '  %s.allB_blocks 32 %d %d _ (by decide) (by decide) (fun k hk j hj hl => match k, hk with' % (blk, K, n)]
                f += ['    | %d, _ => allB_spec %d _ ckLP%s%d_b%d j %s' % (k, min(32, n - 32 * k), w, e, k, 'hj' if n - 32 * k >= 32 else '(by omega)')
                      for k in range(K)] + ['    | _ + %d, h => absurd h (by omega))' % K, '']
        return self.end(f)

    def eckb(self):
        RE, rv = len(self.esc['grp']), '(mkTE (leafDE e))'
        return self.end([FK, 'import %sEData' % self.ns, 'import %sUDat' % self.ns, '', HDR + self.beats(2), 'namespace ' + self.ns, '', self.eop,
                         'theorem ckInE : allB %d (fun e => %s && %s) = true := by' % (RE, self.inu(rv, 0), self.inu(rv, 1)), DK, '',
                         'theorem ckNzE : allB %d (fun e => nzE %s.toKDataA (CE.var 6)) = true := by' % (RE, rv), DK, ''])

    def eleaf(self):
        E, RE, rv = self.esc, len(self.esc['grp']), '(mkTE (leafDE e))'
        f = ['import %sECk%d' % (self.ns, i) for i in range((RE + E['pf'] - 1) // E['pf'])]
        f += ['import %s%s%d' % (self.ns, E['lname'], i) for i in range((RE + E['lpf'] - 1) // E['lpf'])] + ['import %sECkB' % self.ns, '', HDR + self.beats(3)]
        f += [] if self.limits[4] == '-' else ['set_option maxRecDepth %s' % self.limits[4], '']
        f += ['namespace ' + self.ns, '', self.eop, 'noncomputable section', '']
        for thm, st, pref in (('leafTE', rv + '.kcheckT = true', 'ckTE'), ('leafPE', rv + '.posT (killPNaE (kcLE e)) = true', 'ckPE'),
                              ('leafPrE', "allB %d (fun e' => !decide (e < e') || !compatE e e' || pairLE e e') = true" % RE, 'ckLPE'),
                              ('leafPrX', 'allB %d (fun r => !compatET r e || pairLET r e) = true' % self.R, 'ckLPX')):
            f += ['theorem %s : ∀ e < %d, %s := fun e he =>' % (thm, RE, st), '  match e, he with'] + self.match(RE, pref, 'e')
        f += ['theorem leafInE : ∀ e < %d, %s = true ∧' % (RE, self.inu(rv, 0)), '    %s = true := fun e he => by' % self.inu(rv, 1),
              '  have h := allB_spec %d _ ckInE e he' % RE, '  simpa only [Bool.and_eq_true] using h', '',
              'theorem leafNzE : ∀ e < %d, nzE %s.toKDataA (CE.var 6) = true := fun e he =>' % (RE, rv), '  allB_spec %d _ ckNzE e he' % RE, '', 'end', '']
        return self.end(f)


# ---------------------------------------------------------------- the table
def read_table(lines):
    t = dict(rec=[], pieces=[], lit={}, cuts={}, ud=None, esc=None, leafbox=None, ckbcut=None)
    it = iter(lines)
    for ln in it:
        k, _, v = ln.rstrip('\n').partition(' ')
        if k == 'r':
            t['rec'].append(v.split())
        elif k == 'er':
            t['esc']['rec'].append(v.split())
        elif k == 'piece':
            a = v.split(' | ')
            t['pieces'].append(dict(name=a[0], cells=a[1], rec=[int(x) for x in a[2].split()], u=None if a[3] == '-' else a[3].split(),
                                    esc=[int(x) for x in a[4].split()] if len(a) > 4 else []))
        elif k == 'cut':
            a = [int(x) for x in v.split()]
            t['cuts'][a[0]] = a[1:]
        elif k == 'box':
            a = v.split(' | ')
            t.update(mod=a[0], pmod=a[1], extra=a[2] if a[2] == '' else ' ' + a[2], nfam=int(a[3]), src=a[4], root='F+' if 'F' in a[0] else 'N1')
        elif k == 'limits':
            t['limits'] = v.split()
        elif k == 'shape':
            a = v.split()
            t.update(rch=int(a[0]), pf=int(a[1]), pairk=a[2], chunks=a[3] == '1', pne=a[4] == '1')
        elif k == 'escape':
            a = v.split()
            t['esc'] = dict(rec=[], pf=int(a[0]), lpf=int(a[1]), lname=a[2], beats=a[3], blocked={int(x) for x in a[4:]})
        elif k in ('family', 'group', 'kill', 'w0', 'w1', 'r0', 'r1'):
            t[{'family': 'fam', 'group': 'grp', 'kill': 'kc'}.get(k, k)] = v.split()
        elif k in ('egroup', 'ekill', 'ew0', 'ew1', 'er0', 'er1'):
            t['esc'][{'egroup': 'grp', 'ekill': 'kc'}.get(k, k[1:])] = v.split()
        elif k == 'leafbox':
            t['leafbox'] = v.split()
        elif k == 'u':
            t['ud'] = v.split()
        elif k == 'ckb':
            a = v.split()
            t['ckbcut'] = (a[0], [int(x) for x in a[1:]])
        elif k == 'text':
            nm, n = v.split()
            t['lit'][nm] = '\n'.join([next(it).rstrip('\n') for _ in range(int(n))])
        elif k:
            raise SystemExit('unknown line in the table: ' + ln[:60])
    return t


def main():
    src, out, only = sys.argv[1], sys.argv[2], sys.argv[3:]
    f = sys.stdin if src == '-' else open(src, encoding='utf-8')
    b = Box(read_table(f))
    want = [m.split('.', 1)[1][len(b.mod):] for m in only] if only else b.names()
    os.makedirs(os.path.join(out, 'PPAC'), exist_ok=True)
    known = set(b.names())
    for k in want:
        if k not in known:
            raise SystemExit('the box %s has no file %s' % (b.mod, k))
        with open(os.path.join(out, 'PPAC', b.mod + k + '.lean'), 'w', encoding='utf-8', newline='\n') as g:
            g.write(b.text(k))


if __name__ == '__main__':
    main()
