"""FPK.P.R<part>: all root sets of one part (tile) of a fold row; FPK.R.R<row>: the row, out of its parts, groups of parts or pieces.
Both are printed from the finished Lean text of the fold row (E1FR.F2.PT, E1FR.F2.Row) and from the table that says which light module holds which certificate."""
import re

CS = re.compile(r'^def S(\d+) : Set RG\.BK := (FLW494\.certSetS|HDP1\.certSet|FLW494\.certSetX (?:false|true)|FLW494\.\w+) (HDP1\.Ch\.m([13])k0\.ch) (?:MixTMKitsW192\.)?K(\d+) ((?:MixTMKitsW192\.)?K\d+) (?:MixTMKitsW192\.)?K(\d+) '
                r'FLW494\.(KS|KX|K)\.(\w+)\.M(\d+)\.c(\d+)_pc .*\(cb (\d+)\) \(A2FB1\.PF\.InDBox D\)$', re.M)
HD = 'set_option autoImplicit false\nset_option linter.all false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option Elab.async false\n'
ARG = '(Wc : ℝ → ℝ → Prop) {Cell : ℝ → ℝ → ℝ → Prop} (hC : ∀ ρ2 ρ3 τ, Cell ρ2 ρ3 τ → A2FB1.PF.InDBox %s.D ρ2 ρ3 τ) (hBr : WT1L.BranchRoots3P Wc %s %s.BrT Cell)'


def lst(s, n):
    """elements of the list definition n of a part"""
    m = re.search(r'^noncomputable def %s \(Wc : ℝ → ℝ → Prop\) : List \(Set RG\.BK\) := \[(.*)\]$' % n, s, re.M)
    if not m:
        return None
    e = re.findall(r'(\S+) \((E1FR\.F2\.(\w+)\.(\S+))\.(root|pair) Wc\)', m.group(1))
    assert m.group(1) == ', '.join('%s (%s.%s Wc)' % (a, b, c) for a, b, _, _, c in e), (n, m.group(1)[:200])
    return e


def part(pt, s, crow, K):
    """pt = R<row>_<n>, s = text of E1FR.F2.PT.<pt>, crow = row whose light modules and cell are used, K(certificate module, number) = (light module, number) or None (no kill: its set stays in the residue)"""
    r = pt[1:].rsplit('_', 1)[0]
    T, RB, me = 'E1FR.F2.PT.' + pt, 'E1FR.F2.RB.R' + r.rstrip('u'), 'FPK.P.' + pt
    mods, o, IT, opn = [], [], {}, {}
    for m in re.finditer(r'^namespace E1FR\.F2\.(\w+)\.(\S+)\n(.*?)^end E1FR\.F2\.\1\.\2$', s, re.M | re.S):
        kd, it, b = m.groups()
        if kd == 'PT':
            continue
        ns = 'E1FR.F2.%s.%s' % (kd, it)
        S = [q.groups() for q in CS.finditer(b)]
        N = len(S)
        assert N and N == len(re.findall(r'^def S\d+ ', b, re.M)) and [int(q[0]) for q in S] == list(range(N)) == [int(q[11]) for q in S], (pt, it, N)
        assert re.search(r'\{x \| ∃ n < %d, x ∈ Sf n\}' % N, b), (pt, it)
        X = [None if q[7] == 'KX' else K('FLW494.%s.%s.M%s' % (q[7], q[8], q[9]), int(q[10])) for q in S]
        O = [n for n in range(N) if X[n] is None]
        for q, x in zip(S, X):
            assert x is None or (q[1] == 'FLW494.certSetS') == (q[7] == 'KS') and q[1] in ('FLW494.certSetS', 'HDP1.certSet'), (pt, it, q)
            if x and x[0] not in mods:
                mods.append(x[0])
        opn[ns] = O
        q = 'FPK.P.%s.%s' % (kd, it)
        OL = '[' + ', '.join(map(str, O)) + ']'
        IT[ns] = (q, bool(O))
        o += ['namespace ' + q, 'theorem all : ∀ n < %d, n ∉ (%s : List ℕ) → ∀ b ∈ %s.Sf n, OK2 b := by' % (N, OL, ns)]
        if len(O) == N:
            o += ['  intro n hn ho', '  exact absurd (by interval_cases n <;> decide) ho']
        else:
            o += ['  intro n hn ho', '  interval_cases n'] + ['  · exact absurd (by decide) ho' if X[n] is None else '  · exact %s %s %s_lok h4%s rfl rfl %s.hD %s.hPos %s.hCe %s.k%d' % (
                'kF' if S[n][7] == 'KS' else 'kG', S[n][2], S[n][5], S[n][5].replace('.', ''), RB, RB, me, X[n][0], X[n][1]) for n in range(N)]
        o += ['theorem kf : WDL1.KillFacts {x | ∃ n < %d, x ∈ %s.Sf n} (RO %s) := kf_item %s all' % (N, ns, ('(%s.map %s.Sf)' % (OL, ns)) if O else '[]', OL), 'end ' + q, '']
    G = [(n, lst(s, n)) for n in ('SL', 'SX', 'SW', 'SY', 'SP')]
    kind = re.search(r'^noncomputable def tile .*?FLW494\.(tile\w*) ', s, re.M)
    form = {'tileG': 4, 'tileN': 4, 'tileIZ2': 5}.get(kind and kind[1], 2)       # number of lists of root sets in the tile
    assert [n for n, x in G if x is not None] == {2: ['SL', 'SP'], 4: ['SL', 'SX', 'SY', 'SP'], 5: ['SL', 'SX', 'SW', 'SY', 'SP']}[form], (pt, form)
    G = [g for g in G if g[1] is not None]
    o += ['namespace ' + me, '']
    for n, e in G:
        t, z = 'kl_nil', '[]'
        for a, ns, kd, it, w in reversed(e):
            q, op = IT[ns]
            t = '(%s %s.kf %s)' % ('kl_cons' if op else 'kl_cons0', q, t)
            z = '([%s].map %s.Sf ++ %s)' % (', '.join(map(str, opn[ns])), ns, z) if op else z
        o += ['noncomputable def o%s : List (Set RG.BK) := %s' % (n, z), 'theorem h%s (Wc : ℝ → ℝ → Prop) : ∀ x ∈ %s.%s Wc, WDL1.KillFacts x (RO o%s) := %s' % (n, T, n, n, t), '']
    cls = re.search(r'BranchRoots3P Wc (\d) BrT Cell', s).group(1)
    o.append('/-- residue of the part -/')
    th = ['/-- **all root sets of the tile** -/', 'theorem tileK %s (i : Fin _) : WDL1.KillFacts ((%s.tile Wc hC hBr).sets i) (RO op) :=' % (ARG % (RB, cls, RB), T)]
    if form == 2:
        o += ['noncomputable def op : List (Set RG.BK) := oSL ++ oSP'] + th + ['  kf_two (f := %s.S1 Wc) (g := %s.S2 Wc) (fun i => kl_getD (kl_l (hSL Wc)) i.val) (fun j => kl_getD (kl_r (hSP Wc)) j.val) i' % (T, T)]
    elif form == 5:
        o += ['noncomputable def op : List (Set RG.BK) := (oSL ++ oSX) ++ ((oSW ++ oSY) ++ oSP)',
              'theorem kf_five {n c1 c3 c2 m : ℕ} {S1 : Fin n → Set RG.BK} {SA : Fin c1 → Set RG.BK} {SI : Fin c3 → Set RG.BK} {SD : Fin c2 → Set RG.BK} {S2 : Fin m → Set RG.BK} {R : Set (Set RG.BK)}',
              '    (h1 : ∀ i, WDL1.KillFacts (S1 i) R) (hA : ∀ i, WDL1.KillFacts (SA i) R) (hI : ∀ i, WDL1.KillFacts (SI i) R) (hD : ∀ i, WDL1.KillFacts (SD i) R) (h2 : ∀ i, WDL1.KillFacts (S2 i) R) (i : Fin (n + c1 + c3 + c2 + m)) :',
              '    WDL1.KillFacts (Fin.append (Fin.append (Fin.append (Fin.append S1 SA) SI) SD) S2 i) R := kf_two (kf_two (kf_two (kf_two h1 hA) hI) hD) h2 i'] + th
        o += ['  kf_five (S1 := %s.S1 Wc) (SA := %s.SA Wc) (SI := %s.SI Wc) (SD := %s.SE Wc) (S2 := %s.S2 Wc) (fun i => kl_getD (kl_l (kl_l (hSL Wc))) i.val) (fun i => kl_getD (kl_l (kl_r (hSX Wc))) i.val) '
              '(fun i => kl_getD (kl_r (kl_l (kl_l (hSW Wc)))) i.val) (fun i => kl_getD (kl_r (kl_l (kl_r (hSY Wc)))) i.val) (fun j => kl_getD (kl_r (kl_r (hSP Wc))) j.val) i' % (T, T, T, T, T)]
    else:
        o += ['noncomputable def op : List (Set RG.BK) := (oSL ++ oSX) ++ (oSY ++ oSP)'] + th + ['  kf_four (S1 := %s.S1 Wc) (SA := %s.SA Wc) (SD := %s.SE Wc) (S2 := %s.S2 Wc) (fun i => kl_getD (kl_l (kl_l (hSL Wc))) i.val) '
              '(fun i => kl_getD (kl_l (kl_r (hSX Wc))) i.val) (fun i => kl_getD (kl_r (kl_l (hSY Wc))) i.val) (fun j => kl_getD (kl_r (kl_r (hSP Wc))) j.val) i' % (T, T, T, T)]
    o += ['', 'end ' + me, '']
    g4 = sorted({q[5] for q in CS.findall(s)})
    h = ['import FPK.RowKV1', 'import ' + T] + ['import ' + x for x in sorted(mods, key=lambda x: int(x.split('.M')[-1]))]
    h += ['', HD, '/-! # %s (e1Free1 kdpart_v1.py; INPUT 3, hD): kills of the root sets of the part %s of fold row %s. Residue: the size set and the sets of the certificates without a kill. Standard axioms only. -/' % (me, pt, r), '',
          'open MixTM5 MixTMKits5 HDP1.KL2 FPK', '', 'namespace ' + me, 'theorem hCe : E1FR.leafCe %s.D FPK.C.R%s.C = true := by decide +kernel' % (RB, crow)]
    h += ['theorem h4%s : 4 ≤ %s.L.D := by decide' % (g.replace('.', ''), g) for g in g4] + ['end ' + me, 'open ' + me, '']
    return '\n'.join(h + o + ['#print axioms %s.tileK' % me]) + '\n'


def write(r, imp, op, pf, cls, RB, n, what):
    me = 'FPK.R.R' + r
    return '\n'.join(['import E1FR.F2.Row.R' + r] + imp + ['', HD, '/-! # %s (e1Free1 kdpart_v1.py; INPUT 3, hD): **the kills of ALL root sets of fold row %s** (%d %s): every block of every root set of its tiles, and of the sets of the sign partners, is dead, '
                      'lies in the size set F2HD.SizeSet (2528 / 10000), or in the set of a certificate without a kill (list `op`). Standard axioms only. -/' % (me, r, n, what), '', 'namespace ' + me, '', 'open HDP1.KL2 FPK', '',
                      '/-- the sets of the certificates without a kill -/', 'noncomputable def op : List (Set RG.BK) := ' + op, '', '/-- **the kill of the row**, in the form of the join of hD -/', 'theorem kill %s :' % (ARG % (RB, cls, RB)),
                      '    WDL1.KillSplitP (WDL1.tileSetsU (E1FR.F2.Row.R%s.tiles Wc hC hBr)) (RO op) :=' % r, '  ' + pf, '', 'end ' + me, '', '#print axioms %s.kill' % me]) + '\n'


def tree(t):
    """A ++ B with brackets -> (residue, proof)"""
    t = t.strip()
    d, at = 0, None
    for i, c in enumerate(t):
        d += (c == '(') - (c == ')')
        if d == 0 and t[i:i + 4] == ' ++ ':
            at = i
            break
    if at is None:
        m = re.match(r'^\(?E1FR\.F2\.Row\.(R\w+)\.tiles (Wc \(Cell := .*)$', t)
        if m and t[0] != '(':
            return 'FPK.R.%s.op' % m[1], 'FPK.R.%s.kill %s' % (m[1], m[2])
        assert t[0] == '(' and t[-1] == ')', t[:120]
        return tree(t[1:-1])
    a, b = tree(t[:at]), tree(t[at + 4:])
    return '(%s ++ %s)' % (a[0], b[0]), 'kt_append (%s) (%s)' % (a[1], b[1])


def row(r, s, groups=None):
    """r = <row>, <row>_g<n> or <row><path of a piece>; s = text of E1FR.F2.Row.R<r>; groups = number of the groups of the row, for the wording of the grouped rows of the second kind"""
    t = re.search(r'^noncomputable def tiles .* : List TileU := (.*)$', s, re.M).group(1)
    cls = re.search(r'BranchRoots3P Wc (\d) ', s).group(1)
    base, g = (r.rsplit('_g', 1) + [None])[:2]
    RB = 'E1FR.F2.RB.R' + base.rstrip('u')            # a row with u takes nearly all parts of the row without u
    if t[0] == '[':
        P = [re.fullmatch(r'E1FR\.F2\.PT\.(R\w+)\.tile Wc hC hBr', x)[1] for x in t[1:-1].split(', ')]
        op, pf = '[]', 'kt_nil'
        for p in reversed(P):
            op = '(FPK.P.%s.op ++ %s)' % (p, op)
            pf = '(kt_cons (FPK.P.%s.tileK Wc hC hBr) %s)' % (p, pf)
        what = 'parts' if g is None else 'parts, group %s of the row' % g if groups is None else 'parts, group %s of %d' % (g, groups)
        if base.endswith('u'):
            what = 'parts, %d of them new' % sum('u_' in p for p in P)
        return write(r, ['import FPK.P.' + p for p in P], op, pf, cls, RB, len(P), what)
    G = re.findall(r'E1FR\.F2\.Row\.R%s_g(\d+)\.tiles Wc hC hBr' % r, t)
    if G:
        assert [int(x) for x in G] == list(range(len(G))), 'order of the groups'
        n = len(G)
        op, pf = 'FPK.R.R%s_g%d.op' % (r, n - 1), 'FPK.R.R%s_g%d.kill Wc hC hBr' % (r, n - 1)
        if groups is not None:                         # second kind: with brackets around every step
            pf = '(%s)' % pf
            for j in range(n - 2, -1, -1):
                op = '(FPK.R.R%s_g%d.op ++ %s)' % (r, j, op)
                pf = '(kt_append (FPK.R.R%s_g%d.kill Wc hC hBr) %s)' % (r, j, pf)
            return write(r, ['import FPK.R.R%s_g%d' % (r, j) for j in range(n)], op, pf, cls, RB, n, 'groups')
        for j in range(n - 2, -1, -1):
            op = 'FPK.R.R%s_g%d.op ++ (%s)' % (r, j, op)
            pf = 'kt_append (FPK.R.R%s_g%d.kill Wc hC hBr) (%s)' % (r, j, pf)
        return write(r, ['import FPK.R.R%s_g%d' % (r, j) for j in range(n)], op, pf, cls, RB, n, 'groups')
    PC = re.findall(r'E1FR\.F2\.Row\.(R\w+)\.tiles', t)
    op, pf = tree(t)
    return write(r, ['import FPK.R.' + p for p in sorted(PC)], op, pf, cls, RB, len(PC), 'pieces')
