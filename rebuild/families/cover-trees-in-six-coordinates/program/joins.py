"""joins.py: the files NSVTop.. that join the certificates of a cover to one sentence about its first box, out of the same trees.
Every piece of a tree (pieces.py) gets a theorem k_c<number>: its box is closed, because the test of its certificate passes and the boxes that it leaves over are closed. They are proved from the last piece to the first one.
GROUPS. No file may hold more than G = 300 pieces. From the bottom up: where a piece together with what hangs below it would have more, the largest one of the trees below it (of equal ones the one with the larger number) begins a group of its own,
then the next one, until the rest fits. The groups are numbered in the order of their first pieces; NSVTop<cover>_g<n> holds group n, group 0 has the sentence for the whole cover (root).
HOLES (the two covers TKC_f<n>): a hole with more than G pieces is joined in groups in the same way (NSVTopTKC_f<n>h<hole>_g<n>); the smaller holes of a batch are packed in the order of their numbers into files of at most G pieces
(NSVTopTKC_f<n>_<batch>b<n>); NSVTopTKC_f<n>_top joins the top tree with all holes."""
G = 300
S = 'Smale6AllMasses.CaseIpB2.'; GLUE = S + 'NSVPol.G53Glue.'
OPEN = 'NSDFormGb NSO2.Tree NSO2.TreeG NSO2.Regions NSTop NSVPol NSVPol.G53Trip NSVPol.G53Glue'.split()
HELP = ('theorem hl_nil {P : Box6 -> Prop} : forall x, x ∈ ([] : List (Prod Box6 Nat)) -> P x.1 := by\n  intro x h\n  cases h\n\n'
        'theorem hl_cons {P : Box6 -> Prop} {b : Box6} {L : List (Prod Box6 Nat)} (h1 : P b) (h2 : forall x, x ∈ L -> P x.1) :\n    forall x, x ∈ ((b, 255) :: L) -> P x.1 := by\n  intro x hx\n  rcases List.mem_cons.mp hx with rfl | hx\n  · exact h1\n  · exact h2 x hx\n\n')
R = '(Reg : NSDFormPoint -> Prop)'; L2 = ' (%s : forall p, ExclL3v6 p -> Reg p)'; U = '(u3c : Real)'; HU = ' (hu : u3c = 1 \\/ u3c = -1)'
# kind of the cover: module with the lemma treeChunk; its name space behind Tree; what the sentence assumes; the same as arguments; the sentence without its box (% = the name space)
KIND = {'Y13TpFC': ('NSVTreeY13TpFCT_v3', 'Y13TpFCW', R + L2 % 'hReg', 'Reg hReg', 'KillOKTpCl %s.ClTree Reg'),
        'Y13TpFG': ('NSVTreeY13TpFGT_v3', 'Y13TpFGW', R + L2 % 'hReg', 'Reg hReg', 'KillOKTpCl %s.ClTree Reg'),
        'Y13TpKG': ('NSVTreeY13TpKGT_v3', 'Y13TpKGW', R + L2 % 'hReg' + ' ' + U, 'Reg hReg u3c', 'KillOKTpCapCl %s.ClTree Reg u3c'),
        'Y13TpKC': ('NSVTreeY13TpKCT_v3', 'Y13TpKCW', R + L2 % 'hReg' + '\n    (hReg1 : forall p, RegNTpCol cT0v3 cZ0v3 cRHOC p -> Reg p) ' + U + HU, 'Reg hReg hReg1 u3c hu', 'KillOKTpCapCl %s.ClTree Reg u3c'),
        'Y13TpCA': ('NSVTreeY13TpCAT_v1', 'Y13TpCAW', R + ' ' + U, 'Reg u3c', 'KillOKCAColR2 Reg u3c'),
        'Y13TpCBp': ('NSVTreeY13TpCBpT_v1', 'Y13TpCBpW', R, 'Reg', 'KillOKCBColR2 Reg (1 : Real)'),
        'Y13TpCBm': ('NSVTreeY13TpCBmT_v1', 'Y13TpCBmW', R, 'Reg', 'KillOKCBColR2 Reg (-1 : Real)'),
        'Y13TmOFC': ('NSVTreeY13TmOFCT_v1', 'Y13TmOFCW', R, 'Reg', 'KillOKTmOCl %s.ClTree Reg'),
        'Y13TmOFG': ('NSVTreeY13TmOFGT_v1', 'Y13TmOFGW', R, 'Reg', 'KillOKTmOCl %s.ClTree Reg'),
        'Y13TmOKG': ('NSVTreeY13TmOKGT_v1', 'Y13TmOKGW', R + ' ' + U, 'Reg u3c', 'KillOKTmOCapCl %s.ClTree Reg u3c'),
        'Y13TmOKC3': ('NSVTreeY13TmOKCT_v2', 'Y13TmOKCW3', R + L2 % 'hRegL2' + '\n    (hReg2 : forall p, RegNTmCol wL13Tm cT0q cZ0v3 cVRCm p -> Reg p) ' + U + HU, 'Reg hRegL2 hReg2 u3c hu', 'KillOKTmOCapCl %s.ClTree Reg u3c'),
        'Y13TmLAC': ('NSVTreeY13TmLACT_v1', 'Y13TmLACW', R + ' ' + U, 'Reg u3c', 'KillOKCATmColR2 Reg u3c'),
        'Y13TmLBpC': ('NSVTreeY13TmLBpCT_v1', 'Y13TmLBpCW', R, 'Reg', 'KillOKCBTmColR2 Reg (1 : Real)'),
        'Y13TmLBmC': ('NSVTreeY13TmLBmCT_v1', 'Y13TmLBmCW', R, 'Reg', 'KillOKCBTmColR2 Reg (-1 : Real)')}


def groups(kids):
    """kids[c] = the pieces that piece c leaves over -> first pieces of the groups in their order, group of each piece"""
    n = len(kids); size = [0] * n; first = {0}
    for c in range(n - 1, -1, -1):
        below = sorted([(size[e], e) for e in kids[c] if e not in first], reverse=True); size[c] = 1 + sum([s for s, _ in below])
        for s, e in below:
            if size[c] <= G: break
            first.add(e); size[c] -= s
    F = sorted(first); place = {c: g for g, c in enumerate(F)}; of = [0] * n
    for c in range(n):
        if c in place: of[c] = place[c]
        for e in kids[c]: of[e] = of[c]          # overwritten above where e begins a group
    return F, of


def cut_into_files(holes):
    """holes: (number, pieces) of the smaller holes of a batch in their order -> list of lists of numbers, one a file"""
    out, n = [], G + 1
    for j, k in holes:
        if n + k > G: out.append([]); n = 0
        out[-1].append(j); n += k
    return out


class Joins:
    """the texts for the covers of one kind; box: box as text"""

    def __init__(self, kind):
        self.module, t, self.given, self.args, k = KIND[kind]; self.kind = kind; self.lemma = GLUE + 'Tree' + t; self.says = k.replace('%s', self.lemma)

    def begin(self, head, imports, space):
        return '/-\n  %s\n-/\n' % head + ''.join(['import %s\n' % m for m in [self.module] + imports]) + '\nset_option autoImplicit false\nset_option maxHeartbeats 4000000\n\nnamespace %s\n\n' % space + ''.join(['open %s%s\n' % (S, o) for o in OPEN]) + '\n' + HELP

    def step(self, name, box, module, below):
        """the theorem for one piece; below: the theorems for the boxes that it leaves over"""
        P = '(P := (fun B => %s B))' % self.says; k = ['(hl_cons %s(%s)' % ('' if i else P + ' ', b + ' ' + self.args) for i, b in enumerate(below)]
        return 'theorem %s %s :\n    %s %s :=\n  %s.treeChunk %s 0 %s 255 (by decide) _ _ %sNSVTreeD.%s.chunk\n    %s\n\n' % (name, self.given, self.says, box, self.lemma, self.args, box, S, module, '\n      '.join(k) + ' hl_nil' + ')' * len(k) if k else '(hl_nil %s)' % P)

    def last(self, name, box, by): return 'theorem %s %s :\n    %s %s :=\n  %s %s\n\n' % (name, self.given, self.says, box, by, self.args)

    def group(self, cover, g, F, of, kids, box, module, head, root_too):
        """file number g of a cover (or of a large hole)"""
        space = GLUE + 'Top.%s.G%05d'; mine = [c for c in range(len(kids)) if of[c] == g]; others = sorted({of[e] for c in mine for e in kids[c]} - {g})
        t = self.begin(head(mine, others), [module[c] for c in mine] + ['NSVTop%s_g%05d' % (cover, k) for k in others], space % (cover, g))
        for c in reversed(mine): t += self.step('k_c%05d' % c, box(c), module[c], [('' if of[e] == g else space % (cover, of[e]) + '.') + 'k_c%05d' % e for e in kids[c]])
        if g == 0: t += self.last('root', box(0), 'k_c00000')
        s = space % (cover, g); return t + 'end %s\n\n#print axioms %s.k_c%05d\n' % (s, s, F[g]) + ('#print axioms %s.root\n' % s if root_too and g == 0 else '')

    def bundle(self, cover, name, holes, trees, module, head):
        """the smaller holes of one file; trees[j] = (kids, box) of hole j"""
        space = GLUE + 'Top.%s.%s' % (cover, name); t = self.begin(head, [module(j, c) for j in holes for c in range(len(trees[j][0]))], space)
        for j in holes:
            kids, box = trees[j]
            for c in range(len(kids) - 1, -1, -1): t += self.step('h%04d_c%05d' % (j, c), box(c), module(j, c), ['h%04d_c%05d' % (j, e) for e in kids[c]])
            t += self.last('root_h%04d' % j, box(0), 'h%04d_c00000' % j)
        return t + 'end %s\n\n#print axioms %s.root_h%04d\n' % (space, space, holes[0])

    def top(self, cover, kids, box, module, where, head):
        """the top tree of a cover with holes; kids: numbers of pieces, or ('hole', j); where[j] = (theorem, module) of hole j"""
        space = GLUE + 'Top.%s.T' % cover; t = self.begin(head, module + sorted({m for _, m in where.values()}), space)
        for c in range(len(kids) - 1, -1, -1): t += self.step('t_c%05d' % c, box(c), module[c], ['t_c%05d' % e if isinstance(e, int) else where[e[1]][0] for e in kids[c]])
        return t + self.last('root', box(0), 't_c00000') + 'end %s\n\n#print axioms %s.root\n' % (space, space)
