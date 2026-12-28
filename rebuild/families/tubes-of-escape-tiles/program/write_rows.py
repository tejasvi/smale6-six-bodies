"""write_rows.py: the files about a whole row, that is about its four tubes (arms re+, re-, im+, im-) together; called by write_tube.py
  WNP_<row>, WXP_<row>    the tests of all tiles once more as records, and out of them `colFacts`: the set of all points in the tiles is closed, and so on (README.md)
  WXK_<row>, H2EKT_<row>  a test for every tile by which it holds no solution of a certain kind; H2EKT gives every tile a small tree for it
Everything follows from the tables of the tubes and the line of the row in rows.tsv.xz.  Its last two fields: two digits, the form of WNP or WXP (heads/facts<digit>.txt, 0 = there is none) and the form of H2EKT
(heads/kills<digit>.txt, 0 = none); and the trees, one letter for every tile, in the order rp, rm, ip, im: 2, 4, 6, 8 = one leaf of that kind, a = leaf 10, b = leaf 11, s = cut in two by sHr, with the leaves 10 and 11."""
import os
import write_tube as w
ARMS = ('re+', 'rp'), ('re-', 'rm'), ('im+', 'ip'), ('im-', 'im'); LEAF = '(EHTree.leaf %s)'; TREE = dict({d: LEAF % d for d in '2468'}, a=LEAF % 10, b=LEAF % 11, s='(EHTree.sHr %s %s)' % (LEAF % 10, LEAF % 11))
head = lambda f: open(os.path.join(w.HERE, 'heads', f + '.txt'), encoding='utf-8').read()

def every(proofs, end="forall_nil'", cons='List.forall_mem_cons.2 ⟨%s, '):
    """a proof that all members of a list have a property, out of the proofs for the members"""
    return ''.join(cons % p for p in proofs) + end + '⟩' * len(proofs)

def facts(name, tubes, form):
    """the body of WNP_<name> (form 1 or 2) or WXP_<name> (form 3), and its import lines"""
    lo, hi = tubes[0][7:]; C = tubes[0][0][:2] + 'C_' + name; rec = 'chkRec' if form == '3' else 'chkRecN'; holds = rec + ' (%d) (%d) ' % (lo, hi); body, imports = [], []; add = body.append
    first = tubes[0][3]; KA, KB, HMIN = min(t[2][0] for t in first), max(t[2][1] for t in first), first[0][3][0]            # the interval of the parameter, and where the arms begin
    def forall(what, members, proofs): add('theorem %s : ∀ %s %s r = true :=\n  %s' % (what, members, holds.rstrip(), every(proofs)))
    for d, ((sign, a), (tube, _, _, T, F, LT, LF, _, _)) in enumerate(zip(ARMS, tubes)):
        steps = [[]]
        for i, t in enumerate(T): steps.append([i]) if t[0] == len(steps) else steps[-1].append(i)
        nb = [len({T[i][2] for i in s}) for s in steps]; M = [len(s) // n for s, n in zip(steps, nb)]; files = (len(T) + len(F) + 59) // 60; imports += ['import ' + tube] + ['import %s_%s_%02d' % (C, a, i) for i in range(files)]
        def record(r, tile, number, L):
            """a tile with its tests as a record, and the proof that they hold, out of its theorem in the file of tests"""
            its = ['⟨0, cbZero, cbZero, dTile, 0, 0, 0⟩'] * (tile[0] == 'T')
            for kind, x, h, to in L: its.append('⟨%d, %s, %s, %s⟩' % ({'Im': 1, 'Re': 2, 'In': 3}[kind], w.box(x + (0, 0)), w.box(h), 'dTile, 0, 0, 0' if kind != 'In' else '%s.%s, 1, %s, 0' % (tube, to, to[1:]) if to[0] == 'F' else '%s.%s, 0, %s' % (tube, to, to[1:].replace('_', ', '))))
            n = len(its); part = lambda k: 'andL (' * k + '%s_%s_%02d.%s_all' % (C, a, number // 60, tile) + ')' * k
            add('noncomputable def %s : TRec := ⟨%s.%s, %s.V%s, [%s]⟩' % (r, tube, tile, tube, tile.lstrip('T'), ',\n    '.join(its)))
            add('theorem %s_ok : %s%s = true :=\n  %s_mk (%s)\n    (%s)' % (r, holds, r, rec, part(n), every(['andR (%s)' % part(k) for k in range(n - 1, -1, -1)], 'fun _ h => absurd h (by simp)'))); return r
        add('/-! ### arm %s (dir %d), data %s%s -/' % (sign, d, tube, '; nb %s, M %s' % (nb, M) if form == '2' else '')); rows = []
        for k, s in enumerate(steps):
            R = [record('%s_R%d_%s' % (a, k, '%d_%d' % (j % nb[k], j // nb[k]) if form == '2' else j), 'T%d_%d' % (k, j), i, LT[i]) for j, i in enumerate(s)]; rows.append('%s_row%d' % (a, k))
            add('noncomputable def %s : List TRec := [%s]' % (rows[-1], ', '.join(R))); forall(rows[-1] + '_ok', 'r ∈ %s,' % rows[-1], [r + '_ok' for r in R])
        R = [record('%s_F%d' % (a, i), 'F%d' % i, len(T) + i, L) for i, L in enumerate(LF)]
        add('noncomputable def %s_rows : List (List TRec) := [%s]' % (a, ', '.join(rows))); forall(a + '_rows_ok', 'row ∈ %s_rows, ∀ r ∈ row,' % a, [r + '_ok' for r in rows])
        add('noncomputable def %s_faces : List TRec := [%s]' % (a, ', '.join(R))); add('theorem %s_faces_ok : ∀ f ∈ %s_faces, %sf = true :=\n  %s' % (a, a, holds, every([r + '_ok' for r in R])))
        add('noncomputable def arm_%s : ArmRec := ⟨%d, %s_rows, %s_faces⟩' % (a, d, a, a))
        if form == '2': add('noncomputable def arm3_%s : ArmRec3 := ⟨arm_%s, %s, %s⟩' % (a, a, nb, M))
    values = dict(BOX='(%d) (%d) (%d)' % (KA, KB, HMIN), KA=KA, KB=KB, LO=lo, HI=hi, HMIN=HMIN)
    for a in ('rp', 'rm', 'ip', 'im'): add('theorem chk%s_%s : chkArm%s arm%s_%s %s = true := by decide +kernel' % (('3', a, '3', '3', a, values['BOX']) if form == '2' else ('', a, '', '', a, values['BOX'])))
    return '\n'.join(imports), '\n\n'.join(body), values

def kills(tubes, trees, form):
    """the body of H2EKT_<row>, and the number of its tiles"""
    test = 'chkTileKill' + {'3': '3', '4': '0'}.get(form, ''); L, tiles = [], [(t[0], 'T%d_%d' % q[:2], sign.replace('+', 'p').replace('-', 'm')) for (sign, _), t in zip(ARMS, tubes) for q in t[3]]
    for (tube, n, arm), c in zip(tiles, trees): L += ['%sdef t_%s_%s : EHTree := %s' % ('' if form in '14' else 'noncomputable ', n, arm, TREE[c]), 'theorem %s_%s_kill : %s %s.%s t_%s_%s = true := by decide +kernel' % (n, arm, test, tube, n, n, arm)]
    parts = [tiles[i:i + 64] for i in range(0, len(tiles), 64)]; m = len(parts) - 1
    for i, P in enumerate(parts):
        L += ['', 'noncomputable def tiles%d : List TTile := [%s]' % (i, ', '.join('%s.%s' % t[:2] for t in P)),
              'theorem kill%d : ∀ T ∈ tiles%d, ∃ t : EHTree, %s T t = true :=\n  %s' % (i, i, test, every(['⟨t_%s_%s, %s_%s_kill⟩' % (n, arm, n, arm) for _, n, arm in P], 'fun _ h => False.elim (List.not_mem_nil h)', 'List.forall_mem_cons.mpr ⟨%s, '))]
    L += ['', 'noncomputable def tiles : List TTile := ' + ''.join('(tiles%d ++ ' % i for i in range(m)) + 'tiles%d' % m + ')' * m, 'theorem col_kill : ∀ T ∈ tiles, ∃ t : EHTree, %s T t = true := ' % test + every(['kill%d' % i for i in range(m)], 'kill%d' % m, 'List.forall_mem_append.mpr ⟨%s, ')]
    return '\n'.join(L), len(tiles)

def texts(lines, row):
    """name -> text of all files about the row, from its four lines in the tables (im, ip, rm, rp) and its line in rows.tsv.xz"""
    name, _, _, _, form, trees = row.rstrip('\n').split('\t'); tubes = [w.entries(l, row) for l in reversed(lines)]; out = {}
    def fill(which, **values):
        s = head(which)
        for k, x in dict(dict(NAME=name, TABLE=tubes[0][2], ROW=int(name.split('_')[-1])), **values).items(): s = s.replace('%' + k + '%', str(x))
        return s
    if form[0] != '0': imports, body, v = facts(name, tubes, form[0]); out[('WXP_' if form[0] == '3' else 'WNP_') + name] = fill('facts' + form[0], **v, IMPORTS=imports, BODY=body)
    if form[0] == '3': out['WXK_' + name] = fill('masskill', **{a.upper(): ', '.join('%s.T%d_%d' % (t[0], k, j) for k, j, _, _ in t[3]) for (_, a), t in zip(ARMS, tubes)})
    if form[1] != '0': body, n = kills(tubes, trees, form[1]); out['H2EKT_' + name] = fill('kills' + form[1], COUNT=n, BODY=body)
    return out
