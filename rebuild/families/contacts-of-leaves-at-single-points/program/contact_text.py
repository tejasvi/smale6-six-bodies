"""The text of a file with one-point contacts, from its leaves, points and contacts.

A leaf is a tile of the solution set: over a box of two parameters and one more, d, exactly one solution (or a pair of solutions) in a neighbourhood.  Two leaves that meet share a solution over
one common point; a certificate at that point then carries over to all common parameters, and each leaf lies in the other.  A file states that for its contacts, theorem c<k> for contact k.

file = dict(name, form, imports, leaves, points, contacts, places)
  form      'A', 'B', 'C': three editions of the same text, the later ones with faster tests
  leaves    [(name, term, proof, weight, order, same)]: the tile and its proof are terms of an imported file; weight 4 one solution, 8 a pair, 0 not asked; order of its model, 2 or 3;
            same: number of the first leaf with the same polynomial, or -1 if that is not asked
  points    [(leaf, load, constants, numbers, held)]: the point is given in the coordinates of this leaf; held = [(leaf, two constants)]: the leaves that hold the solution of the point;
            numbers = the certificate as one whole number
  contacts  [(first leaf, second leaf, point, second point, link)]: link says how the common parameters are connected: None (same polynomial), ('R', two constants), ('T', two constants, tree),
            ('M', two constants, two signs, tree), ('E', two constants, two signs or None, a sign, tree): no common parameter at all
  places    [(pair, leaf, leaf, point, second point, three links)]: every solution of the pair lies in one of the two leaves, theorem l<k>
  more      lines in front of the end, as they stand;   rest   everything behind the points as it stands, in place of contacts, places and more"""
G = 'K35SW.G.GE.'; D = '(by decide +kernel)'; FREE = 'MFI1.OnePt.rFree_LBC'; ROWS = 'STB2L.LBCL.F'; KIT = 'RCIFOLD1.LBC.SW.kitLBC'
POINT = '(fun x => ⟨((fun k : Fin 9 => x k.val), 0, 0), fun j hj => K35SW.HCLCJ.xN_mk x j hj⟩)'
MAKER = {'A': 'onept2/emit_v2.py', 'B': 'onept2/emit_v3.py', 'C': 'onept3/emit.py'}


def tree(t): return '.c' if t == 'c' else '(.%s (%d) %s %s)' % (t[0], t[1], tree(t[2]), tree(t[3]))


def sign(z): return 'true' if z else 'false'


def text(F):
    name, form, leaves, points, contacts = F['name'], F['form'], F['leaves'], F['points'], F['contacts']; old = form == 'A'
    general = form == 'C' and any(l[4] == 3 for l in leaves); H = G + 'AL.' if general else G; L = ['import ' + m for m in F['imports']]
    L += ['', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', 'set_option Elab.async false', '',
          '/-! # %s (k35ewH7m11 py/%s): %d one-point contacts at %d points, %d leaves, kit %s. -/' % (name, MAKER[form], F.get('stated', len(contacts)), len(points), len(leaves), KIT), '',
          'namespace ' + name, '', 'open HA1.GK HA1.GK.TM2 L8B.F1.Iv', '', 'local notation "KL" => ' + KIT, '']
    for i, (key, term, proof, weight, order, same) in enumerate(leaves):
        L += ['/-- %s -/' % key, 'noncomputable def T%d : K35SW.G.SwapTileX KL := %s' % (i, term),
              'theorem o%d : %s KL T%d := %s' % (i, H + 'LeafE' if general else G + 'LeafOKX', i, '%sLeafE.of%d %s' % (H, order, proof) if general else proof)]
        p = [] if same < 0 else ['theorem p%d : T%d.P = T%d.P := %s' % (i, i, same, 'rfl' if old or same == i else '%sceqR_ok _ _ %s' % (G, D))]
        w = ['theorem w%d : %swindS KL T%d = some %d := by decide +kernel' % (i, G, i, weight)] if weight else []
        L += p + w if old else w + p
    where = []
    for j, (b, load, (be, sm, step, rn, en, k2, half, width), number, held) in enumerate(points):
        q = '(%sptD %d P%d 1) (%sptQ3 %d P%d)' % (G, width, j, G, width, j); where.append(width)
        L += ['', '/-! ## point %d, load %s -/' % (j, load), 'noncomputable def P%d : Nat := %d' % (j, number), 'theorem x%d : %sPtEx KL T%d.P %s :=' % (j, G, b, q),
              '  %sptEx_of_pt%s KL rfl rfl T%d.P o%d.hP %s (fun _ _ => rfl) 1 rfl %d %d %d (2 ^ %d) (2 ^ %d) (2 ^ %d)%s %d P%d %s' % (
                  G, 'R' if old else 'S', b, b, ROWS, be, sm, step, rn, en, k2, '' if old else ' %d' % half, width, j, D)]
        for i, m, tt in held:
            L.append('theorem a%d_%d : %sLeafAt KL T%d.P %s T%d :=' % (j, i, G, b, q, i))
            if old: L.append('  %sleafAt KL rfl T%d o%d T%d.P o%d.hP _ _ %s %s' % (G, i, i, b, b, 'true (fun _ => (p%d.trans p%d.symm))' % (i, b) if leaves[i][5] == leaves[b][5] else 'false (fun h => Bool.noConfusion h)', D))
            else: L.append('  %sleafAt_R KL rfl rfl T%d o%d T%d.P o%d.hP 1 8 rfl rfl %d %d %d P%d %s' % (H, i, i, b, b, m, tt, width, j, D))
    if F.get('rest') is not None: return '\n'.join(L + [F['rest']])
    linked = {}; cast = {}

    def link(a, b, f):
        """the theorem that the common parameters of two leaves are connected, once for a pair of leaves"""
        if (a, b) in linked: return linked[a, b]
        n = linked[a, b] = '%s%d_%d' % ('j' if f and f[0] == 'M' else 'f', a, b); two = 'T%d T%d' % (a, b); at = 'KL rfl %s o%d.hP o%d.hP' % (two, a, b); same = leaves[a][5] == leaves[b][5] >= 0
        if f and f[0] == 'M': L.append('theorem %s : %sJoinOK KL %s := %sjoinOK_M KL rfl %s o%d o%d 1 0 2 rfl %d %d %s %s %s %s' % (n, G, two, H, two, a, b, f[1], f[2], sign(f[3]), sign(f[4]), tree(f[5]), D)); return n
        if f is None: s = '%sfibOK_same KL %s (p%d.trans p%d.symm) %s' % (G, two, a, b, D) if same else '%sfibOK_ceq KL %s %s %s' % (G, two, D, D)
        elif f[0] == 'O': s = '%sfibOK_of %s %s' % (G, at, D)
        else: s = '%sfibOK_%s %s 1 0 2 rfl %d %d %s%s' % (G, f[0], at, f[1], f[2], tree(f[3]) + ' ' if f[0] == 'T' else '', D)
        L.append('theorem %s : %sFibOK KL %s := %s' % (n, G, two, s)); return n

    def second(j, j2):
        """the theorem that two points have the same parameters, once for a pair of points"""
        if (j, j2) not in cast:
            cast[j, j2] = 'q%d_%d' % (j2, j); L.append('theorem %s : %sptQ3 %d P%d = %sptQ3 %d P%d := %sptQ3_eq %d P%d %d P%d %s' % (cast[j, j2], G, where[j2], j2, G, where[j], j, G, where[j2], j2, where[j], j, D))
        return cast[j, j2]

    for k, (a, b, j, j2, f) in enumerate(contacts):
        x, y = leaves[a][0], leaves[b][0]; two = 'T%d T%d' % (a, b); there = '%sTubeSub KL T%d T%d' % (G, a, b); back = '%sTubeSub KL T%d T%d' % (G, b, a)
        if f and f[0] == 'E':
            L += ['', '/-- %s and %s have no common mass point -/' % (x, y), 'theorem n%d : %sNoMeet KL %s :=' % (k, G, two),
                  '  %snoMeet_of_nom%s KL rfl %s o%d.hP o%d.hP 1 0 2 rfl %d %d %s%s %s %s' % (G, 'V' if f[3] is None else 'T', two, a, b, f[1], f[2], '' if f[3] is None else '%s %s ' % (sign(f[3]), sign(f[4])), sign(f[5]), tree(f[6]), D),
                  'theorem c%d : %s ∧ %s := %sboth_of_noMeet KL %s n%d' % (k, there, back, G, two, k)]; continue
        n = link(a, b, f); L.append(''); J = 'J' if f and f[0] == 'M' else ''; first = '%s KL rfl %s %s o%d o%d w%d' % (J, FREE, two, a, b, a)
        if leaves[a][3] == 4 and leaves[b][3] == 4:
            L += ['/-- %s <-> %s -/' % (x, y), 'theorem c%d : %s ∧ %s :=' % (k, there, back), '  %sseam_both%s w%d %s _ _ _ x%d a%d_%d a%d_%d' % (H, first, b, n, j, j, a, j, b)]
        elif leaves[a][3] == 4: L += ['/-- %s -> %s -/' % (x, y), 'theorem c%d : %s :=' % (k, there), '  %sseam_sub%s %s _ _ _ x%d a%d_%d a%d_%d' % (H, first, n, j, j, a, j, b)]
        else:
            q = second(j, j2)
            L += ['/-- %s (pair) -> %s -/' % (x, y), 'theorem c%d : %s :=' % (k, there),
                  '  %sseam_pair%s %s _ _ _ _ %s x%d (%s ▸ x%d) a%d_%d a%d_%d (%s ▸ a%d_%d) (%s ▸ a%d_%d)' % (H, first, n, D, j, q, j2, j, a, j, b, q, j2, a, q, j2, b)]
    for k, (c, a, b, j, j2, f0, f1, f) in enumerate(F['places']):
        q = second(j, j2); u, v, w = link(a, c, f0), link(b, c, f1), link(a, b, f); L += ['', '/-- location: every zero of %s is in %s or %s -/' % (leaves[c][0], leaves[a][0], leaves[b][0]), 'theorem l%d : %sPairIn KL T%d T%d T%d :=' % (k, G, c, a, b),
              '  %spair_in KL rfl %s %s T%d T%d T%d o%d o%d o%d w%d w%d w%d %s %s %s _ _ _ _ %s x%d (%s ▸ x%d) a%d_%d a%d_%d (%s ▸ a%d_%d) (%s ▸ a%d_%d)' % (
                  H, POINT, FREE, c, a, b, c, a, b, c, a, b, u, v, w, D, j, q, j2, j, a, j, c, q, j2, b, q, j2, c)]
    more = F.get('more') or []; ends = [l.split(' ', 2)[1] for l in more if l.startswith('theorem ')]
    return '\n'.join(L + more + ['', 'end ' + name, ''] + ['#print axioms %s.%s' % (name, x) for x in ['c%d' % k for k in range(len(contacts))] + ['l%d' % k for k in range(len(F['places']))] + ends] + [''])
