"""rootfiles.py: the text of a root file: for one root cell and every class of zeros the tree of halvings down to the leaves, so that
the statement of the leaves holds over the whole cell.  Two kinds: `census' files (QE1A, QE2A, QE3A, QE4A; statement CQ, or CQp where some
boxes, the list bad<class>, are left to other files) and `full census' files (QF.., QH..; statement CQF)."""
from boxes import root_box, halve, go
from wrappers import CLASSES, vec

SPLIT = 400  # a tree with more leaves than this is written as several theorems sub_<class>_<path>
LEAF = {'g': 'leaf', 'o': 'leaf', 'p': 'leaf'}


def tidy(leaves):
    """a leaf whose path begins another leaf's path was cut finer later on: it is no leaf any more"""
    begin = {p[:i] for p in leaves for i in range(len(p))}
    return {p: v for p, v in leaves.items() if p not in begin}


def tree(lo0, hi0, leaves, leaf_term, statement=None, cls=None):
    """the term of the whole tree; statement given: trees with more than SPLIT leaves in pieces (returned beside the term)"""
    count, pieces = {}, []
    for p in leaves:
        for i in range(len(p) + 1):
            count[p[:i]] = count.get(p[:i], 0) + 1

    def node(path, lo, hi, depth):
        if statement and path and path not in leaves and count[path] <= SPLIT < count[path[:-1]]:
            name = 'sub_%s_%s' % (cls, path)
            pieces.append('theorem %s : CTree (%s) %s %s :=' % (name, statement, vec(lo), vec(hi)))
            pieces.append('  ' + inner(path, lo, hi, 0))
            pieces.append('')
            return name
        return inner(path, lo, hi, depth)

    def inner(path, lo, hi, depth):
        if path in leaves:
            return leaf_term(path, lo, hi)
        if path not in count:
            raise ValueError('no leaf below ' + path)
        side, mid = halve(lo, hi)
        lo1, hi1 = go(lo, hi, '0')
        lo2, hi2 = go(lo, hi, '1')
        t0, t1 = node(path + '0', lo1, hi1, depth + 1), node(path + '1', lo2, hi2, depth + 1)
        new = '\n' + '  ' * (depth + 2)
        return '(CTree.splitB %s %s %s %s %s %s %d %d (by decide)%s%s%s%s)' % (vec(lo), vec(hi), vec(lo1), vec(hi1), vec(lo2), vec(hi2), side, mid, new, t0, new, t1)

    return node('', lo0, hi0, 0), pieces


def ab(cls):
    a, b = CLASSES[cls][:2]
    return a, '(om ^ 2)' if cls == 'Cww2' else b


def census(name, root, edition, classes, trees):
    """edition 1, 5 or 6 of the maker; trees[class] = {path: (kind, name space, wrapper)}, kind x = a box without a certificate"""
    lo0, hi0 = root_box(root)
    out, done, part, used = [], [], [], set()
    for cls in classes:
        leaves = tidy(trees[cls]); a, b = ab(cls); short = cls[1:]
        open_boxes = any(k not in LEAF for k, _, _ in leaves.values()); lost = []
        bad = 'bad' + cls
        statement = 'CQp %s %s %s' % (a, b, bad) if open_boxes else 'CQ %s %s' % (a, b)

        def term(path, lo, hi):
            kind, _, w = leaves[path]
            if kind not in LEAF:
                i = len(lost); lost.append((lo, hi))
                return '(CTree.leaf (cqp_of_bad (%s.get ⟨%d, by decide⟩) (List.get_mem %s ⟨%d, by decide⟩)))' % (bad, i, bad, i)
            used.add(w); th = '%s.leaf_%s_L%s' % (w, cls, path)
            return ('(CTree.leaf (cqp_of_cq (fun ρ hz => %s ρ hz)))' if open_boxes else '(CTree.leaf (fun ρ hz => %s ρ hz))') % th

        t, pieces = tree(lo0, hi0, leaves, term, statement if edition > 1 else None, cls)
        if open_boxes:
            out += ['def %s_%d : (Fin 3 → ℤ) × (Fin 3 → ℤ) := (%s, %s)' % (bad, i, vec(l), vec(h)) for i, (l, h) in enumerate(lost)]
            out += ['def %s : List ((Fin 3 → ℤ) × (Fin 3 → ℤ)) := [%s]' % (bad, ', '.join('%s_%d' % (bad, i) for i in range(len(lost)))), ''] + pieces
            out += ['theorem treeP_%s : CTree (CQp %s %s %s) %s %s :=' % (cls, a, b, bad, vec(lo0), vec(hi0)), '  ' + t, '',
                    'theorem root_Cp%s : ∀ ρ : Fin 3 → ℝ, InZ %s %s ρ → Avoid %s ρ → CQ %s %s ρ := treeP_%s.sound' % (cls, vec(lo0), vec(hi0), bad, a, b, cls), '']
            part.append(cls)
        else:
            out += pieces + ['theorem tree_%s : CTree (CQ %s %s) %s %s :=' % (cls, a, b, vec(lo0), vec(hi0)), '  ' + t, '',
                             'theorem root_%s : ∀ ρ : Fin 3 → ℝ, InZ %s %s ρ → CQ %s %s ρ := tree_%s.sound' % (cls, vec(lo0), vec(hi0), a, b, cls), '']
            done.append(cls)
    head = ['import RWKB4T.TreeT'] + ['import RWKB4T.TreeP'] * (edition == 6) + ['import %s' % w for w in sorted(used)] + ['', 'set_option autoImplicit false', 'set_option maxRecDepth 100000'] + ['set_option maxHeartbeats 0'] * (edition > 1)
    head += ['', '/-! %s (rwkill1 root_asm_v1): root box %s, CTree assemblies of the classes %s (RWKB4T.TreeT = P1B4H1.TC API copy). -/' % (name, list(root), ', '.join(c[1:] for c in done)), '',
             'namespace %s' % name, '', 'open RWKB4T.TT P1CN.B4', '']
    return '\n'.join(head + out + ['end %s' % name, ''] + ['#print axioms %s.root_%s' % (name, c) for c in done] + ['#print axioms %s.root_Cp%s' % (name, c) for c in part] + [''])


def full(name, root, edition, classes, trees):
    """edition 2 or 4 of the maker; trees[class] = {path: (kind, name space, wrapper)}; kind p = pair records, P1 = one pair record (first family)"""
    lo0, hi0 = root_box(root)
    out, used, large = [], set(), False
    for cls in classes:
        leaves = tidy(trees[cls]); a, b = ab(cls); _, _, ma, mb = CLASSES[cls]
        ma, mb = ['RWKB4T.' + x for x in (ma, mb)]
        length = '(Or.inr ⟨by decide, rfl, rfl⟩)' if cls == 'Cww2' else '(Or.inl (by decide))'
        large = large or len(leaves) > 8 or any(k[0] in 'pq' for k, _, _ in leaves.values())

        def term(path, lo, hi):
            kind, m, w = leaves[path]; used.add(w)
            box = '(RWKB4T.hrho_of_inZ %s %s %s.pc %s.h (by decide) (by decide) ρ hz)' % (vec(lo), vec(hi), m, m)
            if kind == 'g':
                return '(CTree.leaf (fun ρ hz hpos => %s.censusAll_%s_L%s ρ hpos %s))' % (w, cls, path, box)
            one = kind == 'q'
            return '(CTree.leaf (fun ρ hz hpos => RWKB4T.classCensusAll_of_certCl%s %s %s %s.C %s.G %s.pc %s.h %s.recs %s.%s (fun u0 u1 u2 => ⟨%s, %s⟩) %s.cert (by decide) %s ρ hpos %s))' % (
                '' if one else 'K', a, b, m, m, m, m, m, m, 'p' if one else 'ps', ma, mb, m, '(by decide)' if one else length, box)

        t, _ = tree(lo0, hi0, leaves, term)
        out += ['theorem treeF_%s : CTree (CQF %s %s) %s %s :=' % (cls, a, b, vec(lo0), vec(hi0)), '  ' + t, '',
                'theorem root_F%s : ∀ ρ : Fin 3 → ℝ, InZ %s %s ρ → CQF %s %s ρ := treeF_%s.sound' % (cls, vec(lo0), vec(hi0), a, b, cls), '']
    head = ['import RWKB4T.TreeF', 'import RWKB4T.CensusClKA'] + ['import RWKB4T.CensusClA'] * (edition == 4) + ['import %s' % w for w in sorted(used)] + ['', 'set_option autoImplicit false', 'set_option maxRecDepth 100000']
    head += ['set_option maxHeartbeats 0'] * (edition == 4 and large) + ['', '/-! %s (rwkill1 root_asm_v2): root box %s, FULL-census CTree assemblies (CQF = no RegY) of the classes %s. -/' % (name, list(root), ', '.join(c[1:] for c in classes)), '',
             'namespace %s' % name, '', 'open RWKB4T.TT P1CN.B4', '']
    return '\n'.join(head + out + ['end %s' % name, ''] + ['#print axioms %s.root_F%s' % (name, c) for c in classes] + [''])
