"""lean_text.py: the Lean text of a file with up to 128 leaves, of a file that joins four others, and of the last file of a sheet"""
import chart

SPACES = ('Smale6AllMasses.C143NonReal.FastCheckV2', 'Smale6AllMasses.C143NonReal.TM2CheckV1', 'Smale6AllMasses.C143NonReal.CollarC.TreeG',
          'C143CKIT.Fam', 'C143CORNU.CPFam', 'C143CORNU.CPPack')
CHECK = 'checkSheetTreeG cpLCy'


def whole(v):
    return '(Int.ofNat (nat_lit %d))' % v if v >= 0 else '(Int.negSucc (nat_lit %d))' % (-v - 1)


def natural(v):
    """whole numbers as natural ones: 0, -1, 1, -2, 2, .."""
    return 2 * v if v >= 0 else -2 * v - 1


def opening(imports, comment, name):
    return (['import ' + i for i in imports] +
            ['', 'set_option autoImplicit false', 'set_option Elab.async false', 'set_option maxRecDepth 20000', 'set_option maxHeartbeats 0', '',
             '/-! %s -/' % comment, '', 'namespace ' + name, ''] + ['open ' + s for s in SPACES] + [''])


def edges(box):
    """the arguments of the lemma that joins four boxes"""
    u, hu, t, ht = box[0], box[1] // 2, box[2], box[3] // 2
    return '(m2W := %s) (m2E := %s) (m3S := %s) (m3N := %s) (hh2 := %s) (hh3 := %s) (by decide)' % tuple(map(whole, (u - hu, u + hu, t - ht, t + ht, hu, ht)))


SIDES = '    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)'


def leaf_file(name, path, box, tree, rows):
    """tree: nested lists, a leaf is its number; rows: the 150 numbers of every leaf"""
    out = opening(['C143CORNU.CPPackV1', 'C143CORNU.CPFam3V3'], 'chart-CP leaf module %s (%d leaves).' % (path, len(rows)), name)
    out.append('noncomputable def D : List (List Nat) := [')
    out += ['  [%s]%s' % (', '.join(str(natural(v)) for v in row), ',' if i + 1 < len(rows) else '') for i, row in enumerate(rows)]
    out += [']', '']

    def term(t):
        return '(SheetTree.leaf (decC (D.getD %d [])))' % t if isinstance(t, int) else '(SheetTree.split %s)' % ' '.join(map(term, t))

    def prove(t, b, below):
        size = ' '.join(map(whole, b))
        if isinstance(t, int):
            out.append('theorem l%d : %s %s %s = true := by decide +kernel' % (t, CHECK, size, term(t)))
            return 'l%d' % t
        parts = [prove(k, chart.child(b, i), below + str(i)) for i, k in enumerate(t)]
        this = 'n_' + (below or 'root')
        out.extend(['theorem %s : %s %s %s = true :=' % (this, CHECK, size, term(t)), '  cstg_split %s %s' % (edges(b), ' '.join(parts)), SIDES])
        return this
    last = prove(tree, box, '')
    out += ['', 'noncomputable def tree : SheetTree := ' + term(tree), '',
            'theorem ok : %s %s tree = true := %s' % (CHECK, ' '.join(map(whole, box)), last), '', 'end ' + name]
    return '\n'.join(out) + '\n'


def join_file(name, path, box, parts):
    out = opening(parts, 'chart-CP combining node %s.' % path, name)
    out += ['noncomputable def tree : SheetTree := SheetTree.split ' + ' '.join(p + '.tree' for p in parts), '',
            'theorem ok : %s %s tree = true :=' % (CHECK, ' '.join(map(whole, box))), '  cstg_split %s %s' % (edges(box), ' '.join(p + '.ok' for p in parts)), SIDES, '', 'end ' + name]
    return '\n'.join(out) + '\n'


def last_file(name, top):
    out = opening([top], 'chart-CP sheet row.', name)
    out += ['theorem sheet_row : rowCheck cpLCy %s [%s.tree] = true := rowCheck_one %s.ok' % (' '.join(map(whole, chart.ROOT)), top, top), '', 'end ' + name]
    return '\n'.join(out) + '\n'
