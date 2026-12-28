"""closing.py: the text of one closing file MmwT_<place>_f<number> out of its numbers"""
IL = lambda v: '(Int.ofNat (nat_lit %d))' % v if v >= 0 else '(Int.negSucc (nat_lit %d))' % (-v - 1)
TUP = lambda v: '⟨%s⟩' % ', '.join(IL(x) for x in v)


def text(tag, i, j, imports, groups):
    """groups: number, numbers of the certificates in their order, leaf, tile (13), bound, discs; a disc: masses and half width in its head, its 12 numbers, the two lists of ten, four numbers"""
    ns = 'MmwD_' + tag; o = ['import MmwT_%s_c%d' % (tag, k) for k in imports]
    o += ['', 'set_option autoImplicit false', 'set_option maxHeartbeats 0', '', '/-! Place %s (box %+d%+d, u3^2 = 1): closed discs, groups %d .. %d -/' % (tag, i, j, groups[0][0], groups[-1][0]), '', 'namespace %s' % ns, '', 'open PTM PTMF3Leaf MmSpec MmF3W', '', 'noncomputable section', '']; ax = []
    for g, C, leaf, cell, E, discs in groups:
        o += ['def Cs_%d : List (GTz × ClsR) := [%s]' % (g, ', '.join('(t_%d, R_%d)' % (c, c) for c in C)), '', 'theorem un_%d : CertG .x0 .b1 Cs_%d := %s.nil%s' % (g, g, ''.join('(.cons (u_%d .x0) ' % c for c in C), ')' * len(C)), '',
              '/-- one group: leaf %d, %d mass squares -/' % (leaf, len(discs)), 'theorem g_%d : GrpClosed .b1 %s := grp_closed un_%d %s %d [%s] (by decide +kernel)' % (g, TUP(cell), g, TUP(cell), E, ', '.join('X_%d' % c for c in C)), '']; ax.append('g_%d' % g)
        for q, (h, d, a, b, r) in enumerate(discs):
            o += ['/-- **no MM lead point lies in this disc of `u2 ^ 2`** (masses %d %d half width %d; centre moves with the masses; every `T`) -/' % tuple(h), 'theorem w_%d_%d : MmGlue1.Closed ⟨%s⟩ :=' % (g, q, ', '.join(map(str, d))),
                  '  closedA_row g_%d %s %s %s (by decide +kernel)' % (g, TUP(a), TUP(b), ' '.join(map(str, r))), '']; ax.append('w_%d_%d' % (g, q))
    return '\n'.join(o + ['end', '', 'end %s' % ns, ''] + ['#print axioms %s.%s' % (ns, a) for a in ax] + [''])


def unfold(groups):
    """the numbers of a file as data/closings/<box>.xz has them: the numbers of the certificates as runs (first, length, first, ..), a disc without what stands twice in it"""
    out = []
    for g, runs, leaf, cell, E, discs in groups:
        C = [c for q in range(0, len(runs), 2) for c in range(runs[q], runs[q] + runs[q + 1])]
        out.append((g, C, leaf, cell, E, [(m, m + b[:3] + [v << 14 for v in b[3:]] + r[2:], m + a, m + b, r) for m, a, b, r in discs]))
    return out
