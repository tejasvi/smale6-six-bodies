"""Lean text of a file of tube theorems. One namespace a tube: centre polynomials, inverse, radii, the row test (by decide +kernel) and the tube theorem.
tubes(): one solution a tube (7 unknowns); pairs(): two solutions that come close to each other as one regular zero (12 unknowns).
Every item is (name of the tube, certificate, number of the second kit). The second kit is the smallest of K4, K5, K6 with which the test passes; it stands in the table, so that nobody has to try it again."""
from tubes import packed
Z = lambda v: '(%d)' % v if v < 0 else '%d' % v
HEADS = dict(tubes='/-! # %s: packed tube theorems (row test, one per tube; statement KL1L.tube_of_row). Standard axioms only. -/',
             pairs='/-! # %s: packed tube theorems of pair tubes (chart Fp, 12 unknowns; row test, one per tube; statement JKP.tube_of_row12). Standard axioms only. -/')
OPT = ['', 'set_option autoImplicit false', 'set_option linter.all false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', '']


def data(q):
    """the three definitions; a complex polynomial is one pair of numbers with 96 bits a coefficient"""
    cen = q['cen_p'] if 'cen_p' in q else [(packed(u[0]), packed(u[1])) for u in q['cen']]; inv = q['inv_p'] if 'inv_p' in q else [[(packed(e[0]), packed(e[1])) for e in r] for r in q['inv']]
    return ['noncomputable def cenSt : List (List (ℕ × ℕ)) := [%s]' % ', '.join('[(%d, %d)]' % u for u in cen),
            'noncomputable def ySt : List (List (List (ℕ × ℕ))) := [%s]' % ', '.join('[%s]' % ', '.join('[(%d, %d)]' % e for e in r) for r in inv),
            'noncomputable def radN : List ℕ := [%s]' % ', '.join(map(str, q['rad']))]


def file(mod, kind, items, fast):
    two = kind == 'pairs'; n, par = (12, 'par12') if two else (7, 'par7'); test = 'row_fast' if fast else 'decide +kernel'
    H = ['import ' + ('JKPairFamV1' if two else 'KL1TubeLightV1')] + (['import PCG.RowT1'] if fast else []) + OPT + [HEADS[kind] % mod, '', 'namespace %s' % mod, '', 'open KL1L %sMixTMKitsW192' % ('JKP ' if two else ''), '']
    for t, q, M in items:
        ch, (DC, DY, L, _) = q['chart'], q['order']; bx = ' '.join('%s %s' % (Z(x), Z(y)) for x, y in q['box']); eq = 'PK2.P4BCh%s.body PK2.P4BCh%s.outB' % (ch, ch); kits = 'K%d K%d K%d_lok K%d_lok' % (L, M, L, M)
        H += ['namespace %s' % t] + data(q) + ['theorem row : rowB %s %d %s 96 ts%d tsY3 (bx %s) %s cenSt ySt radN = true := by %s' % (kits, n, eq, DC, bx, par, test)]
        th = 'theorem tube : TubeOf K%d %d %s 96 ts%d tsY3 (bx %s) %s cenSt radN := ' % (L, n, eq, DC, bx, par)
        H += [th[:-1] + '\n  tube_of_row12 %s rfl rfl sub%d 96 ts%d tsY3 %s cenSt ySt radN rfl row' % (kits, L, DC, bx) if two else
              th + '(tube_of_row %s rfl rfl sub%d %d %s PK2.P4BCh%s.hwf PK2.P4BCh%s.hout prog%s out%s 96 ts%d tsY3 %s %s cenSt ySt radN rfl rfl row)' % (kits, L, n, eq, ch, ch, ch, ch, DC, bx, par), 'end %s' % t, '']
    return '\n'.join(H + ['end %s' % mod, ''] + ['#print axioms %s.%s.tube' % (mod, t) for t, _, _ in items]) + '\n'
