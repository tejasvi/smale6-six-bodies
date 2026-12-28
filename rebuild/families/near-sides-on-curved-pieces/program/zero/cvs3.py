import sys, os
NC0 = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, NC0)
_src6 = open(NC0 + '/cvw6.py').read()
_i6 = _src6.index("G2['lit_new4'], G2['lit_new2'], G2['kx_of'], G2['kx4'] = lit_new4")
exec(compile(_src6[:_i6], 'cvw6_part', 'exec'))
rep("if k_ in ('s', 'Fs', 'D', 'R', 'W', 'W0', 'w') or k_[0] == 'V':", "if k_ in ('s', 'Fs', 'D', 'R', 'W', 'W0', 'w', 'SL') or k_[0] == 'V':")
rep("lit_new4(P, side, i, k_, xt[i], nm + 'ab'[i])", "lit_new6(P, side, i, k_, xt[i], nm + 'ab'[i])")
rep("else kx4(kx_of(kq(r[i][3], 'ab'[i] + nm, cls)))", "else kx6(kx4(kx_of(kq(r[i][3], 'ab'[i] + nm, cls))))")
rep("'C0N.WP.KY.test' if new", "'D0NS.KT.test' if new")
rep("  %s (cls := .%s) (e := p%s) %s.T %s.hA %s.hK %s.hQ %s hG o%s u%s v%s\n'''", "  %s (e := p%s) %s.T %s.hA %s.hK %s.hQ %s hG o%s u%s v%s\n'''")
rep("('C0N.WP.leaf_pieceZU' if big else 'C0N.WP.leaf_pieceZ') if new else 'MF2N.leaf_pieceU' if big else 'MF2N.leaf_pieceV', cls, nm,", "('D0NS.leaf_pieceZUT' if big else 'D0NS.leaf_pieceZT'), nm,")
rep("sum(0 if x == 'out' else 1 if x in ('S', 'XS', 'FS')", "sum(0 if x == 'out' else 3 if x == 'SL' else 1 if x in ('S', 'XS', 'FS')")
assert s.count('C0N.FastSc') >= 1; s = s.replace('C0N.FastSc', 'D0NS.FastV2')
def kx6(x): return x[0], '(.y %s)' % x[1]
def lit_new6(P, side, m, how, xt, nm):

    if how != 'SL':
        x = lit_new4(P, side, m, how, xt, nm); return x[0], x[1], '(.y %s)' % x[2]
    return piece(P, G2['CUR'][0]), '', '.t'
G2['lit_new4'], G2['lit_new2'], G2['kx_of'], G2['kx4'] = lit_new4, cvw2.lit_new2, cvw2.kx_of, kx4
G2['lit_new6'], G2['kx6'] = lit_new6, kx6
exec(compile(s, 'CVWRITE2_new6', 'exec'), G2); exec(compile(cvw1._KQ, 'kq', 'exec'), G2)
