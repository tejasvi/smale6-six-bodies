import sys, os, json
NC0 = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, NC0)
_src6 = open(NC0 + '/cvw6.py').read()
_i6 = _src6.index("G2['lit_new4'], G2['lit_new2'], G2['kx_of'], G2['kx4'] = lit_new4")
exec(compile(_src6[:_i6], 'cvw6_part', 'exec'))
SLIT = {}
rep("if k_ in ('s', 'Fs', 'D', 'R', 'W', 'W0', 'w') or k_[0] == 'V':", "if k_ in ('s', 'Fs', 'D', 'R', 'W', 'W0', 'w', 'SL') or k_[0] == 'V':")
rep("lit_new4(P, side, i, k_, xt[i], nm + 'ab'[i])", "lit_new5(P, side, i, k_, xt[i], nm + 'ab'[i])")
rep("else kx4(kx_of(kq(r[i][3], 'ab'[i] + nm, cls)))", "else kx5(kx4(kx_of(kq(r[i][3], 'ab'[i] + nm, cls))))")
rep("'C0N.WP.KY.test' if new", "'C3NS.WS4.KZ.test' if new")
rep("('C0N.WP.leaf_pieceZU' if big else 'C0N.WP.leaf_pieceZ') if new", "('C3NS.WS4.leaf_pieceZUS' if big else 'C3NS.WS4.leaf_pieceZS') if new")
rep("sum(0 if x == 'out' else 1 if x in ('S', 'XS', 'FS')", "sum(0 if x == 'out' else 60 if x == 'SL' else 1 if x in ('S', 'XS', 'FS')")
assert s.count('C0N.FastSc') >= 1; s = s.replace('C0N.FastSc', 'C3NS.FastSV4')
def kx5(x): return x[0], '(.y %s)' % x[1]
def lit_new5(P, side, m, how, xt, nm):

    if how != 'SL':
        x = lit_new4(P, side, m, how, xt, nm); return x[0], x[1], '(.y %s)' % x[2]
    path = nm[:-1].replace('_', ':', 1); l = SLIT['%s|%d' % (path, m)]; pr = lambda d: '(%s, %s)' % (zz(d[0]), zz(d[1]))
    f = l['far']; assert f in ('f31', 'f21', 'f12', 'f32'), f
    lit = '⟨.%s, %s, %s, %s, %s, %s, %s, %d⟩' % (f, zz(l['Y0'][0]), zz(l['Y0'][1]), pr(l['n0']), pr(l['n1']), pr(l['n2']), pr(l['nb']), l['mu'])
    return piece(P, G2['CUR'][0]), 'def v%s (b2 : Bool) (j : Fin 3) (pos : Bool) : C3NS.WS4.LS := .s none (some %s)\n' % (nm, lit), '(.s .%s false v%s)' % (f, nm)
G2['lit_new4'], G2['lit_new2'], G2['kx_of'], G2['kx4'] = lit_new4, cvw2.lit_new2, cvw2.kx_of, kx4
G2['lit_new5'], G2['kx5'] = lit_new5, kx5
exec(compile(s, 'CVWRITE2_new5', 'exec'), G2); exec(compile(cvw1._KQ, 'kq', 'exec'), G2)
