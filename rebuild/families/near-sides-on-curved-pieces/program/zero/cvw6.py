import sys, os
_a = sys.argv[:]; sys.argv = ['x']
from cvw3 import *
import cvw3, cvw2, cvw1
sys.argv = _a; WA_ = sys.argv[1:]; G2['WA'] = WA_
s = cvw3.s
def rep(a, b, n=1):
    global s
    assert s.count(a) == n, (s.count(a), a[:90]); s = s.replace(a, b)
rep("'C0N.WV.KX.test' if new", "'C0N.WP.KY.test' if new"); rep("'C0N.RT.leaf_pieceY' if new", "'C0N.WP.leaf_pieceZ' if new"); s = s.replace('C0N.FastS8', 'C0N.FastSc'); assert 'C0N.FastS7' not in s
rep("assert not (new and big)\n    return path, (", "return path, ("); rep("max(x.denominator for x in P) >= 1 << 32", "max(x.denominator for x in P) >= 1 << 28"); rep("'C0N.WP.leaf_pieceZ' if new", "('C0N.WP.leaf_pieceZU' if big else 'C0N.WP.leaf_pieceZ') if new"); rep("nm, 'okV2', nm, An, cls,", "nm, 'okU2' if big else 'okV2', nm, An, cls,")
rep("lit_new2(P, side, i, k_, xt[i], nm + 'ab'[i])", "lit_new4(P, side, i, k_, xt[i], nm + 'ab'[i])"); rep("else kx_of(kq(r[i][3], 'ab'[i] + nm, cls))", "else kx4(kx_of(kq(r[i][3], 'ab'[i] + nm, cls)))")
import re
_m = re.search(r"else \(0 if r\['how'\]\[0\] == 'out' else 3\) \+ sum\(", s); assert _m, 'cost'
s = s[:_m.start()] + "else (0 if r['how'][0] == 'out' else 3 + (64 if max(Fr(v_).denominator for v_ in r['P']) >= 1 << 28 else 0)) + sum(" + s[_m.end():]
if os.environ.get('BOTTOM') != '1':
    i = s.index("        rt = 'have h := %s G hG\\n  rw [lo0_eq, hi0_eq] at h"); j = s.index("        open('%s/Side.lean' % d, 'w').write("); s = s[:i] + '''        nr = len(REGS); qz = [qn(REGS[i][0]) for i in range(nr)] + [qn(REGS[-1][1])]; L_ = []
        for i in range(nr): L_.append('have h%d := %s G hG\\n  rw [lo%d_eq, hi%d_eq] at h%d\\n  have k%d := C0N.WM.leaf_reg %s.T %s G phi%d (%s : ℚ) (%s : ℚ) (P := %s) (by decide +kernel) h%d' % (i, names['%d:' % i][1], i, i, i, i, Tn, sd, i, qz[i], qz[i + 1], names['%d:' % i][0], i))
        acc = 'k0'
        for i in range(1, nr): L_.append('have u%d := C0N.WM.leaf_regU %s.T %s G (%s : ℚ) (%s : ℚ) (%s : ℚ) %s k%d' % (i, Tn, sd, qz[0], qz[i], qz[i + 1], acc, i)); acc = 'u%d' % i
        rt = '\\n  '.join(L_) + '\\n  exact C0N.WM.leaf_all %s.T %s G %s' % (Tn, sd, acc)
''' + s[j:]
zz = lambda n: '%d' % n if n >= 0 else '(%d)' % n
def kx4(x): return x[0], '(.y (.x %s))' % x[1]
def lit_new4(P, side, m, how, xt, nm):

    if how[0] != 'V': x = cvw2.lit_new2(P, side, m, how, xt, nm); return x[0], x[1], '(.y (.x %s))' % x[2]
    info = {}; res, fb = G2['piece_v'](P, side, bool(m), info=info); assert res and all(x[2] for x in res), 'label V ' + str([x[3] for x in res if not x[2]][:1]); L = []; mo = G2['mo_']; cls = G2['NS']['OWN'][G2['TB']['cls']]; vd = bool(info.get('void')); pr = lambda d: '(%s, %s)' % (zz(d[0]), zz(d[1]))
    for nm_, l, _, _, c in sorted(res, key=lambda x: (x[0], x[1])):
        a, d = c['w1']; w1 = '(.o (.o (.n %s)))' % pr(d) if a == 'N' else '(.o (.m %s %s %s %s))' % (pr(d[0]), pr(d[1]), mo(d[2]), mo(d[3])) if a == 'M' else '(.p %s %s %s %s)' % (pr(d[0]), pr(d[1]), mo(d[2]), mo(d[3])) if a == 'P' else '(.o (.o (.%s %s)))' % (a.lower(), mo(d)); b, d = c['w2']; w2 = '.g' if b == 'G' else '(.e %s)' % pr(d); al = info['al'][(nm_, l)]
        L.append('  | %s, %s, %s => ⟨%s, %s, %s⟩' % (G2['OWNB'][cls][0 if nm_ == 'own' else 1], l[1], 'true' if (al ** 3).real > 0 else 'false', mo(c['X']), w1, w2))
    return piece(P, G2['CUR'][0]), 'def v%s (b2 : Bool) (j : Fin 3) (pos : Bool) : C0N.WP.WL := match b2, j.val, pos with\n%s\n  | _, _, _ => ⟨⟨0, 0, 0, 0⟩, .o (.o (.n (0, 0))), .g⟩\n' % (nm, '\n'.join(L)), '(.v .f%s %s v%s)' % (fb, 'true' if vd else 'false', nm)
G2['lit_new4'], G2['lit_new2'], G2['kx_of'], G2['kx4'] = lit_new4, cvw2.lit_new2, cvw2.kx_of, kx4; exec(compile(s, 'CVWRITE2_new4', 'exec'), G2); exec(compile(cvw1._KQ, 'kq', 'exec'), G2)
