import sys
_a = sys.argv[:]; sys.argv = ['x']
from cvw1 import *
import cvw1
sys.argv = _a; WA_ = sys.argv[1:]; G2['WA'] = WA_; NS = G2['NS']; EN = G2['EN']
s = cvw1._s
def rep(a, b, n=1):
    global s
    assert s.count(a) == n, (s.count(a), a[:90]); s = s.replace(a, b)
rep("if k_ in ('s', 'Fs', 'D', 'R', 'W', 'W0'):", "if k_ in ('s', 'Fs', 'D', 'R', 'W', 'W0', 'w') or k_[0] == 'V':")
rep("try: my[i] = lit_new(P, side, i, k_, xt[i], nm + 'ab'[i])", "try: my[i] = lit_new2(P, side, i, k_, xt[i], nm + 'ab'[i])")
rep("km = [my[i][1:] if i in my else kq(r[i][3], 'ab'[i] + nm, cls) for i in (0, 1)];", "km = [my[i][1:] if i in my else kx_of(kq(r[i][3], 'ab'[i] + nm, cls)) for i in (0, 1)];")
rep("any(x[1].startswith('(.q ') for x in km)", "any(x[1].startswith('(.m (.q ') for x in km)")
rep("t0, t1 = [t[len('(.n (.z '):-2] for t in (t0, t1)]", "t0, t1 = [t[len('(.m (.n (.z '):-3] for t in (t0, t1)]")
rep("'C0N.KM.test' if new", "'C0N.WV.KX.test' if new"); rep("'C0N.leaf_pieceM' if new", "'C0N.WV.leaf_pieceX' if new"); rep("'C0N.FastS6' if any('C0N.' in x for x in T_)", "'C0N.FastS7' if any('C0N.' in x for x in T_)"); rep("import C0N.FastS6\\n%s\\nnamespace %s.T%02d", "import C0N.FastS7\\n%s\\nnamespace %s.T%02d")
rep("if x in ('S', 'XS', 'FS', 's', 'Xs', 'Fs') else 2", "if x in ('S', 'XS', 'FS', 's', 'Xs', 'Fs', 'Xw') else 10 if x[0] == 'V' else 2")

import re as _re
i = s.index("else sum(0 if x == 'out'"); j = s.index("for x in r['how']); return ct[p]", i); s = s[:i] + "else (0 if r['how'][0] == 'out' else 3) + sum(0 if x == 'out' else 1 if x in ('S', 'XS', 'FS') else 2 if x in ('s', 'Xs', 'Fs', 'Xw') else 10 if x[0] == 'V' else 5 if x in ('D', 'R') else 20 if x in ('W', 'W0') else 12 if any(w in x for w in ('Bq', 'B2/', '/I', '/F')) else 7 " + s[j:]
def kx_of(x): return x[0], '(.m %s)' % x[1]
zz = lambda n: '%d' % n if n >= 0 else '(%d)' % n
def lit_new2(P, side, m, how, xt, nm):

    if how == 'w':
        q = G2['sgnW'](P, side, bool(m)); assert q, 'wide sign'; return piece(P, G2['CUR'][0]), '', '(.w %s %s)' % (zz(q[0]), zz(q[1]))
    if how[0] == 'V':
        info = {}; res, fb = G2['piece_v'](P, side, bool(m), info=info); assert res and all(x[2] for x in res), 'label V ' + str([x[3] for x in res if not x[2]][:1]); L = []; mo = G2['mo_']
        for nm_, l, _, _, c in sorted(res, key=lambda x: (x[0], x[1])):
            a, d = c['w1']; w1 = '(.n (%s, %s))' % (zz(d[0]), zz(d[1])) if a == 'N' else '(.%s %s)' % (a.lower(), mo(d)); b, d = c['w2']; w2 = '.g' if b == 'G' else '(.e (%s, %s))' % (zz(d[0]), zz(d[1])); al = info['al'][(nm_, l)]
            L.append('  | %s, %s, %s => ⟨%s, %s, %s⟩' % (G2['OWNB']['mix2'][0], l[1], 'true' if (al ** 3).real > 0 else 'false', mo(c['X']), w1, w2))
        return piece(P, G2['CUR'][0]), 'def v%s (b2 : Bool) (j : Fin 3) (pos : Bool) : C0N.WV.VL := match b2, j.val, pos with\n%s\n  | _, _, _ => ⟨⟨0, 0, 0, 0⟩, .n (0, 0), .g⟩\n' % (nm, '\n'.join(L)), '(.v .f%s false v%s)' % (fb, nm)
    x = cvw1.lit_new(P, side, m, how, xt, nm); return x[0], x[1], '(.m %s)' % x[2]
G2['lit_new2'], G2['kx_of'] = lit_new2, kx_of; exec(compile(s, 'CVWRITE2_new2', 'exec'), G2); exec(compile(cvw1._KQ, 'kq', 'exec'), G2)
