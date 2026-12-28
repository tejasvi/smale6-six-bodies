import sys, os
_a = sys.argv[:]; sys.argv = ['x']
from cvw2 import *
import cvw2, cvw1
sys.argv = _a; WA_ = sys.argv[1:]; G2['WA'] = WA_
s = cvw2.s
def rep(a, b, n=1):
    global s
    assert s.count(a) == n, (s.count(a), a[:90]); s = s.replace(a, b)
rep("theorem o%s : p%s.%s %s.A .%s %s = true := by fastk", "theorem o%s : C0N.RT.%s p%s %s.A .%s %s = true := by fastk")
rep("S0, S1, nm, nm, 'okU' if big else 'okV', An, cls, rg, nm,", "S0, S1, nm, 'okV2', nm, An, cls, rg, nm,")
rep("max(x.denominator for x in P) >= 1 << 28", "max(x.denominator for x in P) >= 1 << 32")
rep("new = bool(my) or any(x[1].startswith('(.m (.q ') for x in km)", "new = True")
rep("'C0N.WV.leaf_pieceX' if new", "'C0N.RT.leaf_pieceY' if new"); rep("'C0N.FastS7' if any('C0N.' in x for x in T_)", "'C0N.FastS8' if any('C0N.' in x for x in T_)"); rep("import C0N.FastS7\\n%s\\nnamespace %s.T%02d", "import C0N.FastS8\\n%s\\nnamespace %s.T%02d")
if os.environ.get('BOTTOM') == '1':
    rep("mod = 'MF2NS.%s%s' % (tube, side); d = os.path.join(src, 'MF2NS/%s%s' % (tube, side))", "mod = 'MF2NB.%s%s' % (tube, side); pho = 'MF2NS.%s%s' % (tube, side); d = os.path.join(src, 'MF2NB/%s%s' % (tube, side))")
    i = s.index("    open('%s/Phi.lean' % d, 'w').write("); j = s.index("    with mp_ctx().Pool(int(np_), init_w, (tube, tree)) as pool:"); s = s[:i] + s[j:]
    s = s.replace("rg = lambda p: 'phi%s lo%s hi%s' % ((p.split(':')[0],) * 3)", "rg = lambda p: '%s.phi0 %s.lo0 %s.hi0' % ((pho,) * 3)").replace("'import %s.Phi\\nimport PKNS.T.%s\\nimport %s\\n%s\\n/-! # %s.%s (W2;", "'import %s.Phi\\nimport PKNS.T.%s\\nimport %s\\n%s\\n/-! # %s.%s (W3, slab at t = 0;")
    rep("rts = ['%d:' % i for i in range(len(REGS))]", "rts = ['0:']")
    i = s.index("        eq = '\\n'.join('theorem %s_eq"); j = s.index("        json.dump(dict(chunks=chunks"); s = s[:i] + '''        open('%s/Bottom.lean' % d, 'w').write('\\n'.join('import %s.M%03d' % (mod, i) for i in range(len(chunks))) + '\\n%s\\n/-! # %s.Bottom (W3; input 3, hEdgeF1): **THE SLAB AT t = 0 OF SIDE %s OF THE PAIR BOX %s, EVERY LIVE LABEL, EVERY OUTER MASS**, from %d leaves on curved pieces that start at or above t = 0: the hypothesis hb0 of %s.side_of_bottom -/\\n\\nnamespace %s\\n\\n%s\\n/-- the slab -/\\ntheorem bottom (G : ℝ → ℝ → ℝ → Prop) (hG : ∀ p0 p1 p2, G p0 p1 p2 → 0 < p2) : RLF1.LeafCloseDXrG 0 (MF2N.zsC %s.T %s G %s %s) (DBSWP.k0 .%s) := %s G hG\\n\\nend %s\\n\\n#print axioms %s.bottom\\n' % (
            HEAD, mod, side, tube, sum('ax' not in r for r in R.values()), pho, mod, '\\n'.join(T_), Tn, sd, rg('0:'), pcl([Fr(x) for x in R['0:']['P']]), cls, names['0:'][1], mod, mod))
''' + s[j:]
    s = s.replace("nm, 'okV2', nm, An, cls, rg, nm,", "nm, 'okV2', nm, An, cls, rgB, nm,").replace("rg = 'phi%d lo%d hi%d' % ((CUR[0],) * 3)", "rg = rgB = '%s.phi0 %s.lo0 %s.hi0' % (('MF2NS.%s%s' % (TB['tube'], side),) * 3)")
    for a in ("import %s.Phi\\nimport PKNS.T.%s\\nimport %s\\n%s", "import %s.Phi\\nimport PKNS.T.%s\\nimport C0N.FastS8\\n%s\\nnamespace %s.T%02d"): assert s.count(a) >= 1, a
    s = s.replace("% (mod, tube, 'C0N.FastS8' if any('C0N.' in x for x in T_)", "% (pho, tube, 'C0N.FastS8' if any('C0N.' in x for x in T_)").replace("open %s\\n\\n%s\\nend %s.T%02d\\n#print axioms %s.T%02d.l%s\\n' % (mod, tube,", "open %s\\n\\n%s\\nend %s.T%02d\\n#print axioms %s.T%02d.l%s\\n' % (pho, tube,")
G2['lit_new2'], G2['kx_of'] = cvw2.lit_new2, cvw2.kx_of; exec(compile(s, 'CVWRITE2_new3', 'exec'), G2); exec(compile(cvw1._KQ, 'kq', 'exec'), G2)
