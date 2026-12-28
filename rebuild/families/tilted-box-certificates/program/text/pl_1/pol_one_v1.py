#!/usr/bin/env python3
"""pol_one_v1.py LINES TREES OUTSRC PK NS KW [CUT=24] (input 3, hD; the ex_one_v1.py over MF2P.numPL): one plain single certificate closed by the mass with its large term from an exact power (MF2P.imP), or by the / the point tests, as ONE module PK.NS.<stem>.M<k>c<i>:
 p (polynomials), q<z> (parts of at most CUT boxes), a (polynomials against the data module), k (the whole tree, RTKC.AgCut.killR_parts), kw : the statement of the row closers, word for word that of the gen_ktG_v6.py (hEq is not used).
 LINES: input lines (450 numbers, side S is used); TREES: output of pol_tree_v1.py; every leaf is checked once more with the exact twin. KW: 160 (K12 K6 K10) or 192 (MixTMKitsW192.K12 K6 K10), read from the row's own set. Prints module and number of boxes."""
import os, sys
sys.dont_write_bytecode = True; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); sys.setrecursionlimit(20000); import numr_v1 as N, klf as K, pol_tree_v1 as X
ln, tf, out, PK, NS, KW = sys.argv[1:7]; opt = dict(x.split('=', 1) for x in sys.argv[7:]); CUT = int(opt.get('CUT', 24)); OFF = 1 << 79; assert KW in ('160', '192')
def pk(L):
    assert len(L) == 35 and all(-OFF <= x < OFF for x in L), 'digit too large'; return sum((x + OFF) << (80 * i) for i, x in enumerate(L))
def bx(B): return '⟨%s⟩' % ', '.join('(%d)' % z if z < 0 else '%d' % z for z in B)
l = [l for l in open(ln) if l.split(' ', 2)[1] == 'S'][0]; nm, sd, cls, nu, pc, h, P = N.parse(l); w = l.split(' ', 3); cl = w[2]; assert cl in ('1', '2') and nu == 6
f = [f for f in (x.rstrip('\n').split('\t') for x in open(tf)) if f[0] == nm][0]; assert f[1] == '1', 'not closed'; tk = f[5].split()
def go(i, B):
    if tk[i][0] == 'n': ax = int(tk[i][1]) - 1; x, y = K.halves(B, ax); s, j = go(i + 1, x); t, j = go(j, y); return ('n', ax, s, t, s[-1] + t[-1]), j
    k, g, u = X.ev(pc, h, P, B); assert k, ('leaf not closed', nm, i); return ('l', 1), i + 1
t, j = go(0, N.FULL); assert j == len(tk)
def show(t): return '(.leaf 0 0 0)' if t[0] == 'l' else '(.n%d %s %s)' % (t[1] + 1, show(t[2]), show(t[3]))
Q = []
def parts(t, B):
    if t[-1] <= CUT: Q.append((show(t), bx(B), t[-1])); return '(.cut %d)' % (len(Q) - 1)
    x, y = K.halves(B, t[1]); a = parts(t[2], x); return '(.n%d %s %s)' % (t[1] + 1, a, parts(t[3], y))
top = parts(t, N.FULL)
km, ci = nm.rsplit('.', 1); assert km.startswith('KS.'); stem = km[3:]; mod = '%s.%s.%sc%s' % (PK, NS, stem, ci); D = 'FLW494.%s.c%s_' % (km, ci); Xc = {'1': 'HDP1.Ch.m1k0.ch', '2': 'HDP1.Ch.m3k0.ch'}[cl]; pos = {'1': '.two', '2': '.three'}[cl]
kr, kk, kd, lok = ('K12', 'K6', 'K10', 'MixTMKits5.K6_lok') if KW == '160' else ('MixTMKitsW192.K12', 'MixTMKitsW192.K6', 'MixTMKitsW192.K10', 'MixTMKitsW192.K6_lok'); D5 = ' '.join(D + x for x in ('pc', 'h', 'rR', 'rI', 'X'))
L = ['import FPK.PackV1', 'import MF2P.PolV', 'import RTKC.AgCutV1'] + (['import MixTMKitLok192V1'] if KW == '192' else []) + ['import FLW494.' + km, '', 'set_option autoImplicit false', 'set_option linter.all false', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', 'set_option Elab.async false', '',
     '/-! # %s (mineFar2, input 3, hD; pol_one_v1.py): single root %s closed by the mass with its large term from an exact power (`MF2P.killPL`), %d boxes in %d parts. Standard axioms only. -/' % (mod, nm, t[-1], len(Q)), '', 'namespace ' + mod, '', 'open MixTM5 MixTMS MixTMKits5 HDP1.KL2 FPK RTKC', '',
     'noncomputable def p : List CP := [%s]' % ', '.join('cp 0x%x 0x%x %d %d' % (pk(p[0]), pk(p[1]), p[2], p[3]) for p in P)]
L += ['theorem q%d : treeR (TXR.leafR MF2P.numPL %spc %sh p) (fun _ => false) %s %s = true := by decide +kernel' % (z, D, D, x, b) for z, (x, b, _) in enumerate(Q)]
L += ['theorem a : polysG %s (envMof %s %s 6 %spc %sh %srR %srI (xR %s %s %sX)) 6 p = true := by decide +kernel' % (kk, kr, kk, D, D, D, D, kr, kd, D),
      'noncomputable def Q : List (KT × Bx) := [%s]' % ', '.join('(%s, %s)' % (x, b) for x, b, _ in Q),
      'theorem k : MF2P.killPL %s %s %s %s p (plug (AgCut.sQ Q) %s) = true :=\n  AgCut.killR_parts Q %s a (%sList.forall_mem_nil _%s) (by decide +kernel)' % (kr, kk, kd, D5, top, top, ''.join('List.forall_mem_cons.2 ⟨q%d, ' % z for z in range(len(Q))), '⟩' * len(Q)),
      'theorem kw (_hEq : GBRest.EdgeClosed GBRest.EqCubesReg) (T : C143L1.LBox) (Rg : ℝ → ℝ → ℝ → Prop) : RTHD1.InKW %s (FLW494.certSetS %s %s %s %s %s T Rg) :=\n  MF2P.kwPL %s %s (by decide) rfl rfl k T Rg' % (pos, Xc, kr, kk, kd, D5, Xc, lok), '', 'end ' + mod, '', '#print axioms %s.kw' % mod]
o = '%s/%s.lean' % (out, mod.replace('.', '/')); os.makedirs(os.path.dirname(o), exist_ok=True); open(o, 'w').write('\n'.join(L) + '\n'); print('%s\t%d\t%d' % (mod, t[-1], len(Q)))
