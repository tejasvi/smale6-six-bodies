#!/usr/bin/env python3
"""Lean text of the leaf PZT1T.CellV1 for one box with three zeros (unknowns P)
cells(b, EX) -> result of t1cell_twin_v1.Box.best or None;  text(o, J, name, st, C) -> lines for the namespace FWSG.C.<box> (names T c h okc loc cell of the box in scope, rin = its list rinN): data y<i> rho<i> t<i>.., theorems p<i> (a part each), kc.. (parts together), the last one <name> : <st>
command line (test of the numbers alone): t1cell_lean_v1.py COVER INDEX_IN_THE_FILE OUT.lean MODULE [PARTS a:b]"""
import sys, os, gzip, pickle; sys.set_int_max_str_digits(0)
import t1cell_twin_v1 as TC, gb_hold3_v1 as H3
li = lambda l: '[' + ', '.join('(%d)' % v if v < 0 else '%d' % v for v in l) + ']'
def cells(b, EX): B = TC.Box(b['C'], b['ci'], b['hi_'], [list(map(int, r)) for r in EX], int(b['J'])); return B.best()
def dat(D): return '⟨[], [], %s, %s, %s, %d, %d, %s, %s, %s, %s, %s, %d, %d, %d, %d⟩' % (li(D['cr']), li(D['ci']), li(D['r']), D['d'], D['a'], li(D['c']), li(D['md']), li(D['lo']), li(D['up']), li(D['v']), D['ls'], D['ua'], D['C1'], D['C2'])
def tree(t, nm, out, most=24):      # subtrees with at most `most` kills in a line, larger ones as definitions of their own
    def rec(t):
        if t[0] == 'ex': return '.ex', 0
        if t[0] == 'kl': return '(.kl %s)' % dat(t[1]), 1
        q = [rec(x) for x in t[1:]]; n = sum(x[1] for x in q); s = '(.nd %s)' % ' '.join(x[0] for x in q)
        if n > most: m = '%s_%d' % (nm, len(out)); out.append('def %s : PZT1T.Cell.QT := %s' % (m, s[1:-1])); return m, 0
        return s, n
    s, _ = rec(t); out.append('def %s : PZT1T.Cell.QT := %s' % (nm, s[1:-1] if s.startswith('(') else s)); return out
z3 = lambda v: '(%s)' % ', '.join('%d' % x for x in v)
prt = lambda A: '(%s)' % ', '.join('(%d, %d)' % e for e in A)
def parts(t): return [t] if isinstance(t, dict) else parts(t[2]) + parts(t[3])
def number(t, n=[0]):
    if isinstance(t, dict): t['i'] = n[0]; n[0] += 1
    else: number(t[2], n); number(t[3], n)
def ptext(q, k, J, CC, full=True):
    i = q['i']; Y = ['(%s)' % ', '.join(map(str, (q['Y'][j][0][0], q['Y'][j][0][1], *q['RY'][j]))) if j in q['RY'] else '(0, 0, 0, 0)' for j in range(30)]; o = ['def y%d : List PZT1T.Cell.R4 := [%s]' % (i, ', '.join(Y)), 'def rho%d : List ℕ := [%s]' % (i, ', '.join(str(q['Y'][j][1]) if j in q['RY'] else '0' for j in range(30)))]
    tree(q['t'], 't%d' % i, o); a = dict(i=i, A=prt(q['A']), c=z3(q['c2']), h=z3(q['h2']), w=q['w'], e=q['e0'], k=k, ML=li(q['M'][0]), MH=li(q['M'][1]), J=J, CC=CC)
    if full: o += ['theorem p%(i)d : PZT1T.Cell.KC %(J)d %(CC)s T c h %(A)s := PZT1T.Cell.t1_cell (by norm_num) cell.cd okc loc rfl rfl (by decide +kernel) (by decide +kernel) (c\' := %(c)s) (h\' := %(h)s) (Y := y%(i)d) (rho := rho%(i)d) (w := %(w)d) (e0 := %(e)d) (k := %(k)d) (ML := %(ML)s) (MH := %(MH)s) (r := 3) (S := 1099511627776) (t := t%(i)d)' % a + ' (by decide +kernel)' * 6]
    else: o += ['theorem a%(i)d : FWSG.K.prt c h %(c)s %(h)s %(A)s = true := by decide +kernel' % a, 'theorem b%(i)d : PZT1T.Cell.rngR T %(A)s y%(i)d rinN (GBT3.jsT %(J)d [4, 5, 6, 7, 8, 9]) = true := by decide +kernel' % a, 'theorem c%(i)d : PZT1T.Cell.rhB y%(i)d rho%(i)d (GBT3.jsT %(J)d [4, 5, 6, 7, 8, 9]) = true := by decide +kernel' % a,
                 'theorem d%(i)d : PZT1T.Cell.rtW (PZT1T.Cell.dY y%(i)d rho%(i)d 28) (PZT1T.Cell.dY y%(i)d rho%(i)d 29) %(w)d (%(e)d * 2 ^ %(k)d) = true := by decide +kernel' % a,
                 'theorem q%(i)d : PZT1T.Cell.qtB (PZT1T.Cell.dY y%(i)d rho%(i)d 28) (PZT1T.Cell.dY y%(i)d rho%(i)d 29) (PZT1T.Cell.lE y%(i)d rho%(i)d) (PZT1T.Cell.lO %(J)d y%(i)d rho%(i)d) (PZT1T.Cell.lW %(J)d y%(i)d rho%(i)d) %(ML)s %(MH)s %(e)d t%(i)d %(k)d 0 0 = true := by decide +kernel' % a]
    return o
def glue(t): return 'p%d' % t['i'] if isinstance(t, dict) else '(PZT1T.Cell.kc_cut%d %s %s)' % (t[0], glue(t[2]), glue(t[3]))
def text(o, J, name, st, CC):
    number(o[2], [0]); L = []
    for q in parts(o[2]): L += ptext(q, o[1], J, CC)
    return L + ['theorem %s : %s := PZT1T.Cell.ka_cells okc rfl %s' % (name, st, glue(o[2]))]
if __name__ == '__main__':
    d = pickle.load(gzip.open(sys.argv[1])); b = d['boxes'][int(sys.argv[2])]; o = cells(b, d['EX']); assert o; J = int(b['J']); C = b['C']; c, h = [int(v) for v in b['ci']], [int(v) for v in b['hi_']]; E = ['(1, 0, 0)', '(0, 1, 0)', '(0, 0, 1)']; M = sys.argv[4]; number(o[2], [0]); P = parts(o[2]); a, z = map(int, sys.argv[5].split(':')) if len(sys.argv) > 5 else (0, len(P))
    L = ['import PZT1T.CellV1', '', 'set_option autoImplicit false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', '', 'namespace ' + M, 'open MixHoTM.V0 PK2 PK2.RG FWSG FWSG.K', '', 'def pcs : List (List ((ℕ × ℕ × ℕ) × ℤ)) := [%s]' % ', '.join('[((0, 0, 0), (%d)), (%s, (%d))]' % (c[i], E[i], h[i]) for i in range(3)), 'def rinN : List ℕ := [%s]' % ', '.join(str(int(v)) for v in C['rinN']),
         'def cenSt : List (List (ℕ × ℕ)) := [%s]' % ', '.join('[(%d, %d)]' % (int(q[0][0]), int(q[0][1])) for q in C['cen_st']), 'noncomputable def T : PTube1 := FWT3.TOf3 [] [] pcs (List.replicate 30 []) [] cenSt []', 'def c : ℤ × ℤ × ℤ := %s' % z3(c), 'def h : ℤ × ℤ × ℤ := %s' % z3(h)]
    for q in P[a:z]: L += ptext(q, o[1], J, None, full=False)
    open(sys.argv[3], 'w').write('\n'.join(L + ['end ' + M]) + '\n'); print('parts', len(P), 'kills', o[4], 'without root', o[5], 'depth', o[1], 'written parts', len(P[a:z]), 'kills in them', sum(q['k'] for q in P[a:z]), 'bytes', os.path.getsize(sys.argv[3]))
