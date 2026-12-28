"""The Lean text of one cell out of its trees: first form (edition A) one theorem per leaf, second form (B to F) nested terms with a theorem of its own for every part with at least KL leaves."""
from tree import *
import tables as TB
HEAD = '''import %s

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.all false
set_option Elab.async false

/-! joint tree of the exclusion without classes in the chart (s, u2), %s (s0Large1, after emit_joint_v4.py of s0ePlace1) -/

noncomputable section

'''
BF = ('a', 'a1', 'a2', 'f', 'f1', 'nu', 'kap', 'ik', 'K', 'b', 'b2', 'qa', 'qb', 'qa3', 'qb3', 'am', 'bm', 'ab', 'nk'); MF = ('m1', 'm2', 'm3', 'm12', 'm13', 'm23', 'iqa', 'iqb')
def dl(d): return '⟨%s⟩' % ', '.join(z(q) for q in d)
def bdl(B): return '⟨%s⟩' % ', '.join(dl(getattr(B, k)) for k in BF)
def mhl(V): return '⟨%s, %d⟩' % (', '.join(dl(getattr(V, k)) for k in MF), V.kh)
def wal(w): return '⟨%s⟩' % ', '.join('⟨%s⟩' % ', '.join(z(q) for p in v for q in p) for v in w)
def rwl(a): return '⟨%s, %s, %s, %s⟩' % (z(a[0][0]), z(a[1][0]), z(a[2][0]), z(a[2][1]))
def wul(t): return '⟨%s, %s, %d, %d, %s⟩' % (rwl(t.aA), rwl(t.aT), t.aA[0][2], t.aT[0][2], wal([((0, 0),) * 4] + list(t.wit)))
def lean(ns, o, ed):
    root = o['root']; ls = [HEAD % (ed['import'], ed['made'])]; w = ls.append; done = set(); first = ed['form'] == 1; so = ed['small'] == 'S'; pf = '(by decide +kernel)' if first else 'krfl%'; pt = 'by decide +kernel' if first else 'krfl%'; KL = ed['KL']
    w('namespace %s\n\nopen S0EX CSFR S0EJ S0EH S0EA%s\n' % (ns, ' S0EU' if so else '')); b = root.b; w('def e0 : Nat := %d\ndef l0 : Nat := %d\ndef X0 : Nat := %d\ndef Z0 : Nat := %d' % (b.e0, b.l0, b.X0, b.Z0)); w('def W0 : D := ' + dl(root.sq))
    def base(n, run):
        if ('B', n.id) not in done:
            done.add(('B', n.id)); w('def B%d : BX := ⟨%s⟩' % (n.id, ', '.join(z(q) for q in tuple(n.bx) + TB.AW)))
            if n.id != root.id: w('def W%d : D := %s' % (n.id, dl(n.sq)))
        if run and ('P', n.id) not in done:
            i = n.id; done.add(('P', i)); w("def t%d : TB := ⟨%s, %s, %s⟩\ntheorem tab%d : S0EU.TabS B%d W%d t%d.B t%d.B' t%d.W := S0EU.tabS_of %s t%d %s" % (i, bdl(n.t.B), bdl(n.t.B2), mhl(n.t.W), i, i, i, i, i, i, wul(n.t), i, pf))
    par = {'L': ('RL e0 1099511627776', 'S0EU.leafL', 'LEx.run', 'S0EU.quadL'), 'N': ("RL' e0 1099511627776", "S0EU.leafL'", 'LEx.run', "S0EU.quadL'"), 'M': ('RO l0 e0 X0 X0', 'S0EU.leafM2', 'MEx.run', 'S0EU.quadO') if so else ('RN l0 e0 X0 X0', 'S0EU.leafM', 'MEx.run', 'S0EU.quadN'), 'F': ('RF Z0 Z0', 'S0EU.leafF', 'MEx.run', 'S0EU.quadF')}
    word = lambda q: q.v | (1 << q.n)
    def leaf(rg, n, t):
        kd = t[5] if len(t) > 5 else ''; lf, run = par[rg][1:3]
        if kd == 'S': return 'S0EU.leafS tab%d %s' % (n.id, pf)
        if kd == 'R': return 'S0EU.leafR tab%d 0x%x %s' % (n.id, t[3], pf)
        if kd == 'J': return "S0EU.leafLH%s tab%d 0x%x %s" % ("'" if rg == 'N' else '', n.id, t[3], pf)
        if kd == 'H': return 'S0EU.leafH%s tab%d (HEx.run 40 0x%x %s)' % ('2' if so else '', n.id, word(t[3]), pf)
        return '%s tab%d (%s 40 0x%x %s)' % (lf, n.id, run, word(t[3]), pf)
    def quarters(n, c):
        if c[1] == 'q' and ('Q', c[2][0].id) not in done: done.add(('Q', c[2][0].id)); w('theorem qd%d : S0EU.quadOK W%d %s = true := %s' % (c[2][0].id, n.id, ' '.join('W%d' % q.id for q in c[2]), pt))
        return 'S0EU.cutS' if c[1] == 's' else 'S0EU.cutQ4 qd%d' % c[2][0].id
    def go1(rg, t):
        n, path = t[1], t[2]; nm = '%s%d_%s' % (rg, n.id, ''.join(map(str, path))); pl = '[' + ', '.join(map(str, reversed(path))) + ']'; base(n, t[0] == 'leaf'); hd = 'theorem %s : S0EU.ExS (PtR (%s %s)) B%d W%d := ' % (nm, par[rg][0], pl, n.id, n.id)
        if t[0] == 'leaf': w(hd + leaf(rg, n, t)); return nm
        k = [go1(rg, q) for q in t[3 if t[0] == 'quad' else 4]]
        if t[0] == 'quad': w(hd + '%s %s %s' % (par[rg][3], pf, ' '.join(k))); return nm
        for q in t[3][2]: base(q, False)
        w(hd + '%s %s' % (quarters(n, t[3]), ' '.join(k))); return nm
    def go2(rg, t):
        """(term, number of leaves in it)"""
        n, path = t[1], t[2]; pl = '[' + ', '.join(map(str, reversed(path))) + ']'; base(n, t[0] == 'leaf')
        if t[0] == 'leaf': return leaf(rg, n, t), 1
        if t[0] == 'quad': k = [go2(rg, q) for q in t[3]]; tm = '%s %s %s' % (par[rg][3], pf, ' '.join('(%s)' % q for q, _ in k))
        else:
            c = t[3]
            for q in c[2]: base(q, False)
            k = [go2(rg, q) for q in t[4]]; tm = '%s %s' % (quarters(n, c), ' '.join('(%s : S0EU.ExS _ B%d W%d)' % (q, m.id, m.id) for (q, _), m in zip(k, c[2])))
        m = sum(j for _, j in k)
        if m < KL: return tm, m
        nm = '%s%d_%s' % (rg, n.id, ''.join(map(str, path))); w('theorem %s : S0EU.ExS (PtR (%s %s)) B%d W%d := %s' % (nm, par[rg][0], pl, n.id, n.id, tm)); return nm, 0
    base(root, True); r = root.id; nm = [go1(g, merge3(o[g], ed['merge'])) if first else '(%s)' % go2(g, merge3(o[g], ed['merge']))[0] for g in 'LNMF']
    w('theorem rad : radT t%d.B e0 l0 X0 Z0 = true := %s\n/-- no lead point over the base box has its root `u2` in the square -/\ntheorem ex : S0EU.ExS (PtR fun _ => True) B%d W%d := S0EU.ex_tab%s tab%d rad %s\n\nend %s\n' % (r, pt, r, r, '2' if so else '', r, ' '.join(nm), ns))
    w('end\n\n#print axioms %s.ex\n' % ns)
    return '\n'.join(ls)
