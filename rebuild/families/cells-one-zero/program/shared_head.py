"""shared_head.py HEAVY.lean OUT.lean: two facts that do not depend on the cell (prog_ok, out_len) are taken from the shared file <HEADS>.HeadE3F or <HEADS>.HeadE3W (env HEADS) instead of being proved in every cell.  env WCHART: first part of the name of the light chart files of the chart with mu = w^3."""
import os, re, sys
s = open(sys.argv[1]).read(); n = len(re.findall(r'^-- ==== \S+K ====\n', s, re.M)); assert n > 0
a = '''def insOKb : Ins → Bool
  | .pow _ m => decide (2 ≤ m)
  | _ => true

theorem progOK_of_b (p : List Ins) (h : p.all insOKb = true) : ProgOK p := by
  intro ins hins
  have := List.all_eq_true.mp h ins hins
  cases ins <;> simp_all [insOKb, InsOK]

'''
b = 'theorem prog_ok : ProgOK prog := progOK_of_b prog (by decide +kernel)\n'; c = 'theorem out_len : out.length = 11 := by decide +kernel\n'
assert s.count(a) == n and s.count(b) == n and s.count(c) == n and ('PK2.ChartE3FV1' in s) != ('PK2.ChartE3WV1' in s), (n, s.count(a), s.count(b), s.count(c))
X = 'E3W' if 'PK2.ChartE3WV1' in s else 'E3F'; P = os.environ.get('WCHART', 'BA2RL') if X == 'E3W' else 'BA2RL'; HP = os.environ['HEADS']; s = s.replace(a, '').replace(b, 'theorem prog_ok : ProgOK prog := %s.Head%s.prog_ok\n' % (HP, X)).replace(c, 'theorem out_len : out.length = 11 := %s.Head%s.out_len\n' % (HP, X))
i = s.index('import %s.Cse%s_ok\n' % (P, X)); s = s[:i] + 'import %s.Head%s\n' % (HP, X) + s[i:]
open(sys.argv[2], 'w').write(s); print('cells', n)
