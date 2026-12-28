#!/usr/bin/env python3
"""the check of the box tree (theorem ok : t.ok = true, one kernel run over all boxes, about 3 GB for 1,000 boxes) of a union module FWSE/UZ/T<ID>.lean or Tq<ID>.lean is cut into parts:
T keeps the trees, `fit` and the pass over the bounding boxes (okB) and gets the test of one leaf (chkT); modules Y<ID>B<nn> (stage of the modules E, SIZE parts t<k> each) prove `t<k>.lv.all (chkT t) = true`; U puts them together to the same theorem ok.  LIST (module TAB stage) gets the new lines.
Text only; nothing is left out: Lean checks the joined theorem ok : t.ok = true as before.  Does nothing (says so) when the tree has fewer than 8 parts or is cut already."""
import sys, re, os
SRC, ID, LIST = sys.argv[1:4]; SIZE = int(sys.argv[4]) if len(sys.argv) > 4 else 5; Z = SRC + '/FWSE/UZ/'; q = 'q' if os.path.exists(Z + 'Tq%s.lean' % ID) else ''; T = Z + 'T%s%s.lean' % (q, ID); U = Z + 'U%s%s.lean' % (q, ID); s = open(T).read(); u = open(U).read(); OK = 'theorem ok : t.ok = true := by decide +kernel'
parts = [int(k) for k in re.findall(r'^def t(\d+) : DT := ', s, re.M)]
if 'def chkT ' in s: print('split_ok', ID, 'cut already'); sys.exit(0)
if len(parts) < 8: print('split_ok', ID, 'only', len(parts), 'parts, left as it is'); sys.exit(0)
assert s.count(OK) == 1 and parts == list(range(len(parts))), 'form of T'
top = re.search(r'^def t : DT := (.*)$', s, re.M).group(1); toks = re.findall(r'\.node|\bt\d+\b', top); pos = 0
assert sorted(int(x[1:]) for x in toks if x[0] == 't') == parts and '.leaf' not in top, 'the top holds other things than nodes and parts'
def term():   # prefix form of the top: .node ⟨..⟩ (l) (r)
    global pos
    x = toks[pos]; pos += 1
    if x == '.node': a = term(); b = term(); return 'ynode (%s) (%s)' % (a, b)
    return 'y' + x[1:]
tm = term(); assert pos == len(toks)
new = '''theorem okB : t.okB t.rb = true := by decide +kernel
/-- the test of one leaf (the second half of `DT.ok`), for any tree `s` -/
def chkT (s : DT) (x : ℕ × FWSE.ZU.B6) : Bool := (FWSE.ZU.eqB (s.get x.1).box x.2 && (s.get x.1).nb.all fun k => Nat.beq (s.adr k) k) && s.qry x.2 fun j _ => Nat.ble j x.1 || prOK s.get x.1 j (s.get x.1).ct
theorem ynode {s : DT} {b : FWSE.ZU.B6} {l r : DT} (h1 : l.lv.all (chkT s) = true) (h2 : r.lv.all (chkT s) = true) : (DT.node b l r).lv.all (chkT s) = true := by
  show (l.lv ++ r.lv).all (chkT s) = true
  rw [List.all_append, h1, h2]; rfl
/-- **the check of a tree from its two halves** -/
theorem okT {s : DT} (h1 : s.okB s.rb = true) (h2 : s.lv.all (chkT s) = true) : s.ok = true := by
  unfold DT.ok
  rw [h1, Bool.true_and]; exact h2'''
s2 = s.replace(OK, new); ns = re.search(r'^namespace (\S+)$', s, re.M).group(1); op = re.search(r'^open .*$', s, re.M).group(0); mods = []
L = [l.rstrip('\n').split('\t') for l in open(LIST) if l.strip()]; stg = {m[0]: m[1] for m in L}; mt, mu = 'FWSE.UZ.T%s%s' % (q, ID), 'FWSE.UZ.U%s%s' % (q, ID); es = [int(v) for m, v in stg.items() if m.startswith('FWSE.UZ.E%s%s' % (q, ID))]; se = max(es) if es else int(stg[mu]) - 1; assert int(stg[mt]) < se < int(stg[mu]), 'stages'
for g in range(0, len(parts), SIZE):
    m = 'Y%s%sB%02d' % (q, ID, g // SIZE); mods.append(m)
    open(Z + m + '.lean', 'w').write('import %s\n\nset_option autoImplicit false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n\n/-! # FWSE.UZ.%s (esc3Chart1, split_ok_v1.py): the test of the leaves of the parts %d to %d of the box tree -/\n\nnamespace %s\n\n%s\n\nnoncomputable section\n\n' % (mt, m, parts[g], parts[min(g + SIZE, len(parts)) - 1], ns, op)
        + ''.join('theorem y%d : t%d.lv.all (chkT t) = true := by decide +kernel\n' % (k, k) for k in parts[g:g + SIZE]) + '\nend\n\nend %s\n' % ns)
i = u.index('import ' + mt); j = u.index('\n', i) + 1; u2 = u[:j] + ''.join('import FWSE.UZ.%s\n' % m for m in mods) + u[j:]; k = u2.index('noncomputable section\n') + len('noncomputable section\n')
u2 = u2[:k] + '\n/-- **the check of the box tree**, from its parts -/\ntheorem ok : t.ok = true := okT okB (%s)\n' % tm + u2[k:]
for f, t in ((T, s2), (U, u2)): open(f + '.new', 'w').write(t); os.replace(f + '.new', f)
out = []
for m in L:
    out.append('\t'.join(m))
    if m[0] == mt: out += ['FWSE.UZ.%s\t%d' % (x, se) for x in mods]
open(LIST + '.new', 'w').write('\n'.join(out) + '\n'); os.replace(LIST + '.new', LIST); print('split_ok', ID, 'parts', len(parts), 'modules', len(mods), 'stage', se)
