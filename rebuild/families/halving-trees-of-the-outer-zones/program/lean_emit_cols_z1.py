"""Prints the columns Col<k> of the kind Z4M."""
import sys, os
root = sys.argv[1]; pre = sys.argv[2] if len(sys.argv) > 2 else 'H4BH1.Z4M'
def cellOK(k, j):
    return (not (5*k+5 <= j)) and (not (j+1 <= 20)) and (not (30 <= k)) and (not (2048*(j+1) <= 49 + 2048*k)) and \
           (not (20 <= k and 36*(j+1) <= 37*k)) and (not (18 <= k and 40*(j+1) <= 41*k))
d = os.path.join(root, *pre.split('.'))
os.makedirs(d, exist_ok=True)
cols = []
for k in range(30):
    n = max(5 * k - 15, 0)
    if n == 0:
        continue
    oks = [j for j in range(20, 20 + n) if cellOK(k, j)]
    ents = [('fun _ => %s.C%d_%d.Cell.cell' % (pre, k, j)) if cellOK(k, j) else 'fun hh => absurd hh (by decide)' for j in range(20, 20 + n)]
    nest = 'trivial'
    for e in reversed(ents):
        nest = '⟨%s, %s⟩' % (e, nest)
    L = ['import H4BH1.Z4MAsmV1'] + ['import %s.C%d_%d.Cell' % (pre, k, j) for j in oks] + [
        '', 'set_option maxRecDepth 100000', '', 'namespace %s.Col%d' % (pre, k), '', 'open HE4B H4BH1.Z4MAsmV1', '',
        'theorem col : ColTZ %d 20 %d := %s' % (k, n, nest), '', 'end %s.Col%d' % (pre, k), '']
    open(os.path.join(d, 'Col%d.lean' % k), 'w').write('\n'.join(L))
    cols.append(k)
L = ['import Mathlib.Tactic.IntervalCases', 'import H4BH1.Z4MAsmV1'] + ['import %s.Col%d' % (pre, k) for k in cols] + [
    '', 'set_option maxRecDepth 100000', '', 'namespace %s.Final' % pre, '', 'open HE4B H4BH1.Z4MAsmV1', '',
    'theorem cols : ∀ k, k < 30 → ColTZ k 20 (5 * k - 15) := by', '  intro k hk', '  interval_cases k'] + \
    ['  · exact %s.Col%d.col' % (pre, k) if k in cols else '  · exact trivial' for k in range(30)] + [
    '', 'theorem z4m : HE2.Z4MidSplitV1.E4LowZ4OffTubeProp 16 16 (1 / 40) := H4BH1.Z4MAsmV1.z4m_of_cols cols', '',
    'end %s.Final' % pre, '', '#print axioms %s.Final.z4m' % pre, '']
open(os.path.join(d, 'Final.lean'), 'w').write('\n'.join(L))
M = ['import %s.Final' % pre, '', 'example : HE2.Z4MidSplitV1.E4LowZ4OffTubeProp 16 16 (1 / 40) := %s.Final.z4m' % pre, '',
     '#print axioms %s.Final.z4m' % pre, '']
open(os.path.join(d, 'Match.lean'), 'w').write('\n'.join(M))
print('columns %d, final + match written' % len(cols))
