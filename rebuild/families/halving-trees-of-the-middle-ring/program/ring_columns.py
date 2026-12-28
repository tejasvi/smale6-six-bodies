"""ring_columns.py OUT: prints the 26 joins of the columns, R462H.Z4FG.Col4 to Col29, below the folder OUT."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cells import COLUMNS, kind
WAY = {'B': 'Or.inl ⟨by decide, by decide, %s⟩', 'C': 'Or.inr (Or.inl ⟨by decide, by decide, %s⟩)', 'D': 'Or.inr (Or.inr ⟨by decide, %s⟩)'}
WAY['E'] = WAY['C']; d = os.path.join(sys.argv[1], 'R462H', 'Z4FG'); os.makedirs(d, exist_ok=True)
for k, cells in COLUMNS.items():
    n = 5 * k - 15; name = {j: 'R462H.Z4F%s.C%d_%d.Cell' % (kind(k, j), k, j) for j in cells}; s = 'trivial'
    for j in range(19 + n, 19, -1):
        s = '⟨%s, %s⟩' % ('fun _ => ' + WAY[kind(k, j)] % (name[j] + '.cell') if j in name else 'fun hh => absurd hh (by decide)', s)
    L = ['import R462H.Z4F.BandFinal4V1'] + ['import ' + name[j] for j in cells] + ['', 'set_option maxRecDepth 100000', '', 'namespace R462H.Z4FG.Col%d' % k, '', 'open HE4B R462H.Z4F', '',
         'theorem col : ColG4 %d 20 %d := %s' % (k, n, s), '', 'end R462H.Z4FG.Col%d' % k, '']
    open(os.path.join(d, 'Col%d.lean' % k), 'w', encoding='utf-8').write('\n'.join(L))
