
0
import os, re, sys
out = sys.argv[1]; os.makedirs(out, exist_ok=True); n = 0; bad = []
for f in sys.argv[2:]:
    t = open(f).read(); m = re.search(r'^import KGNS\.T\.(\w+)$', t, re.M)
    if not m: bad.append((f, 'no tube import')); continue
    T = m.group(1)
    t, a = re.subn(r'^(theorem o\w* : )(\w+)\.okX KGNS\.T\.%s\.Q (\.\w+) = true := by (?:decide \+kernel|fastk)$' % T, r'\1PKNS.okF PKNS.T.%s.A \3 \2 = true := by fastk' % T, t, flags=re.M)
    z = 'KGNS.KZ.test' in t
    t, b = re.subn(r'^(theorem [uv]\w* : )KGNS\.KZ\.test (.*) := by (?:decide \+kernel|fastk)$', r'\1KGNS.KZ.test \2 := by fastk', t, flags=re.M) if z else re.subn(r'^(theorem [uv]\w* : )KGNS\.K[XY]\.test (.*) := by (?:decide \+kernel|fastk)$', r'\1KGNS.KY.test \2 := by fastk', t, flags=re.M)
    t, c = re.subn(r'KGNS\.leaf_piece7 (\(cls := \.\w+\)) KGNS\.T\.%s\.T KGNS\.T\.%s\.hK' % (T, T), r'PKNS.leaf_pieceG \1 KGNS.T.%s.T PKNS.T.%s.hA KGNS.T.%s.hK' % (T, T, T), t) if z else re.subn(r'KGNS\.leaf_piece[56] (\(cls := \.\w+\)) KGNS\.T\.%s\.T KGNS\.T\.%s\.hK' % (T, T), r'PKNS.leaf_pieceF \1 KGNS.T.%s.T PKNS.T.%s.hA KGNS.T.%s.hK' % (T, T, T), t)
    if not a or b != 2 * a or c != a: bad.append((f, 'tests %d, members %d, leaves %d' % (a, b, c))); continue
    t = re.sub(r'^import KGNS\.FastKV[23]\n', '', t, flags=re.M)
    t = re.sub(r'^import KGNS\.T\.%s$' % T, 'import KGNS.T.%s\nimport PKNS.T.%s\nimport PKNS.FastV%d' % (T, T, 2 if z else 1), t, count=1, flags=re.M)
    open(os.path.join(out, os.path.basename(f)), 'w').write(t); n += 1
for f, e in bad: print('REFUSED', f, '|', e)
print('changed', n, 'refused', len(bad))
