
0
import os, re, sys
out = sys.argv[1]; os.makedirs(out, exist_ok=True); n = 0; bad = []
for f in sys.argv[2:]:
    t = open(f).read(); m = re.search(r'^import KGNS\.T\.(\w+)$', t, re.M)
    if not m: bad.append((f, 'no tube import')); continue
    T = m.group(1)
    t, a = re.subn(r'^(theorem o\w* : )(\w+)\.okX KGNS\.T\.%s\.Q (\.\w+) = true := by (?:decide \+kernel|fastk)$' % T, r'\1PKNS.okF PKNS.T.%s.A \3 \2 = true := by fastk' % T, t, flags=re.M)
    a2 = len(re.findall(r'^theorem o\w* : PKNS\.okF PKNS\.T\.%s\.A ' % T, t, flags=re.M))
    t, b = re.subn(r'^(theorem [uv]\w* : )KGNS\.KZ\.test (.*) := by (?:decide \+kernel|fastk)$', r'\1PKNS.tstP \2 := by fastk', t, flags=re.M)
    t, c = re.subn(r'KGNS\.leaf_piece7 (\(cls := \.\w+\)) KGNS\.T\.%s\.T KGNS\.T\.%s\.hK' % (T, T), r'PKNS.leaf_pieceH \1 KGNS.T.%s.T PKNS.T.%s.hA KGNS.T.%s.hK' % (T, T, T), t)
    t, d = re.subn(r'PKNS\.leaf_pieceG ', 'PKNS.leaf_pieceH ', t)
    if not a2 or b != 2 * a2 or c + d != a2: bad.append((f, 'forms %d, members %d, leaves %d' % (a2, b, c + d))); continue
    t = re.sub(r'^import (?:KGNS\.FastKV[23]|PKNS\.FastV[12]|PKNS\.T\.%s)\n' % T, '', t, flags=re.M)
    t = re.sub(r'^import KGNS\.T\.%s$' % T, 'import KGNS.T.%s\nimport PKNS.T.%s\nimport PKNS.FastV3' % (T, T), t, count=1, flags=re.M)
    open(os.path.join(out, os.path.basename(f)), 'w').write(t); n += 1
for f, e in bad: print('REFUSED', f, '|', e)
print('changed', n, 'refused', len(bad))
