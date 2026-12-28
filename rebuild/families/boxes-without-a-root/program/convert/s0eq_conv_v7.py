import os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import s0eq_lib_v7 as Q
src, out = sys.argv[1], sys.argv[2]; Q.CAP = int(float(sys.argv[3]) * 8192) if len(sys.argv) > 3 else 8 * 8192; st = {}
def cel(l):
    b, r, e = Q.cell(l, st); return b + [x for x, _ in r] + e
L = open(src).read().split('\n'); O = []; i = 0
while i < len(L):
    if L[i] == 'import S0EA.LeafV1':
        O += [L[i], 'import S0EL.LightV3', 'import S0EQ.RunV1', 'import S0EZ.MidRunV1']; i += 1
        if L[i] == 'import S0EL.LightV3': i += 1
        if any('S0EY.tab_of_affw' in l[:200] for l in L if l.startswith('theorem tab')): O.append('import S0EY.KapV1')
        continue
    m = re.match(r'namespace (p\d+)$', L[i])
    if m:
        j = i + 1
        while L[j] != 'end ' + m.group(1): j += 1
        O += [L[i]] + cel(L[i + 1:j]) + [L[j]]; i = j + 1; continue
    m = re.match(r'namespace (S0EAB\.\S+)$', L[i])
    if m and not any(re.match(r'namespace p\d+$', l) for l in L):
        j = i + 1
        while L[j] != 'end ' + m.group(1): j += 1
        O += [L[i]] + cel(L[i + 1:j]) + [L[j]]; i = j + 1; continue
    if L[i] == 'import S0EY.KapV1': i += 1; continue
    O.append(L[i]); i += 1
if not st.get('cells'): sys.exit('no cell in ' + src)
open(out, 'w').write('\n'.join(O)); print('S0EQ', ' '.join('%s %d' % z for z in st.items()), 'bytes in', sum(len(l) + 1 for l in L), 'out', sum(len(l.encode()) + 1 for l in O))
