# cut_last_check.py: cuts the file Hok2 into parts and a file that puts them together
import os
import re
import sys

D, MOD, G = sys.argv[1], sys.argv[2], int(sys.argv[3])
src = os.path.join(D, 'Hok2.lean')
L = open(src).read().split('\n')

k_ns = L.index('namespace %s' % MOD)
k_thm = next(k for k, l in enumerate(L) if l.startswith('theorem hok2 : ∀ i < '))
k_by = next(k for k in range(k_thm, len(L)) if L[k].endswith(':= by'))
assert L[k_by + 1] == '  intro i hi' and L[k_by + 2] == '  interval_cases i', 'unexpected hok2 proof head'
k_end = L.index('end %s' % MOD)
imports = [l for l in L[:k_ns] if l.startswith('import ')]
head = [l for l in L[len(imports):k_ns + 1]]
opens_k = k_ns + 1
while not L[opens_k].startswith('open '):
    opens_k += 1
opens = L[opens_k]
helpers = L[opens_k + 1:k_thm]
stmt = L[k_thm:k_by + 1]
nL = int(re.match(r'theorem hok2 : ∀ i < (\d+),', stmt[0]).group(1))
blocks, cur = [], None
for l in L[k_by + 3:k_end]:
    if l == '  · intro j hj':
        cur = [l]
        blocks.append(cur)
    elif cur is not None:
        cur.append(l)
blocks = [[l for l in b] for b in blocks]
while blocks and blocks[-1] and blocks[-1][-1] == '':
    blocks[-1].pop()
assert len(blocks) == nL, ('leaf blocks', len(blocks), nL)

hl, cur_i = {}, None
for l in helpers:
    m = re.match(r'theorem (len2|s1|len3)_(\d+)(_\d+)? :', l)
    if m:
        cur_i = int(m.group(2))
    if cur_i is not None:
        hl.setdefault(cur_i, []).append(l)
assert sorted(hl) == list(range(nL)), 'helper theorems do not cover every leaf'

body0 = [stmt[0].replace('theorem hok2 : ∀ i < %d, ' % nL, 'theorem hok2_@ : ', 1)] + stmt[1:]
assert 'fun i' not in '\n'.join(body0), 'statement binds i inside: textual specialisation unsafe'

def leaf_thm(i):
    s = [re.sub(r'\bi\b', str(i), l) for l in body0]
    s[0] = s[0].replace('hok2_@', 'hok2_%d' % i, 1)
    b = blocks[i]
    pr = ['  intro j hj'] + [l[2:] if l.startswith('  ') else l for l in b[1:]]
    return s + pr

os.rename(src, src + '.unsplit')
per = (nL + G - 1) // G
parts = []
for g in range(G):
    ii = list(range(g * per, min(nL, (g + 1) * per)))
    if not ii:
        continue
    out = imports + head + [opens, '']
    for i in ii:
        out += hl[i]
    for i in ii:
        out += [''] + leaf_thm(i)
    out += ['', 'end %s' % MOD, '']
    fp = os.path.join(D, 'Hok2P%d.lean' % g)
    assert not os.path.exists(fp), fp
    open(fp, 'w').write('\n'.join(out))
    parts.append(g)
top = ['import %s.Hok2P%d' % (MOD, g) for g in parts] + head + [opens, ''] + stmt + ['  intro i hi', '  interval_cases i']
top += ['  · exact hok2_%d' % i for i in range(nL)]
top += ['', 'end %s' % MOD, '', '#print axioms %s.hok2' % MOD, '']
open(src, 'w').write('\n'.join(top))
print('split %s: %d leaves -> %d parts (%d leaves each), top module %d lines' % (src, nL, len(parts), per, len(top)))
