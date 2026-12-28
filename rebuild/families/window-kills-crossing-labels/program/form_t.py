#!/usr/bin/env python3
"""Form t of the chunk files: the shared test of a leaf by its fast twin, statements unchanged."""
import os
import re
import sys
D = sys.argv[1]
FAST = {'theorem sS_': 'FastEval1.S2F3.stage2A_of_fast', 'theorem sL_': 'FastEval1.S2F3.stage2A3_of_fast'}
nfile = 0
cnt = {k: 0 for k in FAST}
for fn in sorted(os.listdir(D)):
    if not re.fullmatch('C\\d+\\.lean', fn):
        continue
    p = os.path.join(D, fn)
    L = open(p).read().split('\n')
    out = []
    changed = 0
    i = 0
    while i < len(L):
        l_ = L[i]
        kind = next((k for k in FAST if l_.startswith(k)), None)
        if kind is None:
            out.append(l_)
            i += 1
            continue
        j = i
        while j < len(L) and j < i + 6 and (not L[j].rstrip().endswith(':= by')) and (not L[j].rstrip().endswith(':=')):
            j += 1
        if j < len(L) and L[j].rstrip().endswith(':= by') and (j + 1 < len(L)) and (L[j + 1].strip() == 'decide +kernel'):
            out.extend(L[i:j])
            out.append(L[j].rstrip()[:-len(' by')])
            out.append('  %s (by decide +kernel)' % FAST[kind])
            cnt[kind] += 1
            changed += 1
            i = j + 2
            continue
        out.append(l_)
        i += 1
    has_imp = any((l_.strip() == 'import FastEval1.S2A3Eq' for l_ in out))
    if changed == 0 and has_imp:
        continue
    if changed == 0 and (not any((l_.strip().startswith('FastEval1.S2F3.') or 'FastEval1.S2F3.' in l_ for l_ in out))):
        continue
    if not has_imp:
        k = max((n for n, l_ in enumerate(out) if l_.startswith('import ')))
        out.insert(k + 1, 'import FastEval1.S2A3Eq')
    tmp = p + '.fast_tmp'
    open(tmp, 'w').write('\n'.join(out))
    os.replace(tmp, p)
    nfile += 1
print('fast_ss_v2: %s: %d chunk files, sS switched %d, sL switched %d' % (D, nfile, cnt['theorem sS_'], cnt['theorem sL_']))
