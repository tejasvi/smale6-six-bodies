#!/usr/bin/env python3

import os
import re
import sys

d, tag = sys.argv[1:3]
form, nm, nf, nq = {}, 0, 0, 0
P = lambda f: os.path.join(d, f)
names = sorted(f for f in os.listdir(d) if re.fullmatch('MMU_' + re.escape(tag) + r'_[VS]\d+\.lean', f))

def again(f):

    if not os.path.exists(P(f)[:-5] + '.ok'):
        return True
    with open(P(f)) as h:
        for l in h:
            if l.startswith('namespace '):
                return False
            m = re.match(r'import (MMU_\S+)', l)
            if m and not os.path.exists(P(m.group(1) + '.ok')):
                return True
    return False

todo = [f for f in names if re.search(r'_S\d+\.lean$', f) and again(f)]
if todo:
    for f in names:
        if re.search(r'_V\d+\.lean$', f):
            ns = None
            with open(P(f)) as h:
                for l in h:
                    if l.startswith('namespace '):
                        ns = l.split()[1]
                    elif l.startswith('theorem '):
                        m = re.match(r'theorem (\w+)_c : PTMQ\.(wchkS|wchkQ) ', l[:120])
                        if m:
                            form[ns, m.group(1)] = m.group(2)
A, B = 'PTMQ.S_tube ', 'GBC146C1BT.WQ.S_tubeQ '
for f in todo:
    ns, out, k, q = None, [], 0, 0
    t = open(P(f)).read()
    for l in t.split('\n'):
        if l.startswith('namespace '):
            ns = l.split()[1]
        elif l.startswith('  tube := by kexact '):
            m = re.search(r' (\w+)_c$', l)
            v = form.get((ns, m.group(1))) if m else None
            if v == 'wchkS' and B in l:
                l = l.replace(B, A)
                k += 1
            elif v == 'wchkQ' and l.startswith('  tube := by kexact ' + A):
                l = l.replace(A, B)
                q += 1
        out.append(l)
    if k + q:
        n = '\n'.join(out)
        if q and not re.search(r'^import GBC146C1BT\.WQuickV1$', n, re.M):
            n = 'import GBC146C1BT.WQuickV1\n' + n
        open(P(f) + '.part', 'w').write(n)
        if not os.path.exists(P(f) + '_old'):
            os.link(P(f), P(f) + '_old')
        os.replace(P(f) + '.part', P(f))
        nm += 1
        nf += k
        nq += q
print('FIXFORM %s modules %d first %d quick %d' % (tag, nm, nf, nq))
