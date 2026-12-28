#!/usr/bin/env python3

import os
import re
import sys

TREE = re.compile(r'(theorem \w+ : MmDisc1\.KS\.okT \(fun P d => MmMid2\.leafP LAY6 [^\n]* = true := )by decide \+kernel\n')
CLS = re.compile(r'^theorem (W\w+)_ok : (?:MmMid2\.SingOKG\d LAYh POSH6|MmDisc1\.B1\.SingOK6) [^\n]* where$')
OLD = '  tube := by decide +kernel'

def conv(t):
    flags = dict()
    out = []
    cur = None
    nt = keep = 0
    for l in t.split('\n'):
        if l.startswith('namespace '):
            flags = {}
        m = re.match(r'noncomputable def (W\w+) : MmDisc1\.B1\.SingT := ⟨⟨(\w+), (\w+), (\w+)⟩,', l)
        if m:
            flags[m.group(1)] = '⟨%s, %s, %s⟩' % m.groups()[1:]
        if l.startswith('theorem '):
            m = CLS.match(l)
            cur = m.group(1) if m else None
        if l == OLD:
            if cur in flags:
                l = '  tube := by first | kexact GBC146C1BT.WW.S_tubeW (cx := %s_cx) (yx := %s_yx) (rad := %s_rad) %s PINX_ok PINXH_ok (by decide +kernel) | decide +kernel' % (cur, cur, cur, flags[cur])
                nt += 1
            else:
                keep += 1
        out.append(l)
    return '\n'.join(out), nt, keep

def main():
    fs = sys.argv[1:]
    pend = '--pending' in fs
    fs = [f for f in fs if f != '--pending']
    nf = ch = a = b = k = 0
    for f in fs:
        nf += 1
        if pend and os.path.exists(f[:-5] + '.ok'):
            continue
        t = open(f).read()
        if 'GBC146C1BT.' in t:
            continue
        m = re.search(r'^import PTMQ\.WDenseV2M?\n', t, re.M)
        if not m:
            continue
        t2, n2 = TREE.subn(r'\1GBC146C1BT.LF.tree_ok (by decide +kernel)\n', t)
        t2, n1, kk = conv(t2)
        k += kk
        if n1 + n2 == 0:
            continue
        t2 = t2[:m.end()] + ('import GBC146C1BT.WWideV1\n' if n1 else '') + ('import GBC146C1BT.LeafV1\n' if n2 else '') + t2[m.end():]
        open(f + '_new', 'w').write(t2)
        if not os.path.exists(f + '_old'):
            os.replace(f, f + '_old')
        os.replace(f + '_new', f)
        ch += 1
        a += n1
        b += n2
    print('CONV_S files %d changed %d tubes %d trees %d kept %d' % (nf, ch, a, b, k))

main()
