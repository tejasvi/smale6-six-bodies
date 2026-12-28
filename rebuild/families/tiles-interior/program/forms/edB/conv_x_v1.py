#!/usr/bin/env python3

import os
import re
import sys

HEAD = re.compile(r'theorem (W\w+)_ok : (MmMid2\.SingOKG\d LAYh POSH6|MmDisc1\.B1\.SingOK6|MmDisc1\.B1\.SingOK2) [^\n]* where$')
FLAG = re.compile(r'noncomputable def (W\w+) : MmDisc1\.B1\.SingT := ⟨⟨(\w+), (\w+), (\w+)⟩,')
WIDE = re.compile(r'  tube := by first \| kexact GBC146C1BT\.(?:WW\.S_tubeW|WQW\.S_tubeQW|WR84\.S_tubeR84) \(cx := (\w+)_cx\) \(yx := (\w+)_yx\) \(rad := (\w+)_rad\) (⟨\w+, \w+, \w+⟩) PINX_ok PINXH_ok \(by decide \+kernel\) \| decide \+kernel$')
OLD = '  tube := by decide +kernel'
DATA = re.compile(r'noncomputable def (W\w+)_(cx|yx|rad) ')
F2 = '  tube := by first | kexact NPSREF1L.F2_tubeX (cx := %s_cx) (yx := %s_yx) (rad := %s_rad) %s PINX_ok (by decide +kernel) | decide +kernel'
SX = '  tube := by first | kexact NPSREF1L.S_tubeX (cx := %s_cx) (yx := %s_yx) (rad := %s_rad) %s PINX_ok PINXH_ok (by decide +kernel) | decide +kernel'

def conv(t):
    flags, data, out = {}, set(), []
    cur = form = None
    nl = ns = keep = 0
    for l in t.split('\n'):
        if l.startswith('namespace '):
            flags, data = {}, set()
            cur = None
        m = DATA.match(l)
        if m:
            data.add(m.groups())
        m = FLAG.match(l)
        if m:
            flags[m.group(1)] = '⟨%s, %s, %s⟩' % m.groups()[1:]
        if l.startswith('theorem '):
            m = HEAD.match(l)
            cur, form = (m.group(1), m.group(2)) if m else (None, None)
        if l.startswith('  tube := by '):
            m = WIDE.match(l)
            if l == OLD or m:
                have = cur in flags and all((cur, k) in data for k in ('cx', 'yx', 'rad')) and (not m or (m.group(1) == m.group(2) == m.group(3) == cur and m.group(4) == flags[cur]))
                if have and form.endswith('SingOK2') and not m:
                    l = F2 % (cur, cur, cur, flags[cur])
                    nl += 1
                elif have and not form.endswith('SingOK2'):
                    l = SX % (cur, cur, cur, flags[cur])
                    ns += 1
                else:
                    keep += 1
        out.append(l)
    return '\n'.join(out), nl, ns, keep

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
        if 'NPSREF1L.' in t:
            continue
        m = re.search(r'^import PTMQ\.WDenseV2M?\n', t, re.M)
        if not m:
            continue
        t2, nl, ns, kk = conv(t)
        k += kk
        if nl + ns == 0:
            continue
        t2 = t2[:m.end()] + 'import NPSREF1L.TubeV1\n' + t2[m.end():]
        open(f + '_new', 'w').write(t2)
        if not os.path.exists(f + '_old'):
            os.replace(f, f + '_old')
        os.replace(f + '_new', f)
        ch += 1
        a += nl
        b += ns
    print('CONV_X files %d changed %d light %d sharp %d kept %d' % (nf, ch, a, b, k))

main()
