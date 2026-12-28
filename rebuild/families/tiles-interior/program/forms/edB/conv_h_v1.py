#!/usr/bin/env python3

import os
import re
import sys

LIT = r'\((?:nathex% "[0-9a-f]+"|nat_lit \d+)\)'
OLD_OK = 'theorem PINXH_ok : PTMQ.pinChk PTMQ.E10 PTMQ.E10P 126 5 PINXH = true := by decide +kernel'
UMAX = 60

def val(t):
    m = re.match(r'\(nathex% "([0-9a-f]+)"\)', t)
    if m:
        return int(m.group(1), 16)
    return int(re.match(r'\(nat_lit (\d+)\)', t).group(1))

def hdr(t):
    v = val(t)
    return (v & 255) + ((v >> 8) & 255)

def cell(c):

    if '  ly0 := LAYh\n' not in c or '  ly1 := LAYh\n' not in c or OLD_OK not in c or 'theorem TILEH_ok : MmDisc1.B1.TileUOK D3PTM.NP2.CTF3 BOXH TILEH where' not in c:
        return None
    rep = []
    for nm in ('HSZ', 'HSB', 'HC'):
        m = re.search(r'noncomputable def %s : List \(Int × Int\) := PTM\.Pack\.pairs LAYh\.s POSH 1 \[(%s),\s*(%s)\]\n' % (nm, LIT, LIT), c)
        if not m or max(hdr(m.group(1)), hdr(m.group(2))) > 120:
            return None
        rep.append((m.group(0), 'noncomputable def %sx : List Nat := [%s,\n  %s]\nnoncomputable def %s : List (Int × Int) := PTM.Pack.pairs LAYh.s POSH 1 %sx\n' % (nm, m.group(1), m.group(2), nm, nm)))
    m = re.search(r'noncomputable def HY : List \(List \(Int × Int\)\) := PTM\.Pack\.rows LAYh\.s POSH 1 1 \[(%s),\s*(%s)\]\n' % (LIT, LIT), c)
    if not m or max(hdr(m.group(1)), hdr(m.group(2))) > 120:
        return None
    rep.append((m.group(0), 'noncomputable def HYx : List Nat := [%s, %s]\nnoncomputable def HY : List (List (Int × Int)) := PTM.Pack.rows LAYh.s POSH 1 1 HYx\n' % m.groups()))
    m = re.search(r'noncomputable def HPZ : PTM\.CM := ⟨PTM\.Pack\.comp LAYh\.s POSH (%s), PTM\.Pack\.comp LAYh\.s POSH (%s), (%s), (%s)⟩\n' % (LIT, LIT, LIT, LIT), c)
    if not m or max(hdr(m.group(1)), hdr(m.group(2))) > 126 or val(m.group(3)) >= 1 << 141:
        return None
    a, b, l, e = m.groups()
    rep.append((m.group(0), 'noncomputable def HPZx : List Nat := [%s, %s, %s, %s]\nnoncomputable def HPZ : PTM.CM := ⟨PTM.Pack.comp LAYh.s POSH (PTMQ.hd HPZx), PTM.Pack.comp LAYh.s POSH (PTMQ.hd (PTMQ.tl HPZx)), %s, %s⟩\n'
                % (a, b, l, e, l, e)))
    g = {}
    for k in ('m1c', 'm2c', 'hq', 'Tc', 'dT', 'r', 'thq', 'kl', 'tlq', 'kh'):
        m = re.search(r'^  %s := (.*)$' % k, c, re.M)
        if not m:
            return None
        g[k] = m.group(1)
    m = re.match(r'⟨((?:\(-?\d+\), ){8})(\d+)⟩$', g['r'])
    if not m:
        return None
    u = [int(x) for x in re.findall(r'-?\d+', m.group(1))]
    if abs(u[0]) + abs(u[1]) + int(m.group(2)) > UMAX << 30:
        return None
    m = re.search(r'noncomputable def HR : List Nat := \[(%s)\]\n' % LIT, c)
    if not m:
        return None
    ru = m.group(1)
    i = c.index('/-- pins and root tube of degree 10 over the cell')
    j = c.index('theorem PINX_ok')
    j = c.rindex('/--', 0, j)
    old = c[i:j]
    if '  kh := Or.inl rfl\n' in old:
        kh = 'Or.inl rfl'
    elif '  kh := Or.inr (by decide +kernel)\n' in old:
        kh = 'Or.inr (by decide +kernel)'
    else:
        return None
    new = ('/-- pins and root tube of degree 10 over the cell, inside the rough tube of the tile: one check on the dense layout (GBC146C1BT.RootQV1) -/\n'
           'theorem ROOTH_c : GBC146C1BT.RQ.rootQ PTMQ.E10 PTMQ.E10P %s %s %s (%s) (%s) %s HSZx HCx HYx HSBx %s HPZx PINXH = true := by decide +kernel\n'
           'theorem TILEH_ok : MmDisc1.B1.TileUOK D3PTM.NP2.CTF3 BOXH TILEH := by\n'
           '  kexact GBC146C1BT.RQ.tileH_ok (thq := %s) (kl := %s) (tlq := %s) (kh := %s) ROOTH_c (by decide) (by decide) (by decide +kernel) (%s)\n\n'
           % (g['m1c'], g['m2c'], g['hq'], g['Tc'].strip('()'), g['dT'].strip('()'), g['r'], ru, g['thq'], g['kl'], g['tlq'], g['kh'], kh))
    c = c[:i] + new + c[j:]
    for x, y in rep:
        if c.count(x) != 1:
            return None
        c = c.replace(x, y)
    return c.replace(OLD_OK, OLD_OK[:-len('by decide +kernel')] + 'GBC146C1BT.RQ.rootQ_pins ROOTH_c')

def main():
    fs = sys.argv[1:]
    pend = '--pending' in fs
    fs = [f for f in fs if f != '--pending']
    nf = nc = nk = ch = 0
    for f in fs:
        nf += 1
        if pend and os.path.exists(f[:-5] + '.ok'):
            continue
        t = open(f).read()
        if 'GBC146C1BT.RootQV1' in t:
            continue
        head, *cells = re.split(r'(?=^namespace MMU\.)', t, flags=re.M)
        out = []
        n = 0
        for c in cells:
            q = cell(c)
            n += q is not None
            nk += q is None
            out.append(c if q is None else q)
        nc += n
        if not n:
            continue
        m = re.search(r'^import PTMQ\.WDenseV2M?\n', head, re.M)
        if not m:
            nk += n
            nc -= n
            continue
        head = head[:m.end()] + 'import GBC146C1BT.RootQV1\n' + head[m.end():]
        open(f + '_new', 'w').write(head + ''.join(out))
        if not os.path.exists(f + '_old'):
            os.replace(f, f + '_old')
        os.replace(f + '_new', f)
        ch += 1
    print('CONV_H files %d changed %d cells %d kept %d' % (nf, ch, nc, nk))

main()
