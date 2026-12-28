import os, re, sys

LIT = r'(\(nat_lit \d+\)|\d+)'
FL = r'⟨(\w+), (\w+), (\w+)⟩'
DEF = re.compile(r'^noncomputable def (W\w+) : MmDisc1\.B1\.SingT := ⟨' + FL + r', (\w+), (\w+), \w+, (.+), (.+), .+⟩$')
THG = re.compile(r'^theorem (W\w+)_ok : MmMid2\.SingOKG(5?) LAYh POSH6 \[PM1, PM2, PM3, PA, PB\] PINSH \S+ \S+ ' + LIT + ' ' + LIT + r' (W\w+) (W\w+)_cx \w+ where$')
TREE = re.compile(r'^(theorem (W\w+)_t : MmDisc1\.KS\.okT \(fun P d => MmMid2\.leafP LAY6 (' + FL + r') \(MmDisc1\.PD\.finsP LAY6 (W\w+)_cen (W\w+)_rad\) \[PM1, PM2, PM3, PA, PB\] (\S+) (\S+) P d\) (.*) MmDisc1\.KS\.top = true := )GBC146C1BT\.LF\.tree_ok \(by decide \+kernel\)$')
KILL = {'5': '  kill := Or.inl (Or.inr (Or.inl (Or.inl (by decide +kernel))))', '': '  kill := Or.inr (Or.inl (Or.inl (by decide +kernel)))'}
NZ = '  nz := by decide +kernel'

def num(s):
    m = re.fullmatch(r'\(nat_lit (\d+)\)|(\d+)', s)
    return int(m.group(1) or m.group(2)) if m else None

def conv(t):
    L = t.split('\n'); cl = {}; out = []; n = [0, 0, 0, 0]; i = 0
    while i < len(L):
        l = L[i]
        if l.startswith('namespace '):
            cl = {}
        m = DEF.match(l)
        if m and m.group(5) == m.group(1) + '_cen' and m.group(6) == m.group(1) + '_rad':
            cl[m.group(1)] = (m.group(2), m.group(3), m.group(4), num(m.group(8)))
        m = TREE.match(l)
        if m and m.group(2) == m.group(7) == m.group(8):
            w = m.group(2)
            l = m.group(1) + 'by kexact GBC146C1BT.FS.tree_fc (cx := %s_cx) (rad := %s_rad) (px := PINX) (Tc := %s) (dT := %s) (t := %s) (P := MmDisc1.KS.top) %s (by decide +kernel)' % (w, w, m.group(9), m.group(10), m.group(11), m.group(3))
            n[3] += 1
        m = THG.match(l)
        if m and m.group(1) == m.group(5) == m.group(6) and m.group(1) in cl:
            j = i + 1
            while j < len(L) and L[j].startswith('  '):
                j += 1
            blk = L[i + 1:j]; w = m.group(1); a, b, c, kd = cl[w]; p = '⟨%s, %s, %s⟩' % (a, b, c); kl, kh = m.group(3), m.group(4); K = KILL[m.group(2)]
            d = '(cx := %s_cx) (rad := %s_rad)' % (w, w)
            zfc = 'by kexact GBC146C1BT.FS.nz_fc %s %s (by decide +kernel)' % (d, p)
            if blk.count(K) == 1 and kd is not None:
                kfc = 'by kexact GBC146C1BT.FS.kill_fc %s (px := PINX) (kl := %s) (kh := %s) (kd := (nat_lit %d)) %s (by decide +kernel)' % (d, kl, kh, kd, p)
                if kd in (1, 2, 3) and blk.count(NZ) == 1:
                    s1 = 'MmDisc1.PD.killC PTMF3Leaf.LAY6 %s %s %s %s_cen %s_rad [PM1, PM2, PM3, PA, PB] %s %s (nat_lit %d) = true' % (a, b, c, w, w, kl, kh, kd)
                    s2 = '((MmDisc1.PD.nzL %s %s %s).all fun k => PTM.loOk PTMF3Leaf.LAY6 ((MmDisc1.PD.finsP PTMF3Leaf.LAY6 %s_cen %s_rad).getD k PTM.zero) 1) = true' % (a, b, c, w, w)
                    out.append('theorem %s_k : %s ∧ %s := by' % (w, s1, s2))
                    out.append('  first | kexact GBC146C1BT.KQ.kchk_both %s (kl := %s) (kh := %s) (kd := (nat_lit %d)) %s PINX_ok (by decide +kernel) | exact ⟨%s, %s⟩' % (d, kl, kh, kd, p, kfc, zfc))
                    blk[blk.index(NZ)] = '  nz := by kexact %s_k.2' % w
                    blk[blk.index(K)] = K.replace('by decide +kernel', 'by kexact %s_k.1' % w); n[0] += 1
                else:
                    blk[blk.index(K)] = K.replace('by decide +kernel', kfc); n[1] += 1
            if blk.count(NZ) == 1:
                blk[blk.index(NZ)] = '  nz := ' + zfc; n[2] += 1
            out.append(l); out.extend(blk); i = j
            continue
        out.append(l); i += 1
    return '\n'.join(out), n

def main():
    fs = sys.argv[1:]; pend = '--pending' in fs; fs = [f for f in fs if f != '--pending']; nf = ch = 0; c = [0, 0, 0, 0]
    for f in fs:
        nf += 1
        if pend and os.path.exists(f[:-5] + '.ok'):
            continue
        t = open(f).read()
        if 'GBC146C1BT.KQ.' in t or 'GBC146C1BT.FS.' in t or not re.search(r'^import PTMQ\.WDenseV2M?$', t, re.M):
            continue
        t2, n = conv(t)
        if not sum(n):
            continue
        t2 = ('import GBC146C1BT.KillQV1\n' if n[0] else '') + 'import GBC146C1BT.FSV1\n' + t2
        if not os.path.exists(f + '_old'):
            open(f + '_old.part', 'w').write(t); os.replace(f + '_old.part', f + '_old')
        open(f + '.part', 'w').write(t2); os.replace(f + '.part', f); ch += 1; c = [x + y for x, y in zip(c, n)]
    print('CONVK files %d changed %d, classes %d closed, %d other sign tests, %d nz, %d trees' % ((nf, ch) + tuple(c)))

main()
