#!/usr/bin/env python3

import os, re, sys
LIB = [x for x in os.environ.get('NPSD_LIB', '').split(':') if x]
SKIP = set(x for x in os.environ.get('NPSD_SKIP', '').split(',') if x)
CH = {'false, false, false': 'H', 'true, false, false': '12', 'false, true, false': '13', 'false, false, true': '23', 'true, true, false': '1213', 'true, false, true': '1223', 'false, true, true': '1323', 'true, true, true': '121323'}
Q = r'\((?:nathex% "[0-9a-f]+"|nat_lit \d+)\)'
NUM = re.compile(r'\((?:nathex% "([0-9a-f]+)"|nat_lit (\d+))\)')
GRP = re.compile(r'((?:/--[^\n]*-/\n)?)noncomputable def (\w+) : MmGrp\.GrpT := ⟨PTM\.T4\.P0, (\d+), (\d+), (\(\(Int\.\w+ \(nat_lit \d+\)\), \(Int\.\w+ \(nat_lit \d+\)\)\)), \[([^\[\]]*)\], \[([^\[\]]*)\], \[([^\[\]]*)\], ')
TH = re.compile(r'^theorem (\w+)_ok : (MmDisc1\.B1\.SingOK4|MmDisc1\.B1\.PairOK5|MmApx\.GN\.GrpOK[JI5S]) \[PM1, PM2, PM3, PA, PB\] PINSH [^\n]* where\n(?:  [^\n]*\n)+?  tube := by decide \+kernel\n', re.M)
Z = re.compile(r'Int\.(ofNat|negSucc) \(nat_lit (\d+)\)')
nums = lambda s: [int(a, 16) if a else int(b) for a, b in NUM.findall(s)]
wid = lambda vs: max((v & 255) + ((v >> 8) & 255) for v in vs)
there = lambda m: not LIB or any(os.path.exists('%s/%s.olean' % (d, m.replace('.', '/'))) for d in LIB)

def code(c):

    return (abs(c).bit_length() + 1) << 8 | 1 << 16 | (abs(c) << 1 | (c < 0)) << 26

def pins(f, ns, t):

    m = re.fullmatch(r'MMA\.(\w+)\.(n\d+)', ns)
    if not m:
        return None
    src = [t[a.start():(lambda e: e if e > 0 else len(t))(t.find('\nend %s\n' % ns, a.start()))] for a in re.finditer(r'^namespace %s$' % re.escape(ns), t, re.M)]
    p = os.path.join(os.path.dirname(f), 'MMA_%s_%s_P.lean' % m.groups())
    if os.path.exists(p):
        src.append(open(p).read())
    for u in src:
        o = []
        for la, ns_ in (('LAY6\\.s POS6', ('PM1', 'PM2', 'PM3', 'PA', 'PB')), ('LAYh\\.s POSH', ('HM1', 'HM2', 'HM3', 'HPA', 'HPB'))):
            l = []
            for n in ns_:
                d = re.findall(r'^noncomputable def %s : PTM\.CM := ⟨PTM\.Pack\.comp %s (%s), PTM\.Pack\.comp %s (%s), (%s), (%s)⟩$' % (n, la, Q, la, Q, Q, Q), u, re.M)
                if len(d) == 1 and wid(nums(d[0][0] + d[0][1])) <= 126:
                    l += d[0]
            o.append(l)
        if len(o[0]) == 20 and len(o[1]) == 20:
            return ['[%s]' % ', '.join(l) for l in o]
    return None

def lst(t, n, end):

    i = t.rfind('noncomputable def %s : List Nat := [' % n, 0, end)
    if i < 0:
        return None
    return nums(t[i:t.index(']\n', i)])

def named(t):

    def f(m):
        doc, g, s, k, tau, cx, yx, rad = m.groups()
        return ('noncomputable def %s_cx : List Nat := [%s]\nnoncomputable def %s_yx : List Nat := [%s]\nnoncomputable def %s_rad : List Nat := [%s]\n\n%snoncomputable def %s : MmGrp.GrpT := ⟨PTM.T4.P0, %s, %s, %s, %s_cx, %s_yx, %s_rad, '
                % (g, cx, g, yx, g, rad, doc, g, s, k, tau, g, g, g))
    return GRP.sub(f, t)

def conv(f, t0):

    t = named(t0)
    suf = re.sub(r'^MMA_[A-Za-z0-9]+_', '', os.path.basename(f)[:-5])
    out, pos, mods, n, kept, have, nsp = [], 0, set(), {'S': 0, 'P': 0, 'G': 0}, 0, {}, [(m.start(), m.group(1)) for m in re.finditer(r'^namespace (\S+)$', t, re.M)]
    for th in TH.finditer(t):
        g, st = th.group(1), th.group(2); i = th.start()
        ns = [b for a, b in nsp if a < i]
        X, Y, R = (lst(t, g + e, i) for e in ('_cx', '_yx', '_rad'))
        N = 5
        if st.endswith('SingOK4'):
            d = re.findall(r'^noncomputable def %s : MmDisc1\.B1\.SingT := ⟨⟨(\w+, \w+, \w+)⟩, %s_cen, %s_rad, %s_Y, ' % (g, g, g, g), t[:i], re.M); kd, mod = 'S', 'NPSREF1D.SingV1'
        elif st.endswith('PairOK5'):
            d = re.findall(r'^noncomputable def %s : MmDisc1\.B1\.PairT := ⟨⟨(\w+, \w+, \w+)⟩, (\d+), %s_cen, %s_rad, %s_Y, ' % (g, g, g, g), t[:i], re.M); N = 10; kd = 'P'; x = '%s_%s' % (CH.get(d[-1][0]), d[-1][1]) if d else ''; mod = 'PTMQ.PT_' + x
        else:
            d = re.findall(r'^noncomputable def %s : MmGrp\.GrpT := ⟨PTM\.T4\.P0, (\d+), (\d+), (\(\(Int\.\w+ \(nat_lit \d+\)\), \(Int\.\w+ \(nat_lit \d+\)\)\)), %s_cx, %s_yx, %s_rad, ' % (g, g, g, g), t[:i], re.M); kd = 'G'; N = 5 * int(d[-1][1]) if d else 0; x = '%s_H_%s' % (d[-1][1], d[-1][0]) if d else ''; mod = 'NPSREF1D.T_' + x
        ok = ns and d and X and Y and R and len(X) == 2 * N and len(Y) == 2 * N * N and len(R) == N and max((v >> 16) & 1023 for v in Y) <= 35 and wid(X + Y) <= 126 and there(mod)
        if ok and (ns[-1], g) not in SKIP and ns[-1] not in have:
            have[ns[-1]] = pins(f, ns[-1], t); new = have[ns[-1]]
        else:
            new = None
        if not ok or (ns[-1], g) in SKIP or not have.get(ns[-1]):
            kept += 1; continue
        p = 'NPSD_' + suf; o = [t[pos:i]]
        if new:
            o.append('/-- the packed pins of the cell in both layouts (the numbers of PM1 .. PB and HM1 .. HPB) -/\nnoncomputable def %s_px : List Nat := %s\nnoncomputable def %s_ph : List Nat := %s\n' % (p, new[0], p, new[1])
                     + 'theorem %s_pxo : PTMQ.pinChk PTMQ.E6 PTMQ.E6P 126 5 %s_px = true := by decide +kernel\ntheorem %s_pho : PTMQ.pinChk PTMQ.E10 PTMQ.E10P 126 5 %s_ph = true := by decide +kernel\n\n' % (p, p, p, p))
        if kd == 'S':
            o.append('theorem %s_c : PTMQ.wchkS %s %s_cx %s_yx %s_rad %s_px %s_ph = true := by decide +kernel\n' % (g, d[-1].replace(',', ''), g, g, g, p, p)); tb = 'NPSREF1D.S_tube4 ⟨%s⟩ %s_pxo %s_pho %s_c' % (d[-1], p, p, g)
        elif kd == 'P':
            o.append('theorem %s_w : PTMQ.wpre %s_cx %s_yx %s_rad = true := by decide +kernel\ntheorem %s_c : PTMQ.WP.C_%s.fast %s_cx %s_yx %s_rad %s_px %s_ph = true := by decide +kernel\n' % (g, g, g, g, g, x, g, g, g, p, p)); tb = 'PTMQ.pair_%s %s_pxo %s_pho %s_w %s_c' % (x, p, p, g, g)
        else:
            t1, t2 = [int(b) if a == 'ofNat' else -int(b) - 1 for a, b in Z.findall(d[-1][2])]
            o.append('noncomputable def %s_t : List Nat := [(nat_lit %d), (nat_lit %d), (nat_lit %d), (nat_lit 0)]\ntheorem %s_q : NPSREF1D.TauOK %s_t %s := by decide +kernel\ntheorem %s_w : NPSREF1G.wpreN %d %s_cx %s_yx %s_rad = true := by decide +kernel\n' % (g, code(t1), code(t2), abs(t1) + abs(t2), g, g, d[-1][2], g, N, g, g, g)
                     + 'theorem %s_c : NPSREF1G.C_%s.fast %s_cx %s_yx %s_rad (NPSREF1G.ap6 %s_px %s_t) (NPSREF1G.ap6 %s_ph %s_t) = true := by decide +kernel\n' % (g, x, g, g, g, p, g, p, g)); tb = 'NPSREF1D.grp_%s %s_pxo %s_pho %s_q %s_w %s_c' % (x, p, p, g, g, g)
        o.append(th.group(0)[:-len('  tube := by decide +kernel\n')] + '  tube := by kexact %s\n' % tb)
        out += o; pos = th.end(); mods.add(mod); n[kd] += 1
    if not mods:
        return None, n, kept
    t = ''.join(out) + t[pos:]; i = t.index('import ')
    return t[:i] + ''.join('import %s\n' % x for x in sorted(mods)) + t[i:], n, kept

def busy(f):
    b = f[:-5]
    if os.path.exists(b + '.ok') or os.path.exists(b + '.skip'):
        return True
    if not os.path.exists(b + '.out'):
        return False
    return not os.path.exists(b + '.time') or os.path.getmtime(b + '.time') < os.path.getmtime(b + '.out')

def main():
    fs = sys.argv[1:]; pend = '--pending' in fs; nf = ch = kp = 0; N = {'S': 0, 'P': 0, 'G': 0}
    for f in fs:
        if f == '--pending' or (pend and busy(f)):
            continue
        t = open(f).read()
        if 'tube := by decide +kernel' not in t or 'NPSREF1D' in t or 'NPSD_' in t:
            continue
        nf += 1; n, c, k = conv(f, t); kp += k
        if n is None:
            continue
        open(f + '_new', 'w').write(n); os.replace(f, f + '_old'); os.replace(f + '_new', f); ch += 1
        for a in N:
            N[a] += c[a]
    print('CONV_DISC files %d changed %d classes %d pairs %d groups %d kept %d' % (nf, ch, N['S'], N['P'], N['G'], kp))

if __name__ == '__main__':
    main()
