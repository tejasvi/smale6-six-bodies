#!/usr/bin/env python3

import os, re, sys
CH = {('false', 'false', 'false'): 'H', ('true', 'false', 'false'): '12', ('false', 'true', 'false'): '13', ('false', 'false', 'true'): '23', ('true', 'true', 'false'): '1213', ('true', 'false', 'true'): '1223',
      ('false', 'true', 'true'): '1323', ('true', 'true', 'true'): '121323'}
LIB = 'lib'
NAMES = {'lib/%s.olean' % l.strip() for l in open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'library_names.txt'))}

def code(c):

    w = abs(c).bit_length() + 1
    return w << 8 | 1 << 16 | (abs(c) << 1 | (c < 0)) << 26

def nums(t, nm):

    m = re.search(r'^noncomputable def %s : List Nat := \(MmDisc1\.PD\.unp (\d+) (\d+) \(nathex%% "([0-9a-f]+)"\)\)$' % re.escape(nm), t, re.M)
    if m:
        b, k, v = int(m.group(1)), int(m.group(2)), int(m.group(3), 16)
        return [(v >> (b * i)) & ((1 << b) - 1) for i in range(k)]
    m = re.search(r'^noncomputable def %s : List Nat := \[(.*)\]$' % re.escape(nm), t, re.M)
    return [int(a, 16) if a else int(b) for a, b in re.findall(r'nathex% "([0-9a-f]+)"|nat_lit (\d+)', m.group(1))] if m else None

def conv(t):

    if 'NPSREF1G' in t:
        return None
    m = re.search(r'^noncomputable def (\w+) : MmGrp\.GrpT := ⟨⟨(\w+), (\w+), (\w+)⟩, (\d+), (\d+), \((-?\d+), (-?\d+)\), (\w+), (\w+), (\w+),', t, re.M)
    if not m or t.count(': MmGrp.GrpT :=') != 1:
        return None
    g, a, b, c, s, k, t1, t2, cx, yx, rad = m.groups()
    k, t1, t2 = int(k), int(t1), int(t2)
    x = '%d_%s_%s' % (k, CH[a, b, c], s)
    if k not in (2, 3) or (LIB and not ('%s/NPSREF1G/T_%s.olean' % (LIB, x) in NAMES or os.path.exists('%s/NPSREF1G/T_%s.olean' % (LIB, x)))):
        return None
    X, Y = nums(t, cx), nums(t, yx)
    if not X or not Y or len(X) != 10 * k or len(Y) != 50 * k * k or max((v >> 16) & 1023 for v in Y) > 35 or max((v & 255) + ((v >> 8) & 255) for v in X + Y) > 126:
        return None
    th = re.search(r'^theorem %s_ok : MmGrp\.GrpOK[NGX] LAYh POSH6 \[PM1, PM2, PM3, PA, PB\] PINSH -?\S+ \S+ %s where$' % (g, g), t, re.M)
    if not th or t.count('  tube := by decide +kernel\n') != 1:
        return None
    lit = lambda v: '(nat_lit %d)' % v
    new = ('/-- the constant behind the pins, the shape of the data and the closed check of the tube (NPSREF1G.C_%s) -/\n' % x
           + 'noncomputable def %s_t : List Nat := [%s, %s, %s, %s]\n' % (g, lit(code(t1)), lit(code(t2)), lit(abs(t1) + abs(t2)), lit(0))
           + 'theorem %s_q : NPSREF1G.TauOK %s_t (%d, %d) := by decide +kernel\n' % (g, g, t1, t2)
           + 'theorem %s_w : NPSREF1G.wpreN %d %s %s %s = true := by decide +kernel\n' % (g, 5 * k, cx, yx, rad)
           + 'theorem %s_c : NPSREF1G.C_%s.fast %s %s %s (NPSREF1G.ap6 PINX %s_t) (NPSREF1G.ap6 PINXH %s_t) = true := by decide +kernel\n\n' % (g, x, cx, yx, rad, g, g))
    t = t[:th.start()] + new + t[th.start():]
    t = t.replace('  tube := by decide +kernel\n', '  tube := by kexact NPSREF1G.grp_%s PINX_ok PINXH_ok %s_q %s_w %s_c\n' % (x, g, g, g))
    i = t.index('import ')
    return t[:i] + 'import NPSREF1G.T_%s\n' % x + t[i:]

def main():
    fs = sys.argv[1:]; pend = '--pending' in fs; nf = ch = kp = 0
    for f in fs:
        if f == '--pending' or (pend and os.path.exists(f[:-5] + '.ok')):
            continue
        nf += 1; t = open(f).read(); n = conv(t)
        if n is None:
            kp += 'NPSREF1G' not in t; continue
        open(f + '_new', 'w').write(n)
        if not os.path.exists(f + '_old'):
            os.replace(f, f + '_old')
        os.replace(f + '_new', f); ch += 1
    print('CONV_W files %d changed %d kept %d' % (nf, ch, kp))

if __name__ == '__main__':
    main()
