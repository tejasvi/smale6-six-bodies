#!/usr/bin/env python3
"""tail_step.py: another last step for a pair without parts. The print program ends with a0 (the polynomials of degree 4 enclose the tube of the certificate) and kp0. Where the printed radii are a little
smaller than the sum of the terms that were cut off, a0 is replaced: polynomials of degree 6 (p6) enclose the tube, and on every piece of a small tree of halves of the box the terms of degree 5 and 6 are bounded there
(HCL5.tailB, HCL5.sok6_tail). add(text, tail) makes the new text out of the printed one; read(text) reads the data back out of a finished text.
tail = {"p6": 11 x [84 real parts, 84 imaginary parts, radius, radius], "tree": ["L", lo, hi] or [axis, cut, tree, tree], "names": "ab" or "09" (names of the pieces), "at": "a0" or "kp0" (where the new lines stand)}"""
import re
SC = 1 << 80; S64 = 1 << 64; I = lambda x: str(x) if x >= 0 else '(%d)' % x; li = lambda v: '[%s]' % ', '.join(map(I, v)); b3 = lambda v: '(HCLK.b3 %s)' % ' '.join(map(I, v))
def leaves(t): return [t[1:]] if t[0] == 'L' else leaves(t[2]) + leaves(t[3])
def half(pc, h, lo, hi):          # own coordinates of a piece
    o = [[], [], [], []]
    for t in range(3):
        a, b = pc[t] * SC + h[t] * lo[t], pc[t] * SC + h[t] * hi[t]; m = (a + b + SC) // (2 * SC); y = max(-((a - m * SC) // SC), -((m * SC - b) // SC), 1)
        for L, x in zip(o, (m, y, (2 * S64 * (m - pc[t]) + h[t]) // (2 * h[t]), (2 * S64 * y + h[t]) // (2 * h[t]))): L.append(x)
    return o
def expr(s, i):          # one argument: a word or a bracket
    while s[i] == ' ': i += 1
    if s[i] != '(': j = s.index(' ', i); return s[i:j], j
    d, j = 0, i
    while True:
        d += {'(': 1, ')': -1}.get(s[j], 0); j += 1
        if d == 0: return s[i:j], j
def add(s, tail, pc, h):
    a = re.search(r'^theorem a0 : polP (\S+) (\S+) (\S+) (\S+)_pc \S+ \S+ \S+ \S+ p0 = true := by decide \+kernel\n', s, re.M); k = re.search(r'^theorem kp0 .*?:=\n  HCLK\.inKW_sok hEq (\S+) \S+ \S+ \S+ (\S+) \(by decide\) rfl rfl a0 \(C := ', s, re.M | re.S); kr, km, kc, c = a.groups(); X, kl = k.groups()
    i = k.end() - 6; C, i = expr(s, i); L, i = expr(s, i); GS, i = expr(s, i); GN, i = expr(s, i); rest = s[i:]; full = ' '.join(['(-%d)' % SC] * 3 + [str(SC)] * 3); C0, L0 = C[6:-1], L[6:-1]; LV = leaves(tail['tree']); nm = 'ab' if tail['names'] == 'ab' else [str(z) for z in range(len(LV))]; T = []; q = []
    T.append('noncomputable def p6 : List KL2.CP := [%s]' % ',\n  '.join('⟨[%s], [%s], %d, %d⟩' % (', '.join(map(I, x)), ', '.join(map(I, y)), ra, rb) for x, y, ra, rb in tail['p6']))
    T.append('theorem l84 : HCLK.len84 p6 = true := by decide +kernel'); T.append('theorem a6 : HCLK.polP6 %s %s %s %s_pc %s_h %s_rR %s_rI %s_X p6 = true := by decide +kernel' % (kr, km, kc, c, c, c, c, c))
    for z, (lo, hi) in zip(nm, LV):
        m2, y2, cc, ww = half(pc, h, lo, hi); T += ['noncomputable def %s%s : List ℤ := %s' % (x, z, li(y)) for x, y in (('mx', m2), ('hx', y2), ('cx', cc), ('wx', ww))]; bt = ['(HCLK.boxT %s_pc %s_h mx%s hx%s cx%s wx%s 2 %s %s %d)' % (c, c, z, z, z, z, b3(lo), b3(hi), t) for t in range(3)]
        T.append('theorem bxx%s : RT0A.P384.andB %s (RT0A.P384.andB %s %s) = true := by decide +kernel' % (z, *bt)); T.append('theorem tl%s : HCL5.tailB %s cx%s wx%s 2 p6 p0 = true := by decide +kernel' % (z, km, z, z)); q.append('(HCL5.sok6_tail %s rfl l84 (c := cx%s) (w := wx%s) (pc2 := mx%s) (hh2 := hx%s) rfl bxx%s tl%s %%s)' % (kl, z, z, z, z, z, z))
    for sd, b, G in (('S', 'true', GS), ('N', 'false', GN)): T.append('theorem tr%s : HCLK.SO6 %s %s %s_pc %s_h p0 %s %s %s :=\n  %s' % (sd, X, b, c, c, C0, L0, full, G))
    ky = {(tuple(lo), tuple(hi)): z for z, (lo, hi) in enumerate(LV)}; ex = lambda t, sd: q[ky[(tuple(t[1]), tuple(t[2]))]] % ('tr' + sd) if t[0] == 'L' else '(HCLK.sok6_c%d %s %s %s)' % (t[0], I(t[1]), ex(t[2], sd), ex(t[3], sd))
    kp = s[k.start():k.end()].split(':=\n')[0] + ':=\n  HCLK.inKW_sok6 hEq %s %s %s %s %s (by decide) rfl rfl a6 %s %s %s %s T' % (X, kr, km, kc, kl, C, L, ex(tail['tree'], 'S'), ex(tail['tree'], 'N')) + rest[2:]; new = '\n'.join(T) + '\n'
    s = s[:a.start()] + new + s[a.end():k.start()] + kp if tail['at'] == 'a0' else s[:a.start()] + s[a.end():k.start()] + new + kp; j = s.index('import '); return s[:j] + 'import HCL5.TailV1\n' + s[j:]
def read(s):
    ints = lambda x: [int(v) for v in re.findall(r'-?\d+', x)]; m = re.search(r'^noncomputable def p6 : List KL2\.CP := \[(.*?)\]\n', s, re.M | re.S); p6 = [[ints(x), ints(y), int(u), int(v)] for x, y, u, v in re.findall(r'⟨\[(.*?)\], \[(.*?)\], (\d+), (\d+)⟩', m[1], re.S)]; B = {}
    for b in re.finditer(r'^theorem bxx(\w+) : RT0A\.P384\.andB \(HCLK\.boxT \S+ \S+ mx\w+ hx\w+ cx\w+ wx\w+ 2 \(HCLK\.b3 (.*?)\) \(HCLK\.b3 (.*?)\) 0\)', s, re.M): B[b[1]] = (ints(b[2]), ints(b[3]))
    k = s.index('HCLK.inKW_sok6 hEq '); i = s.index(' a6 ', k) + 3; C, i = expr(s, i); L, i = expr(s, i); E, i = expr(s, i)
    def tree(e):
        q = re.match(r'\(HCLK\.sok6_c(\d) (\(-\d+\)|\d+) ', e)
        if q: l, i = expr(e, q.end()); r, i = expr(e, i); return [int(q[1]), ints(q[2])[0], tree(l), tree(r)]
        lo, hi = B[re.search(r'bxx(\w+)', e)[1]]; return ['L', lo, hi]
    last = s.rfind('\ntheorem ', 0, s.index('\ntheorem kp0 ')) + 1; return dict(p6=p6, tree=tree(E), names='ab' if 'a' in B else '09', at='kp0' if s.startswith('theorem trN ', last) else 'a0')
