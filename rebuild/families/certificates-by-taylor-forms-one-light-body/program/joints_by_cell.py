#!/usr/bin/env python3

import sys, re, os
used = {}
for l in open(sys.argv[1]):
    if l.startswith('#') or not l.strip(): continue
    f = l.rstrip('\n').split('\t'); used[f[0]] = [x for x in (f[1].split(',') if len(f) > 1 and f[1] else [])]
HT = {}
for l in open(sys.argv[2]):
    if l.startswith('#') or not l.strip(): continue
    f = l.rstrip('\n').split('\t'); HT[f[0]] = (f[1].split(','), f[2].split(','))
out = sys.argv[3]; os.makedirs(out, exist_ok=True)
vv = lambda a: '![' + ', '.join(a) + ']'
for src in sys.argv[4:]:
    S = os.path.basename(src)[:-5]
    L = open(src).read().split('\n'); o = []; i = 0; names = {}
    while i < len(L):
        l = L[i]
        m = re.match(r'/-- hole boxes meeting the cell \(in the order of the table\): (.*) -/$', l)
        if m:
            old = m.group(1).split(); dl = L[i + 1]; du = L[i + 2]
            g = re.match(r'def L_g(\d+) ', dl).group(1)
            th = next(x for x in L[i + 3:i + 8] if x.startswith(f'theorem g{g}_'))
            cell = re.match(rf'theorem g{g}_(\d+_\d+_\d+)_', th).group(1)
            new = used[cell]; names[g] = (old, new)
            o += [f'/-- holes of the cell\'s own trees (all classes, table v5 order): ' + ' '.join(new) + ' -/',
                  f'def L_g{g} : Fin {len(new)} → Fin 3 → ℤ := ![' + ', '.join(vv(HT[n][0]) for n in new) + ']',
                  f'def U_g{g} : Fin {len(new)} → Fin 3 → ℤ := ![' + ', '.join(vv(HT[n][1]) for n in new) + ']']
            i += 3; continue
        m = re.match(r'theorem g(\d+)_', l)
        if m and i + 1 < len(L) and m.group(1) in names:
            g = m.group(1); old, new = names[g]
            def rp(mm):
                ix = int(mm.group(1)); n = old[ix]
                if n not in new: raise SystemExit(f'{S} g{g}: hole {n} used by a leaf but not in the used set')
                return f'U0WS.TL.HL.hole_h L_g{g} U_g{g} ⟨{new.index(n)}, by decide⟩'
            o.append(l); o.append(re.sub(rf'U0WS\.TL\.HL\.hole_h L_g{g} U_g{g} ⟨(\d+), by decide⟩', rp, L[i + 1])); i += 2; continue
        o.append(l.replace(f'U0LN.C.{S}', f'U0LN.CU.{S}')); i += 1
    open(f'{out}/{S}.lean', 'w').write('\n'.join(o))
    print('CU', S, 'groups', len(names))
