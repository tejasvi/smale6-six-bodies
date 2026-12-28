#!/usr/bin/env python3
"""joined program of a chart: writes the module MODULE (light, imports only MixHoTM.V0Core)
with prog2, out2 and the map mp (old register -> new register), and with CHARTMODULE (name of the module that holds body and outB, also their namespace) the module MODULE_ok = the check cseOK, once per chart (light)"""
import re, sys
txt = open(sys.argv[1]).read(); N = int(sys.argv[2]); body = re.search(r'def body : List Ins := \[(.*?)\]\n', txt, re.S).group(1); out = [int(x) for x in re.search(r'def outB : List Nat := \[(.*?)\]', txt).group(1).split(',')]
P = []
for m in re.finditer(r'\.(\w+)((?: \(-?\d+\)| -?\d+)+)', body): P.append((m.group(1), [int(x) for x in re.findall(r'-?\d+', m.group(0))]))
rm = lambda r: (2 * N + 3 + r if r < N else r - N) if r < N + 3 else 3 * N + 3 + (r - (N + 3)); REG = {'add': 2, 'sub': 2, 'mul': 2, 'neg': 1, 'kmul': 1, 'pow': 1}
prog = [('var', [i]) for i in range(2 * N + 3)] + [('add', [3 + j, N + 3 + j]) for j in range(N)] + [(o, [rm(x) if k < REG.get(o, 0) else x for k, x in enumerate(a)]) for o, a in P]
new = []; idx = {}; mp = []
for o, a in prog:
    b = [mp[x] if k < REG.get(o, 0) else x for k, x in enumerate(a)]; key = (o, *b)
    if key not in idx: idx[key] = len(new); new.append((o, b))
    mp.append(idx[key])
o2 = [mp[rm(x)] for x in out]
# drop registers that no output needs
need = set(); st = list(o2)
while st:
    x = st.pop()
    if x in need: continue
    need.add(x); o, a = new[x]; st += a[:REG.get(o, 0)]
print('instructions', len(prog), '->', len(new), 'needed', len(need), 'mean distance', sum(i - 1 - x for i, (o, a) in enumerate(new) for x in a[:REG.get(o, 0)]) / max(1, sum(REG.get(o, 0) for o, _ in new)))
fm = lambda o, a: '.%s %s' % (o, ' '.join(str(x) if k < (REG.get(o, 0) or (1 if o == 'var' else 0)) or (o in ('pow',) and k == 1) or (o == 'cstD' and k == 2) else '(%d)' % x for k, x in enumerate(a)))
mod, ns = sys.argv[3], sys.argv[3]
open(sys.argv[4], 'w').write('import MixHoTM.V0Core\n\nset_option autoImplicit false\nset_option maxRecDepth 1000000\n\n/-! # %s: joined program of the chart (cse_v1.py, k40Edge3): %d instructions instead of %d -/\n\nnamespace %s\nopen MixHoTM.V0\n\nnoncomputable def prog2 : List Ins := [%s]\n\nnoncomputable def out2 : List Nat := %s\n\n/-- register map, 16 bits per entry -/\nnoncomputable def mp : Nat := 0x%x\n\nend %s\n' % (mod, len(new), len(prog), ns, ', '.join(fm(o, a) for o, a in new), o2, sum(x << (16 * i) for i, x in enumerate(mp)), ns))
if len(sys.argv) > 5:
    ch = sys.argv[5]; open(sys.argv[4][:-5] + '_ok.lean', 'w').write('import PKLF.FastV3\nimport %s\nimport %s\n\nset_option autoImplicit false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n\n/-! # %s_ok: the joined program belongs to the chart %s (once per chart) -/\n\nnamespace %s\nopen PKL PKL.Fast\n\ntheorem cse : cseOK (buildProg1 %d %s.body) (buildOut1 %d %s.outB) prog2 out2 mp = true := by decide +kernel\n\nend %s\n' % (ch, mod, mod, ch, ns, N, ch, N, ch, ns))
