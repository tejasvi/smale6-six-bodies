#!/usr/bin/env python3
"""inclusion.py MODULE TABLE OUT KIT WORK: one inclusion file GKM.<group>.Q<i>: the old certificate c<i> and the finer certificates s<j> on the parts of its box, with the theorem r<i>: every double solution of the old one is one of a finer one.
TABLE: lines  c TAB i TAB certmaker line   and   s TAB j TAB certmaker line."""
import sys, os, json, subprocess
M, TAB, OUT, KIT, WK = sys.argv[1:6]; _, G, Q = M.split('.'); B = G.rsplit('_', 1)[0]; os.makedirs(WK, exist_ok=True); rows = [l.rstrip('\n').split('\t', 2) for l in open(TAB)]
r = subprocess.run([KIT + '/certmaker', 'makeY', KIT + '/systems'], input='\n'.join(x[2] for x in rows) + '\n', capture_output=True, text=True); C = [json.loads(l) for l in r.stdout.splitlines()]
if len(C) != len(rows): sys.exit('%s: a certificate cannot be made: %s' % (M, r.stderr[-200:]))
old = [(int(x[1]), c) for x, c in zip(rows, C) if x[0] == 'c']; fine = [(int(x[1]), c) for x, c in zip(rows, C) if x[0] == 's']; assert len(old) == 1 and old[0][0] == int(Q[1:]); i, c = old[0]
low = [sorted(set(f['pc'][t] - f['h'][t] for _, f in fine)) for t in range(3)]          # the grid of the parts
for _, f in fine: f['par'] = [i] + [low[t].index(f['pc'][t] - f['h'][t]) for t in range(3)]
def pack(d, L, forms):
    os.makedirs(d, exist_ok=True); D = dict(L); n = max(D) + 1; open('%s/%s.group.jsonl' % (d, B), 'w').write('{"t": "group"}\n' + ''.join(json.dumps(dict(t='cert', **{k: v for k, v in D[k_].items() if k != 't'})) + '\n' if k_ in D else '{"t": "cert"}\n' for k_ in range(n))); open('%s/%s.forms' % (d, B), 'w').write((forms + '\n') * n)
pack(WK + '/p', old, c['form']); pack(WK + '/f', fine, c['form'])
r = subprocess.run([sys.executable, KIT + ('/gen_ref_k80.py' if c['S'] == 80 else '/gen_ref_v3.py'), WK + '/p', WK + '/f', B, G, WK + '/src'], capture_output=True, text=True, env=dict(os.environ, HEAD='(ssgc2esc1b, grp/py/gen_ref_v3.py, 2026-12-24; input 3, hD)')); f = 'GKM/%s/%s.lean' % (G, Q)
if not os.path.exists(WK + '/src/' + f): sys.exit('%s: not printed: %s' % (M, (r.stdout + r.stderr)[-300:]))
os.makedirs('%s/GKM/%s' % (OUT, G), exist_ok=True); t = open(WK + '/src/' + f).read(); z = '%s/GKM/%s/.%s.part%d' % (OUT, G, f.split('/')[-1], os.getpid())
with open(z, 'w') as o_: o_.write(t)
os.replace(z, '%s/%s' % (OUT, f))          # one step, so that nobody reads half a file
