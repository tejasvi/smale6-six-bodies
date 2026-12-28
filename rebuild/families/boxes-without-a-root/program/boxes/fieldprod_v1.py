import sys, os, time, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fieldy_v1 as FY, frgen_v1 as G
try: import httree_v2 as HT
except ImportError: HT = None
from fieldy_v1 import *
import pole_gen_v1 as PG
A = sys.argv + [None] * 9; rows = [l.rstrip('\n').split('\t') for l in open(A[1])]; rows = [r for r in rows if r[0] != 'field']; i = int(A[2]); src = A[3]; lim = int(A[4] or 1500000); rmax = float(A[5] or .03); fs = eval(A[6] or '[1.0,1.25,1.5]'); xs = eval(A[7] or '[3.5]')
if i >= len(rows): sys.exit(0)
p = rows[i]; name = p[0]; t0 = time.time(); FY.STOPT[0] = t0 + float(os.environ.get('TL', '900'))
for q in ('S0EYR', 'CSFRB', 'tab'): os.makedirs(src + '/' + q, exist_ok=True)
b, R = field_root(p); out = []
def say(st): print('\t'.join([st, name, 'parts %d' % len(out), 'products %d' % sum(o[2][0] for o in out), 'light %d' % sum(o[2][1]['Lc'] + o[2][1]['Nc'] for o in out), '%.0f s' % (time.time() - t0)]), flush=True)
if len(R) != 1: print('ROOTS\t%s\t%d' % (name, len(R))); sys.exit(0)
try: solve_box(b, R[0][0], lim, rmax, fs, xs, 0, out, (.12, 1.0, 300))
except TimeoutError: say('TIME'); sys.exit(0)
except Exception as e: say('FAIL %s' % str(e)[:160]); sys.exit(0)
bs = []
for k, (bx, u, best) in enumerate(out): m = '%s_p%d' % (name, k); bs.append(dict(mod='S0EYR.' + m, thm='S0EYR.%s.ex' % m, bx=tuple(bx), u=tuple(u), conv='ex_of_joint', row=name))
f = dict(name=name, root=p[3], pins=tuple(F(v) for v in p[5:11]), d2=tuple(F(v) for v in p[11:14]), d3=tuple(F(v) for v in p[14:17]))
try: t = HT.tree(G.pinB(f['pins']), bs, G.disc_in(f['d2']), G.disc_in(f['d3'])) if HT else G.build(f, bs)
except G.Stuck as x: say('STUCK %s %s' % (x.args[0][0], ' '.join('%.6f' % (v / P40) for v in x.args[0][1]))); sys.exit(0)
used = {q['mod'] for q, _ in G.leaves(t)}
for (bx, u, best), q in zip(out, bs):
    if q['mod'] in used: s, c = (PG.emitP(q['mod'], best[1]), 0) if 'l0' in best[1] and 'B' in best[1] else emitY(q['mod'], best[1]); open('%s/%s.lean' % (src, q['mod'].replace('.', '/')), 'w').write(s)
s = G.emit(f, t); j = s.index('set_option maxHeartbeats 0'); s = s[:j] + 'set_option Elab.async false\n' + s[j:]; open('%s/CSFRB/%s.lean' % (src, name), 'w').write(s)
with open('%s/tab/%s.jsonl' % (src, name), 'w') as w:
    for (bx, u, best), q in zip(out, bs): w.write(json.dumps(dict(q, cost=best[0], used=q['mod'] in used)) + '\n')
say('OK')
