import sys, os, time, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fieldt_v1 import *
import fieldt_v1 as FT, frgen_v1 as G, pole_gen_v1 as PG
from fieldy_v1 import coef
try: import httree_v2 as HT
except ImportError: HT = None
A = sys.argv + [None] * 9; rows = [l.rstrip('\n').split('\t') for l in open(A[1])]; rows = [r for r in rows if r[0] != 'field']; i = int(A[2]); src = A[3]; CAP = int(A[4] or 2400000); FS = eval(A[5] or '[1.45]'); XS = eval(A[6] or '[3]')
if i >= len(rows): sys.exit(0)
p = rows[i]; name = p[0]; T0 = time.time(); TL = float(os.environ.get('TL', '900')); GAIN = float(os.environ.get('GAIN', '.93')); MINC = int(os.environ.get('MINC', '120000'))
for q in ('S0EYR', 'CSFRB', 'tab'): os.makedirs(src + '/' + q, exist_ok=True)
b, R = field_root(p); out = []; NC = [0]
def say(st): print('\t'.join([st, name, 'parts %d' % len(out), 'products %d' % sum(o[2][0] for o in out), 'light %d' % sum(o[2][1].get('Lc', 0) + o[2][1].get('Nc', 0) for o in out), 'cells tried %d' % NC[0], '%.0f s' % (time.time() - T0)]), flush=True)
if len(R) != 1: print('ROOTS\t%s\t%d' % (name, len(R))); sys.exit(0)
def pole_near(b, u0):
    s, a, t = [float(b[2 * j] + b[2 * j + 1]) / 2 for j in range(3)]; q = coef(s, a, t); u3 = -(q[5] * q[3] * u0 + 2 * q[7] * q[3]) / (q[6] * q[4]); return abs(u3 * u3 - 1)
def cost_box(b, u0, cap):
    if time.time() - T0 > TL: raise TimeoutError
    NC[0] += 1; bx = tuple(g(v) for v, g in zip(b, (fl, ce, fl, ce, fl, ce))); nr = pole_near(b, u0)
    if nr < .12:
        zc, rad = disc(b, u0); u = (round(zc.real * P40), round(zc.imag * P40), int(rad * 1.3 * P40))
        try: o, w = PG.cellP(bx, u, u0)
        except Exception as e: o, w = None, 'pole %s' % str(e)[:60]
        if o: return o['nodes'], o, bx, u
        if nr < 3.5 * rad: return None, w
    U = udisc(bx, u0)
    if not U or U[2] >= P40 // 4: return None, 'no root disc'
    try: t = AF.atab(bx, U, u0)
    except NoTab as e: return None, 'no table ' + str(e)
    n = max(abs(cen(t.B.nu)), abs(cen(t.B2.nu))); a = max(1e-9, abs(cen(t.B.a))); best = None; why = ''
    for f in FS:
        for X0 in XS:
            e0 = min(max(.1 * (a / .577) ** (1 / 3), f * n ** (1 / 3)), .97 if n < .5 else 1.1)
            try: o, w = cellT(bx, U, e0, X0, near=u0, maxcost=int(best[0]) if best else cap, lim=200000)
            except (Fail, Stop) as e: o, w = None, 'fail %s' % str(e)[:80]
            if o and (best is None or o['nodes'] < best[0]): best = (o['nodes'], o, bx, U)
            elif not o: why = w
    return best or (None, why)
def only(b, i): return tuple(v if j // 2 == i else (b[j - j % 2] + b[j - j % 2 + 1]) / 2 for j, v in enumerate(b))
def weights_(b, u0):
    w = []
    for i in range(3):
        bx = tuple(g(v) for v, g in zip(only(b, i), (fl, ce, fl, ce, fl, ce)))
        try: U = udisc(bx, u0); t = AF.atab(bx, U, u0); w.append(max(.3 * t.B.nu[2] / math.hypot(*t.B.nu[:2]), t.B.a[2] / math.hypot(*t.B.a[:2])))
        except Exception: w.append([float(b[1] - b[0]) * 8, float(b[3] - b[2]), float(b[5] - b[4]) * .5][i])
    return w
def child(b, k, i):
    m = (b[2 * k] + b[2 * k + 1]) / 2; c = list(b); c[2 * k + 1 - i] = m; return tuple(c)
def root_at(b0_, u0, c):
    m0 = [float(b0_[2 * j] + b0_[2 * j + 1]) / 2 for j in range(3)]; m1 = [float(c[2 * j] + c[2 * j + 1]) / 2 for j in range(3)]; u = u0
    for t in range(1, 9): u = track(*[p + (q - p) * t / 8 for p, q in zip(m0, m1)], u)
    return u
FB = eval(os.environ.get('FB', '[1.25,1.9]'))
def rec(c, dep):
    global FS
    if dep > 22: raise Exception('depth')
    u = root_at(b, R[0][0], c); r = cost_box(c, u, CAP)
    if r[0] is None and dep < 3:
        F0 = FS; FS = FB; r = cost_box(c, u, CAP); FS = F0
    if r[0] is not None: out.append((r[2], r[3], (r[0], r[1]))); return
    w = weights_(c, u); k = max(range(3), key=lambda i: w[i]); [rec(child(c, k, i), dep + 1) for i in (0, 1)]
def start():
    L = [b]
    for k, n in enumerate(int(v) for v in os.environ.get('SHAPE', '2,1,1').split(',')):
        for _ in range(n): L = [child(c, k, i) for c in L for i in (0, 1)]
    for c in L: rec(c, 0)
try: start()
except TimeoutError: say('TIME'); sys.exit(0)
except Exception as e: say('FAIL %s' % str(e)[:160]); sys.exit(0)
if os.environ.get('PRICE') == '1': say('PRICE'); sys.exit(0)
bs = []
for k, (bx, u, best) in enumerate(out): m = '%s_p%d' % (name, k); bs.append(dict(mod='S0EYR.' + m, thm='S0EYR.%s.ex' % m, bx=tuple(bx), u=tuple(u), conv='ex_of_joint', row=name))
f = dict(name=name, root=p[3], pins=tuple(F(v) for v in p[5:11]), d2=tuple(F(v) for v in p[11:14]), d3=tuple(F(v) for v in p[14:17]))
try: t = HT.tree(G.pinB(f['pins']), bs, G.disc_in(f['d2']), G.disc_in(f['d3'])) if HT else G.build(f, bs)
except G.Stuck as x: say('STUCK %s %s' % (x.args[0][0], ' '.join('%.6f' % (v / P40) for v in x.args[0][1]))); sys.exit(0)
used = {q['mod'] for q, _ in G.leaves(t)}
for (bx, u, best), q in zip(out, bs):
    if q['mod'] in used: s = PG.emitP(q['mod'], best[1]) if 'l0' in best[1] and 'B' in best[1] else emitT(q['mod'], best[1])[0]; open('%s/%s.lean' % (src, q['mod'].replace('.', '/')), 'w').write(s)
s = G.emit(f, t); j = s.index('set_option maxHeartbeats 0'); s = s[:j] + 'set_option Elab.async false\n' + s[j:]; open('%s/CSFRB/%s.lean' % (src, name), 'w').write(s)
with open('%s/tab/%s.jsonl' % (src, name), 'w') as w:
    for (bx, u, best), q in zip(out, bs): w.write(json.dumps(dict(q, cost=best[0], used=q['mod'] in used)) + '\n')
say('OK')
