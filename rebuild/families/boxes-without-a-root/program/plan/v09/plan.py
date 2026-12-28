import sys, os, math
sys.path.insert(0, os.environ['XF_DIR']); sys.path.insert(0, os.environ['S0E_NUM'])
from fractions import Fraction as Fr
import ring1
from hpt1 import roots
import outer_v4 as OV
import frgen_v1 as G
P40 = 1 << 40
fi, I, out, pre = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4]; fac = float(sys.argv[5]) if len(sys.argv) > 5 else 2.5; lim = int(sys.argv[6]) if len(sys.argv) > 6 else 60000
rows = [l.rstrip('\n').split('\t') for l in open(fi) if l.strip()]; rows = [r for r in rows if r[0] != 'field']; p = rows[I]; name = p[0]
v = [Fr(x) for x in p[5:17]]
bx = (math.floor(v[0] * P40), math.ceil(v[1] * P40), math.floor(v[2] * P40), math.ceil(v[3] * P40), math.floor(v[4] * P40), math.ceil(v[5] * P40))
s, A, T = [(bx[2 * q] + bx[2 * q + 1]) / 2 / P40 for q in range(3)]
c2 = complex(float(v[6]), float(v[7])); r2 = float(v[8]); c3 = complex(float(v[9]), float(v[10])); r3 = float(v[11])
rr = [z for z in roots(s, A, T) if abs(z) > 1e-3]; rs = [z for z in rr if abs(z - c2) <= r2 and abs(ring1.u3of(s, A, T, z) - c3) <= r3]
if len(rs) != 1: print('ROOTS\t%s\t%d' % (name, len(rs))); sys.exit(0)
c, rad = ring1.rootdisc(bx, rs[0]); U = (round(c.real * P40), round(c.imag * P40), int(fac * rad * P40))
try: pl = OV.plan(bx, U, lim=lim, bes=(.5,))
except Exception as e: print('PLAN_FAIL\t%s\t%s' % (name, str(e)[:150].replace('\t', ' '))); sys.exit(0)
mod = 'S0EAB.%s%d' % (pre, I); txt, cnt = OV.emit_outer(mod, pl, U)
os.makedirs(out + '/S0EAB', exist_ok=True); os.makedirs(out + '/CSFRB', exist_ok=True)
open('%s/S0EAB/%s%d.lean' % (out, pre, I), 'w').write(txt)
f = dict(name=name, root=p[3], pins=tuple(v[0:6]), d2=tuple(v[6:9]), d3=tuple(v[9:12]))
try: t = G.build(f, [dict(mod=mod, thm=mod + '.ex', bx=bx, u=U, conv='ex_of_joint', row=name)])
except G.Stuck as x: print('STUCK\t%s\t%s' % (name, str(x.args[0][0])[:100])); sys.exit(0)
sL = G.emit(f, t); j = sL.index('set_option maxHeartbeats 0'); sL = sL[:j] + 'set_option Elab.async false\n' + sL[j:]
open('%s/CSFRB/%s.lean' % (out, name), 'w').write(sL)
tn = OV.total(pl); print('OK\t%s\tcells %d\tnodes %d\tU %.3g\trange %.3g' % (name, tn[1], tn[0], U[2] / P40, rad))
