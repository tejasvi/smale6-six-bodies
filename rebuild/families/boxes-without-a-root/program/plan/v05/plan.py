import sys, os, math
sys.path.insert(0, os.environ['XF_DIR']); sys.path.insert(0, os.environ['S0E_NUM'])
from fractions import Fraction as Fr
from hpt1 import roots
P40 = 1 << 40
def u3of(s,A,T,u2): e=s*s; tp=1-e*T+1j; tm=1-e*T-1j; m2=(1-e)*(1+e*A); m3=(1-e)*(1-e*A); return -(2*e*tp+m2*tp*u2)/(m3*tm)
def rootdisc(bx,near,fac=2.0):
    P=[]
    for i in (0,.5,1):
        for j in (0,.5,1):
            for k in (0,.5,1): s,A,T=[(bx[2*q]*(1-f)+bx[2*q+1]*f)/P40 for q,f in enumerate((i,j,k))]; P.append(min(roots(max(s,1e-9),A,T),key=lambda v:abs(v-near)))
    c=complex((max(p.real for p in P)+min(p.real for p in P))/2,(max(p.imag for p in P)+min(p.imag for p in P))/2); r=max(abs(p-c) for p in P); return c,r
class ring1: u3of = staticmethod(u3of); rootdisc = staticmethod(rootdisc)
import outer_v4 as OV
import light_ys8; light_ys8.install(OV)
import frgen_v1 as G
import joint_v2 as J2
J2.LIGHT3[0] = True
fi, I, out, pre = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4]; fac = float(sys.argv[5]) if len(sys.argv) > 5 else 2.5; lim = int(sys.argv[6]) if len(sys.argv) > 6 else 60000
BUDGET = float(os.environ.get('BUDGET', '700000'))
rows = [l.rstrip('\n').split('\t') for l in open(fi) if l.strip()]; rows = [r for r in rows if r[0] != 'field']; p = rows[I]; name = p[0]
v = [Fr(x) for x in p[5:17]]
bx = (math.floor(v[0] * P40), math.ceil(v[1] * P40), math.floor(v[2] * P40), math.ceil(v[3] * P40), math.floor(v[4] * P40), math.ceil(v[5] * P40))
s, A, T = [(bx[2 * q] + bx[2 * q + 1]) / 2 / P40 for q in range(3)]
c2 = complex(float(v[6]), float(v[7])); r2 = float(v[8]); c3 = complex(float(v[9]), float(v[10])); r3 = float(v[11])
rr = [z for z in roots(s, A, T) if abs(z) > 1e-3]; rs = [z for z in rr if abs(z - c2) <= r2 and abs(u3of(s, A, T, z) - c3) <= r3]
if len(rs) != 1: print('ROOTS\t%s\t%d' % (name, len(rs))); sys.exit(0)
u0 = rs[0]
if os.environ.get("NOGATE") == "1": est = -1.0
else:
 fv = 1.0
 for k in range(3): fv *= (bx[2 * k + 1] - bx[2 * k]) / 2 / P40
 d = (.0049, .0083, .022); b = []
 for k in range(3): m = (bx[2 * k] + bx[2 * k + 1]) / 2; b += [int(m - d[k] * P40), int(m + d[k] * P40)]
 b = tuple(b); cb, radb = rootdisc(b, u0); Ub = (round(cb.real * P40), round(cb.imag * P40), int(2.5 * radb * P40))
 try:
     tt = OV.AF.atab(b, Ub); nu = max(abs(OV.cen(tt.B.nu)), abs(OV.cen(tt.B2.nu))); e0 = (2.5 * nu) ** (1 / 3); X0 = max(1.5, round(2.0 * abs(OV.cen(tt.B.a)) ** .5 * 8) / 8)
     light_ys8.MAXCOST[0] = 10 ** 7; o, w = OV.cell4(b, Ub, e0, X0, .3, .5, 30000); light_ys8.MAXCOST[0] = int(os.environ.get("MAXN", "100000"))
 except Exception as e: print('DEAR\t%s\tprice cell failed: %s' % (name, str(e)[:100].replace('\t', ' '))); sys.exit(0)
 if o is None: print('DEAR\t%s\tprice cell open: %s' % (name, str(w)[:100].replace('\t', ' '))); sys.exit(0)
 est = o['nodes'] * fv / (d[0] * d[1] * d[2])
 if est > BUDGET: print('DEAR\t%s\test %.3f M nodes (nu %.3f)' % (name, est / 1e6, nu)); sys.exit(0)
MAXN = int(os.environ.get('MAXN', '100000'))
c, rad = rootdisc(bx, u0); U = (round(c.real * P40), round(c.imag * P40), int(fac * rad * P40))
try: pl = OV.plan(bx, U, lim=lim, bes=(.5,), maxn=MAXN)
except Exception as e: print('PLAN_FAIL\t%s\test %.3f M\t%s' % (name, est / 1e6, str(e)[:120].replace('\t', ' '))); sys.exit(0)
leaves = []
def walk(q):
    if q[0] == 'cell': leaves.append(q)
    else:
        for r in q[4]: walk(r)
walk(pl)
os.makedirs(out + '/S0EAB', exist_ok=True); os.makedirs(out + '/CSFRB', exist_ok=True); boxes = []; mx = 0
for k, q in enumerate(leaves, 1):
    mod = 'S0EAB.%s%dc%d' % (pre, I, k); tx, cn = OV.emit4(mod, q[3])
    if tuple(q[3]['root'].bx) != tuple(q[1]) or tuple(q[3]['root'].u) != tuple(U): print('CELLMISMATCH\t%s\t%d' % (name, k)); sys.exit(0)
    open('%s/S0EAB/%s%dc%d.lean' % (out, pre, I, k), 'w').write(tx); boxes.append(dict(mod=mod, thm=mod + '.ex', bx=tuple(q[1]), u=tuple(U), conv='ex_of_joint', row=name)); mx = max(mx, q[3]['nodes'])
f = dict(name=name, root=p[3], pins=tuple(v[0:6]), d2=tuple(v[6:9]), d3=tuple(v[9:12]))
try: t = G.build(f, boxes)
except G.Stuck as x: print('STUCK\t%s\t%s' % (name, str(x.args[0][0])[:100])); sys.exit(0)
sL = G.emit(f, t); j = sL.index('set_option maxHeartbeats 0'); sL = sL[:j] + 'set_option Elab.async false\n' + sL[j:]
open('%s/CSFRB/%s.lean' % (out, name), 'w').write(sL)
tn = OV.total(pl); print('OK\t%s\test %.3f M\tcells %d\tnodes %d\tmax_cell %d\tU %.3g\trange %.3g' % (name, est / 1e6, tn[1], tn[0], mx, U[2] / P40, rad))
