import os, sys, math, subprocess
import joint_v2 as J2, joint_v3 as J3, joint_v4 as J4, aff_v1 as AF
from joint_v4 import *
HERE_ = os.path.dirname(os.path.abspath(__file__)); PROG = os.environ.get('YS8', os.path.join(HERE_, 'ys8'))
BF_ = ('a', 'a1', 'a2', 'f', 'f1', 'nu', 'kap', 'ik', 'K', 'b', 'b2', 'qa', 'qb', 'qa3', 'qb3', 'am', 'bm', 'ab', 'nk')
MAXCOST = [int(os.environ.get('MAXN', '100000'))]; RUN = [0]
import smallr_v1 as SR, detr_v1 as DT, dethr_v1 as DH; WCOST = 150; YC = [int(os.environ.get("YC", "420"))]; YH = [float(os.environ.get("YH", "0.13"))]; YCOST = 400
class Server:
    def __init__(s): s.p = subprocess.Popen([PROG, '0.03', '0.15', '0.12', '9', '5', '1', '200000'], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1 << 16); s.k = {}
    def light(s, n, which, cx, cy, h, hm, bud):
        k = (id(n), which)
        if k not in s.k: s.k[k] = (len(s.k) + 1, n); t = n.b; B = t.B if which == 0 else t.B2; s.p.stdin.write('T %d %s\n' % (s.k[k][0], ' '.join(str(v) for f in BF_ for v in getattr(B, f)) + ' %d %d %d %d' % (t.e0, t.l0, t.X0, t.Z0)))
        s.p.stdin.write('L %d %d %d %d %d %d\n' % (s.k[k][0], cx, cy, h, hm, bud)); s.p.stdin.flush(); q = s.p.stdout.readline().split()
        return (Bits(int(q[3], 16), int(q[2])), -(-int(q[1]) // 15)) if q and q[0] == '1' else None
SRV = [None]
def tick_(o):
    if o is not None:
        RUN[0] += o[1]
        if RUN[0] > 1.5 * MAXCOST[0]: raise Stop('cost above %d nodes' % MAXCOST[0])
    return o
def counted(f): return lambda n, cx, cy, h: tick_(f(n, cx, cy, h))
def light_closer(which, al, bud):
    def close(node, cx, cy, h):
        if eout(0, P40, cx, cy, h): return Bits(1, 3), 1
        o = SRV[0].light(node, which, cx, cy, h, max(int(al * node.ra * P40), 1 << 14), bud)
        if o is not None and o[1] <= YC[0] or h > YH[0] * P40: return o
        try: c = DH.dhdata(node.b.B if which == 0 else node.b.B2, node.mh if which == 0 else DH.swapW(node.mh), cx, cy, h)
        except (ZeroDivisionError, OverflowError, ValueError): c = None
        return o if c is None or (c[1] and o is not None and o[1] <= WCOST) else (c[0], YCOST, "Z") if c[1] == 0 else (c[0], WCOST, "W")
    return close
SETTINGS = ((.3, 1.5, 6000), (.15, .7, 20000))
def cell4(bx, U, e0, X0, al=.3, be=1.0, lim=400000, ramax=.5, hh=.03, hra=.05, regs='LNMF', near=None):
    if SRV[0] is None or len(SRV[0].k) > 20000: SRV[0] and SRV[0].p.stdin.close(); SRV[0] = Server()
    Node4.n = 0; J4.MC.clear(); J3.HINT.clear(); J3.WT.clear(); J2.LIM[0] = 0; J2.LIM[1] = lim; RUN[0] = 0
    try: t = AF.atab(bx, U, near)
    except NoTab as e: return None, 'no table ' + str(e)
    tradii(t, int(e0 * P40), (int(X0 * 65536) << 24))
    if not t.ok: return None, 'radii'
    root = Node4(bx, U, (t.e0, t.l0, t.X0, t.Z0), near); M, F, _, _ = closers(al); M = midH(al, hh, hra); out = {}
    if root.ra > ramax: return None, 'pre'
    cxm = lambda n, cx, cy, h: h > max(be * n.ra * max(math.hypot(cx, cy), .2 * P40), 1 << 18); cxf = lambda n, cx, cy, h: h > max(be * n.ra * n.b.Z0, 1 << 16)
    try:
        for nm, w in (('L', 0), ('N', 1)):
            if nm not in regs: continue
            r0 = RUN[0]; best = None; why = None
            for j, (a_, b_, bud) in enumerate(SETTINGS):
                RUN[0] = r0; J2.LIM[0] = 0; cxl = lambda n, cx, cy, h: h > max(b_ * n.ra * P40, 1 << 18)
                try: q = solve5(root, counted(light_closer(w, a_, bud)), cxl, 0, 0, P40, [], nm + str(j)); c = cost(q)
                except Stop as e:
                    why = why or e
                    if "cost" in str(e): break
                    continue
                if best is None or c < best[0]: best = (c, q)
            if best is None: raise why
            out[nm + 'c'], out[nm] = best; RUN[0] = r0 + best[0]
        J2.LIM[0] = 0
        for nm, cl, cx, H in (('M', M, cxm, root.b.X0), ('F', F, cxf, root.b.Z0)):
            if nm not in regs: continue
            out[nm] = solve5(root, counted(cl), cx, 0, 0, H, [], nm); out[nm + 'c'] = cost(out[nm])
    except Stop as e: return None, '%s %s after %s' % (nm, e, {k: v for k, v in out.items() if k.endswith('c')})
    S = set(); [nodesof(out[k], S) for k in 'LNMF' if k in out]; out['nodes'] = sum(out[k + 'c'] for k in 'LNMF' if k in out); out['tries'] = J2.LIM[0]; out['bases'] = len(S); out['root'] = root; return out, ''
def install(OV, maxcost=None):
    if maxcost: MAXCOST[0] = maxcost
    J2.LIGHT3[0] = True; OV.cell4 = cell4; J4.cell4 = cell4
