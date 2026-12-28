import hashlib
import json
import math
import os
import sys
import time
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'num'))
from hpt1 import roots
from outer_v4 import *
import frgen_v1 as G
import joint_v2 as J2L
import outer_v4 as OV
import light_ys8
light_ys8.install(OV, int(os.environ.get("UPF_MAXN", "120000")))
J2L.LIGHT3[0] = True
def u3of(s, A, T, u2):
    e = s * s; tp = 1 - e * T + 1j; tm = 1 - e * T - 1j; m2 = (1 - e) * (1 + e * A); m3 = (1 - e) * (1 - e * A)
    return -(2 * e * tp + m2 * tp * u2) / (m3 * tm)
def rootdisc(bx, near):
    P = []
    for i in (0, .5, 1):
        for j in (0, .5, 1):
            for k in (0, .5, 1):
                s, A, T = [(bx[2 * q] * (1 - f) + bx[2 * q + 1] * f) / P40 for q, f in enumerate((i, j, k))]
                P.append(min(roots(max(s, 1e-9), A, T), key=lambda v: abs(v - near)))
    c = complex((max(p.real for p in P) + min(p.real for p in P)) / 2, (max(p.imag for p in P) + min(p.imag for p in P)) / 2)
    return c, max(abs(p - c) for p in P)
def field_root(f):
    v = [Fr(x) for x in f[5:17]]
    bx = (math.floor(v[0] * P40), math.ceil(v[1] * P40), math.floor(v[2] * P40), math.ceil(v[3] * P40), math.floor(v[4] * P40), math.ceil(v[5] * P40))
    s, A, T = [(bx[2 * q] + bx[2 * q + 1]) / 2 / P40 for q in range(3)]
    c2, r2, c3, r3 = complex(v[6], v[7]), float(v[8]), complex(v[9], v[10]), float(v[11])
    rr = [z for z in roots(s, A, T) if abs(z) > 1e-3]
    return bx, [z for z in rr if abs(z - c2) <= r2 and abs(u3of(s, A, T, z) - c3) <= r3], rr
def main():
    fields, name, out = sys.argv[1], sys.argv[2], sys.argv[3]
    lim = int(sys.argv[4]) if len(sys.argv) > 4 else 60000
    ufac = float(sys.argv[5]) if len(sys.argv) > 5 else 2.5
    fe = tuple(float(x) for x in sys.argv[6].split(',')) if len(sys.argv) > 6 else (1.0,)
    t0 = time.time()
    row = None
    for ln in open(fields):
        p = ln.rstrip('\n').split('\t')
        if p and p[0] == name:
            row = p
            break
    if row is None:
        print('NOROW', name, flush=True); return
    bx, rs, rr = field_root(row)
    if len(rs) != 1:
        print('ROOTS %d' % len(rs), name, flush=True); return
    c, rad = rootdisc(bx, rs[0])
    U = (round(c.real * P40), round(c.imag * P40), int(ufac * rad * P40))
    tag = 'U' + hashlib.sha256(name.encode()).hexdigest()[:12]
    try:
        p = OV.plan(bx, U, lim=lim, bes=(.5,), fe=fe, maxn=int(os.environ.get("UPF_MAXN", "120000")), dmax=int(os.environ.get("UPF_DMAX", "12")))
    except Exception as e:
        print('PLANSTOP', name, str(e)[:200].replace('\n', ' '), '%.0f s' % (time.time() - t0), flush=True); return
    nodes, cells = total(p)
    os.makedirs(os.path.join(out, 'src', 'S0EAB'), exist_ok=True)
    os.makedirs(os.path.join(out, 'src', 'CSFRB'), exist_ok=True)
    leaves = []
    def walk(q):
        if q[0] == 'cell':
            leaves.append(q)
        else:
            for r in q[4]:
                walk(r)
    walk(p)
    boxes, cellinfo = [], []
    for k, q in enumerate(leaves, 1):
        mod = 'S0EAB.%s_c%d' % (tag, k)
        tx, cn = emit4(mod, q[3])
        rb = tuple(q[3]['root'].bx)
        ru = tuple(q[3]['root'].u)
        if rb != tuple(q[1]) or ru != tuple(U):
            print('CELLMISMATCH', name, k, flush=True); return
        open(os.path.join(out, 'src', 'S0EAB', '%s_c%d.lean' % (tag, k)), 'w').write(tx)
        boxes.append(dict(mod=mod, thm=mod + '.ex', bx=rb, u=tuple(U), conv='ex_of_joint'))
        cellinfo.append(dict(mod=mod, bx=rb, nodes=q[3]['nodes']))
    f = dict(name=name, root=int(row[3]), pins=tuple(Fr(x) for x in row[5:11]), d2=tuple(Fr(x) for x in row[11:14]), d3=tuple(Fr(x) for x in row[14:17]))
    try:
        t = G.build(f, boxes)
    except G.Stuck as e:
        print('FIELDSTUCK', name, str(e)[:200], flush=True); return
    open(os.path.join(out, 'src', 'CSFRB', name + '.lean'), 'w').write(G.emit(f, t))
    json.dump(dict(name=name, tag=tag, bx=bx, u=U, nodes=nodes, cells=cells, ufac=ufac, lim=lim, sec=round(time.time() - t0, 1), form='per_cell_v2', modules=cellinfo), open(os.path.join(out, 'plan.json'), 'w'))
    print('OK', name, 'tag', tag, 'nodes', nodes, 'cells', cells, '%.0f s' % (time.time() - t0), flush=True)
if __name__ == '__main__':
    main()
