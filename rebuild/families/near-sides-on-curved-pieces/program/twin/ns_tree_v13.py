import sys, os, json, math, cmath, time
a = sys.argv[1:]; sys.argv = ['x']
import near_twin_v7 as N
from fractions import Fraction as Fr
from multiprocessing import Pool
T, TT, NS, EN = N.T, N.TT, N.NS, N.EN
exec(compile(open(__import__('near_home').TWIN + 'ns_refine_v3b.py').read(), 'ns_refine_v3', 'exec'), NS)
N.ORDER = ['al', 'ph', 'ya', 'yb', 'yd', 'e2', 'ph', 'ya', 'yb', 'yd', 'e2', 'yd', 'e2', 'ph', 'ya', 'yb', 'yd', 'e2']
VO = {'nr': 0, 'far': 0}
_labs = TT.labels
FAR = 19.0 ** -1.5
def void(F3):
    e, g = F3.x.e, F3.x.g; E = T.M.E
    if abs(g.b[0]) > sum(abs(x) for x in g.b[1:]) + g.r: return 'nr'
    if all(k >= 0 for k in e):
        lo = math.hypot(g.a[0], g.b[0]) - sum(math.hypot(x, y) for x, y in zip(g.a[1:], g.b[1:])) - g.r
        if lo > 0 and lo / TT.Dn * (E.l[0] / 2 ** 30) ** e[0] * (E.l[1] / 2 ** 30) ** e[1] * (E.l[2] / 2 ** 30) ** e[2] > FAR * 1.0001: return 'far'
def labs(cls, td, Wf):
    for sb, sc, nm, F3 in _labs(cls, td, Wf):
        yield sb, sc, nm, F3
TT.labels = labs
ORDERS = [['al', 'ph', 'ya', 'yb'] + ['yd', 'ep'] * n + ['ph', 'ya', 'yb', 'yd', 'ep'] for n in (4,)]
exec(compile(open(__import__('near_home').TWIN + 'ns_label_v9.py').read(), 'ns_label_v2', 'exec'))
exec(compile(open(__import__('near_home').TWIN + 'ns_cform_v3.py').read(), 'ns_cform_v1', 'exec'))
TB = None
def init(tube):
    global TB
    TB = NS['load'](tube)
def sgn(g):

    c = complex(g.a[0], g.b[0]); best = None
    for k in range(-90, 91, 6):
        q = cmath.exp(1j * math.radians(k)); qr, qi = max(0, round(q.real * 1024)), round(q.imag * 1024)
        u = qr * g.a[0] - qi * g.b[0] + sum(abs(qr * x - qi * y) for x, y in zip(g.a[1:], g.b[1:])) + (abs(qr) + abs(qi)) * g.r
        if u < 0 and (best is None or u < best[0]): best = (u, qr, qi)
    return best and best[1:]
def test(P, c0, c1, side):

    (cc, hh) = TB['box'][2]; lo, hi = Fr(c0) ** 3 * 2 ** 64, Fr(c1) ** 3 * 2 ** 64; P3 = [P[0], P[1], ((hi + lo) / 2 - cc) / Fr(hh), P[2], P[3], (hi - lo) / 2 / Fr(hh)]; o = []
    Dg = NS['PF'].pieceB(NS['XG'], 0, 0, 0, TB['dR'][11], TB['dI'][11], TB['rR'][11], TB['rI'][11], tuple(Fr(x) for x in P3)); dn = max(1, math.hypot(Dg.a[0], Dg.b[0])); spD = [math.hypot(Dg.a[i], Dg.b[i]) / dn for i in (1, 2, 3)]
    for m in (False, True):
        sp = spD
        try:
            pc = NS['Piece'](TB, P3, True); T.M.E = pc.E; n = [math.hypot(pc.S.a[i], pc.S.b[i]) / max(1, math.hypot(pc.S.a[0], pc.S.b[0])) for i in (1, 2, 3)]; sp = n
            F, st = NS['refine'](pc, m, N.ORDER)
            if F is None: o.append((False, 'refine', sp)); continue
            r = NS['bfN'](pc, F, side == 'B'); g = r['r50'].x.g; j = r['j0'].x.g; sp = [math.hypot(g.a[i], g.b[i]) / math.hypot(g.a[0], g.b[0]) + math.hypot(j.a[i], j.b[i]) / math.hypot(j.a[0], j.b[0]) for i in (1, 2, 3)]
            q = sgn(g)
            if q: o.append((True, 'S', sp, q)); continue
            VO.update(nr=0, far=0); res, fb = piece_b(TB, P3, side, m, first=True); bad = [x for x in res if not x[2]]
            o.append((not bad, 'L ' + fb + ''.join(' void ' + k for k in VO if VO[k]) if not bad else 'open ' + bad[0][0] + ' ' + str(bad[0][3]).split(' t0 ')[0], sp))
        except EN.Fail as ex: o.append((False, 'fail ' + str(ex), sp))
        except (ZeroDivisionError, OverflowError, ValueError, KeyError) as ex: o.append((False, 'num ' + type(ex).__name__, sp))
    return o
LG = int(os.environ.get('LG', '6'))
def cut(X, k):
    P, c0, c1 = X
    if k == 0: h = P[2] / 2; return [((P[0] - h, P[1], h, P[3]), c0, c1), ((P[0] + h, P[1], h, P[3]), c0, c1)]
    if k == 1: h = P[3] / 2; return [((P[0], P[1] - h, P[2], h), c0, c1), ((P[0], P[1] + h, P[2], h), c0, c1)]
    cm = (c0 + c1) / 2; return [(P, c0, cm), (P, cm, c1)]
def work(job):
    P, c0, c1, side, d, D = job; out = []; stack = [(P, c0, c1, d)]; t0 = time.time()
    P, c0, c1, d = stack.pop(); o = test(P, c0, c1, side); ok = all(x[0] for x in o)
    rec = dict(P=[str(x) for x in P], c=[str(c0), str(c1)], d=d, ok=ok, how=[x[1] for x in o], s=round(time.time() - t0, 2))
    if ok or d >= D: return rec, []
    if d >= LG:
        best = None
        for k in range(3):
            kd = cut((P, c0, c1), k); q = [test(*x, side) for x in kd]; sc = (sum(all(y[0] for y in z) for z in q), sum(y[0] for z in q for y in z))
            if best is None or sc > best[0]: best = (sc, k, kd)
        if best[0][1] > 2 * sum(x[0] for x in o): rec['cut'] = best[1]; rec['g'] = 1; return rec, [(p, x, y, side, d + 1, D) for p, x, y in best[2]]
    bad = [x for x in o if not x[0]]; sp = [max(x[2][i] for x in bad) for i in range(3)]; w = [sp[0], sp[1], max(sp[2], .25 * (float(c1 - c0) / float(c1 + c0)) if c0 > 0 else (.02 if float(c1) < .01 else .12))]; k = max(range(3), key=lambda i: w[i])
    kids = cut((P, c0, c1), k)
    rec['cut'] = k; rec['w'] = [round(x, 3) for x in w]
    return rec, [(p, x, y, side, d + 1, D) for p, x, y in kids]
if __name__ == '__main__':
    tube, side, outf = a[:3]; D, np_ = int(a[3]), int(a[4]); n0, n1, n2 = [int(x) for x in (a[5:8] or (4, 4, 4))]; init(tube); (cc, hh) = TB['box'][2]; tm = Fr(cc + hh, 2 ** 64); cm = Fr(math.ceil(float(tm) ** (1 / 3) * 2 ** 20) + 1, 2 ** 20)
    while cm ** 3 > tm: cm -= Fr(1, 2 ** 24)
    jobs = [((Fr(2 * i + 1 - n0, n0), Fr(2 * j + 1 - n1, n1), Fr(1, n0), Fr(1, n1)), cm * k / n2, cm * (k + 1) / n2, side, 0, D) for i in range(n0) for j in range(n1) for k in range(n2)]
    tot = {}; leaves = opn = ev = 0; t0 = time.time(); vol = vopn = 0.0
    with Pool(np_, init, (tube,)) as pool, open(outf, 'w') as f:
        import collections; pend = collections.deque(pool.apply_async(work, (j,)) for j in jobs)
        while pend:
            r = pend.popleft()
            if not r.ready():
                r.wait(.02)
                if not r.ready(): pend.append(r); continue
            rec, kids = r.get(); ev += 1; f.write(json.dumps(rec) + '\n')
            if not kids:
                leaves += 1; v = float(Fr(rec['P'][2]) * Fr(rec['P'][3])) * (float(Fr(rec['c'][1])) - float(Fr(rec['c'][0]))); vol += v
                if not rec['ok']: opn += 1; vopn += v
                h = ' / '.join(x.split(' f')[0][:28] for x in rec['how']); tot[h] = tot.get(h, 0) + 1
            pend.extend(pool.apply_async(work, (j,)) for j in kids)
            if ev % 500 == 0: f.flush(); print('evals', ev, 'leaves', leaves, 'open at the depth limit', opn, 'pending', len(pend), 'sec %.0f' % (time.time() - t0), flush=True)
    print('DONE evals', ev, 'leaves', leaves, 'open', opn, 'share of volume open %.4f' % (vopn / vol), 'sec %.0f' % (time.time() - t0))
    for h, n in sorted(tot.items(), key=lambda x: -x[1])[:25]: print('  ', n, h)
