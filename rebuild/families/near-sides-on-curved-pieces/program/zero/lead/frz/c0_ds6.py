import sys, os, json, time, multiprocessing as mpr
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H); sys.dont_write_bytecode = True
from c0_trip import *
import c0_w8 as V8
HG = V8.HG; CHP = V8.CH['P']
def testD(st, S, ref):
    try:
        r0 = own0(st, CHP, S, ref)
        if r0 is None: return (True, 'empty', 0.)
        X, U, O0, Cd, td, E, rho2, rho3, R5, Jm = r0
        if any(HG.reNeg(a, c, V8.convG(R5.x.g)) for a, c in ((0, 1), (0, -1), (1, 0))): return (True, 'S', 0.)
        r = chain(X, O0, Cd, td, E, rho2, rho3)
    except EN.Fail as e: return (False, 'block %.3g' % getattr(e, 'rel', -1), 9.)
    b = min((rr(r[n]), n) for n in ('D', 'D2')); return (b[0] < .985, b[1], b[0])
def root(x, n):
    v = Fr(math.ceil(float(x) ** (1 / n) * 2 ** 12), 2 ** 12)
    while v ** n < x: v += Fr(1, 2 ** 12)
    return v
def tree(a):
    line, DEPTH, MINW = a; t0 = time.time(); st = load(line); bx = [((Fr(c) - Fr(h)) / 2 ** 64, (Fr(c) + Fr(h)) / 2 ** 64) for c, h in st[3]]; thm = root(bx[2][1], 3); lv = []; op = []; n = [0]; memo = {}
    def ev(P, Q):
        if (P, Q) not in memo:
            n[0] += 1; best = None
            for ref in (0, 3):
                r = testD(st, (P, Q, (Fr(0), thm)), ref)
                if best is None or r[0] or r[2] < best[2]: best = r + (ref,)
                if r[0] or r[2] >= 9.: break
            memo[P, Q] = best
        return memo[P, Q]
    def cuts(P, Q): m = (P[0] + P[1]) / 2; k = (Q[0] + Q[1]) / 2; return (((P[0], m), Q), ((m, P[1]), Q)), ((P, (Q[0], k)), (P, (k, Q[1])))
    def go(P, Q, d):
        best = ev(P, Q)
        if best[0]: lv.append([[str(z) for z in P], [str(z) for z in Q], best[1], round(best[2], 3), best[3]]); return
        rp = float(P[1] - P[0]) / float(P[1]); rq = float(Q[1] - Q[0]) / float(Q[1])
        if d >= DEPTH or max(rp, rq) < MINW: op.append([[float(z) for z in P], [float(z) for z in Q], best[1], round(best[2], 3)]); return
        cs = cuts(P, Q)
        if P[0] > 0 and Q[0] > 0 and max(rp, rq) < .12: c = cs[0] if rp >= rq else cs[1]
        else:
            sc = [sum(min(ev(*z)[2], 9.) if not ev(*z)[0] else 0. for z in c) for c in cs]; c = (cs[0] if rp >= rq else cs[1]) if abs(sc[0] - sc[1]) < .02 else cs[0] if sc[0] < sc[1] else cs[1]
        for z in c: go(*z, d + 1)
    go(*bx[:2], 0); ar = lambda l: sum((float(Fr(z[0][1])) - float(Fr(z[0][0]))) * (float(Fr(z[1][1])) - float(Fr(z[1][0]))) for z in l) / float((bx[0][1] - bx[0][0]) * (bx[1][1] - bx[1][0])); return dict(id='_'.join(line.split()[:2]), leaves=lv, open=op, evals=n[0], area_open=round(ar(op), 5), sec=round(time.time() - t0, 1))
