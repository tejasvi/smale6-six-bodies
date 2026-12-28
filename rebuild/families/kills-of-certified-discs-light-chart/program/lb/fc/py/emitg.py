"""emitg.py NAME OUTDIR FILE:BOX .. (maker02, 2026-12-24): packed Lean data for the short leaf at any s (R0SC.JoinG1): per record box: data r<k> : QX (as emitq2), the threshold theorem r<k>_z : szB .. = true and the kills r<k>_p, r<k>_m : boxG .. k1 k2 = true.
One pair of thresholds (k1, k2) for both lifts of a box.  Only pairs that the twin closes."""
import sys, os
A_ = sys.argv[1:]; sys.argv = ['x', '1', '/dev/null', '/dev/null']
from emitq2 import *
import hv_test as HV
from twinq import FacQ, PR
from short_twin import Lw1, Lw2
from thr import thr
def up_lean(F, L):
    """log of the size bound as R0SC.Box.CD.sizeLe counts it: exp x <= (8 / (8 - x))^8 for the varying part x < 8"""
    w = [0] * F.n
    for i, m in L: w[i] += m
    c = np.zeros(N, complex); r = lg = 0.; er = sum(a * b for a, b in zip(w, F.ex))
    for i in range(F.n):
        if w[i]:
            if F.L[i] is None: return 99.
            c += w[i] * F.L[i].c; r += abs(w[i]) * F.L[i].r; lg += w[i] * math.log(abs(F.c[i]))
    x = (float(np.abs(c.real).sum()) + r) * 1.01 + 1e-6
    return 99. if x >= 7.5 or er < 0 else lg + 8 * math.log(8 / (8 - x)) + (er * math.log(F.QS) if er else 0.)
def sizes(o):
    """largest logs of the two sizes over the four labels w, w^2, as Lean counts them"""
    F = FacQ([o['regs'][j] for j in PR[o['kd']]['outs']], o['QS']); P = [(up_lean(F, Lw1(W, g, h)), up_lean(F, Lw2(W, g, h))) for W, g, h in ((15, 19, 21), (16, 19, 21), (17, 20, 22), (18, 20, 22))]
    return max(p for p, q in P), max(q for p, q in P)
def choose(sl, l1, l2):
    """thresholds with the largest equal reserve (logs) for both sizes, or None"""
    for m in (3., 2., 1.5, 1., .7, .5, .3, .2, .1, .05):
        if l2 + m > -1.: continue
        t, lim = thr(sl, l2 + m)
        if l1 + m < lim: return t, m
    return None
def one(d, nm):
    Y = lists(d); o, o2 = runY(d, Y, 1), runY(d, Y, -1); sl = d['pc'][2] - d['h'][2]; S = [sizes(x) if x['stage'] == 2 else None for x in (o, o2)]; l1 = max([x[0] for x in S if x] + [-99.]); l2 = max([x[1] for x in S if x] + [-99.]); ch = choose(sl, l1, l2) if l1 > -99 else (thr(sl, -20.)[0], 9.); ok1 = ch is not None; t, m = ch or (thr(sl, -6.)[0], -1.); ok = [x['stage'] == 1 or (ok1 and not [W for W in x['open'] if W in (13, 14)]) for x in (o, o2)]
    D, wr, wi = data(d, Y, o, o2); D['awr'], D['awi'] = 'unp 160 mon6 %s' % pack(wr, 160), 'unp 160 mon6 %s' % pack(wi, 160); q0, C, T0, k1, k2 = t
    B = ['/-- cell %s, root %s, kind %s, sign %+d, s >= %.4f -/' % (d['cell'], d['root'], d['kind'], d['sg'], sl / S64), 'def %s : QX where' % nm] + ['  %s := %s' % kv for kv in D.items()] + ['', 'theorem %s_z : szB (%s.cs - %s.hs) %d %d %d %d %d = true := by decide +kernel' % (nm, nm, nm, q0, C, T0, k1, k2)]; ths = [nm + '_z']
    if ok[0]: B.append('theorem %s_p : boxG %s %d %d = true := by decide +kernel' % (nm, nm, k1, k2)); ths.append(nm + '_p')
    ks = o2['ks']
    if ok[1]: B.append('theorem %s_m : boxG (%s.neg %s %s %s) %d %d = true := by decide +kernel' % (nm, nm, 'true' if o2['stage'] == 1 else 'false', z_(ks.get('b', 0)), z_(ks.get('p', 0)), k1, k2)); ths.append(nm + '_m')
    print(nm, d['cell'], d['root'], d['kind'], 's %.3f' % (sl / S64), 'logs %.2f %.2f' % (l1, l2), 'k1 %d k2 %d reserve %.2f' % (k1, k2, m), 'closed', ok, 'stage', o['stage'], o2['stage']); return B + [''], ths
if __name__ == '__main__':
    name, out = A_[:2]; T = ['import R0SC.BoxQ3', 'import R0SC.BoxQ2', '', 'set_option autoImplicit false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', '', '/-! # R0SC.%s (fc/py/emitg.py, maker02, 2026-12-24): short leaf at s below 7/8, thresholds as data. -/' % name, '', 'namespace R0SC.%s' % name, 'open R0SC.Box MixTM5', '']; th = []
    for k, x in enumerate(A_[2:]):
        fn, b = x.rsplit(':', 1); d = [y for y in map(json.loads, open(fn)) if 'pc' in y][int(b)]; B, t = one(d, 'r%d' % k); T += B; th += t
    open('%s/%s.lean' % (out, name), 'w').write('\n'.join(T + ['end R0SC.%s' % name, ''] + ['#print axioms R0SC.%s.%s' % (name, t) for t in th]) + '\n')
