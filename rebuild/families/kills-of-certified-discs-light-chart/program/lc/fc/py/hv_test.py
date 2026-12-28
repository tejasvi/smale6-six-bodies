"""hv_test.py NP DIR OUT.tsv (maker02, 2026-12-23): twin of the leaf on multi-box certificates (r.jsonl: summary line, then one record per box), any s: size thresholds chosen per box by SizeOK (EnergyGenV1).  One row per (box, lift)."""
import sys, glob, collections, os
from multiprocessing import get_context
NP = int(sys.argv[1]); DR = sys.argv[2]; OUT = sys.argv[3]; sys.argv = ['x']
from twinq import *
import twinq
def size_ok(r0, p1, p2):
    """largest room log(1/(3 K1)) - p1 over the choice of T0, with K2 = exp(-p2) / 27"""
    q0 = (1 + r0) / r0; C = q0 ** 1.5; K2 = math.exp(min(-p2, 300.)) / 27
    lo, hi = 0., 1.
    while hi ** 3 * (2 * hi + C) <= K2: hi *= 2
    for _ in range(60): m = (lo + hi) / 2; lo, hi = (m, hi) if m ** 3 * (2 * m + C) <= K2 else (lo, m)
    T0 = lo
    if T0 <= 0: return -99., 0, 0, 0
    K1 = max(64 * q0 * q0 / (2.82 * T0), 1156 / 528. * q0 * q0 * (2 + C / T0)); return -math.log(3 * K1) - p1, K1, K2, T0
def labelsR(F, r0):
    o, room = [], 99.
    for W, g, h in ((15, 19, 21), (16, 19, 21), (17, 20, 22), (18, 20, 22)):
        p, q = F.prod(Lw1(W, g, h))[0], F.prod(Lw2(W, g, h))[0]; m = -99. if p is None or q is None else size_ok(r0, p[0], q[0])[0]; room = min(room, m)
        if m < .1: o.append(W)
    a, ks, info = twinq.labels(F); return o + [W for W in a if W in (13, 14)], ks, info, room
def job(fn):
    out = []; L = [json.loads(l) for l in open(fn)]; key = os.path.basename(os.path.dirname(fn))[2:]; c, r = key.rsplit('_', 1)
    for n, d in enumerate([x for x in L if 'pc' in x]):
        try: D = digs(d)
        except Exception as ex: out.append([c, r, d['kind'], '%+d' % d['sg'], str(n), '0', 'ERR', type(ex).__name__, '', '']); continue
        s0 = (d['pc'][2] - d['h'][2]) / S64
        for l in (1, -1):
            try:
                kd = twinq.KIND[d['kind'], d['sg']]; o = run_any(d, D, l, s0 * s0); out.append([c, r, d['kind'], '%+d' % d['sg'], str(n), '%+d' % l, 'closed' if not o[0] else 'open', ','.join(map(str, o[0])), '%.2f' % o[1], '%.3f' % s0])
            except Exception as ex: out.append([c, r, d['kind'], '%+d' % d['sg'], str(n), '%+d' % l, 'ERR', type(ex).__name__ + str(ex)[:40], '', '%.3f' % s0])
    return out, (c, r, L[0].get('closed'), len(L) - 1)
def run_any(d, D, lift, r0):
    o = run(d, D, lift=lift)
    if o['stage'] == 1: return [], 99.
    F = FacQ([o['regs'][j] for j in PR[o['kd']]['outs']], o['QS']); a = labelsR(F, r0); return a[0], a[3]
if __name__ == '__main__':
    J = sorted(glob.glob(DR + '/a_*/r.jsonl')); R = []; S = []
    with get_context('fork').Pool(NP) as P:
        for x, s in P.imap_unordered(job, J, 4): R += x; S.append(s)
    with open(OUT, 'w') as fo:
        for x in sorted(R): fo.write('\t'.join(x) + '\n')
    A = collections.defaultdict(lambda: [0, 0, 0, 0]); pair = collections.defaultdict(list)
    for x in R: pair[x[0], x[1], x[5]].append(x)
    for (c, r, l), v in pair.items():
        j = int(c.split('_')[2]); ok = all(x[6] == 'closed' for x in v); a = A[j]; a[0] += 1; a[1] += ok; a[2] += (not ok) and any(x[6] == 'ERR' or any(w in x[7].split(',') for w in ('15', '16', '17', '18')) for x in v); a[3] += (not ok) and any('13' in x[7].split(',') or '14' in x[7].split(',') for x in v)
    print('solutions', len(S), 'certified', sum(bool(s[2]) for s in S), 'boxes', len(R) // 2); print('s-cell: pairs, closed, open at w / w^2, open at 1'); [print(j, *A[j]) for j in sorted(A)]
