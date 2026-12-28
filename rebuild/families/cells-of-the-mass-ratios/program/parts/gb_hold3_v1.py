#!/usr/bin/env python3
"""input 33b, region A1): exact data of the usual kill (HOLD) at the three zeros of a box by balls over the whole box; whole-number copy of the Lean checks of GBT3.hold_three (module GBT3.TriBallV1): rngB, rtB, msOK, msB, RT3.t (kinds Z and P), hlB.
hold3(C, ci, hi, EX, UNK, J): dict(Y, M, W, mp, mq, w, m1, m2, ml, mh, S, r, room) or None;  lean3(d, ..): the Lean text."""
import sys, os, math
import fwb1_t1box_v1 as TB
T64, Z0, ONE, mul, add = TB.T64, TB.Z0, TB.ONE, TB.mul, TB.add; T128 = T64 * T64; F3 = [(1, -1, 0, 1), (128, 64, 112, 129), (128, 64, -112, 129)]
vpl = lambda J, j: 10 + j if j < J else 9 + j
wpl = lambda J, j: 19 + j if j < J else 18 + j
base = lambda UNK: [4, 5, 6, 7, 8, 9] if UNK == 'P' else [3, 4, 5, 6, 7, 8, 9]
def jsT(UNK, J): js = base(UNK); return [28, 29] + js + [vpl(J, j) for j in js if j != J] + [wpl(J, j) for j in js if j != J]
def nm(x):   # least m of GBT3.nmB
    q = 4 * (x[0] ** 2 + x[1] ** 2); s = math.isqrt(q); s += s * s < q; m = (3 * x[2] + s + 1) // 2; assert 3 * x[2] <= 2 * m and q <= (2 * m - 3 * x[2]) ** 2; return m
def root(mp, mq):
    lo, hi = 1, 1 << 140
    while lo < hi:
        m = (lo + hi) // 2
        if mp * m * T64 + mq * T128 <= m ** 3: hi = m
        else: lo = m + 1
    assert mp * lo * T64 + mq * T128 <= lo ** 3; return lo
bad = lambda x, y: tuple(add(a, b) for a, b in zip(x, y))
bsc = lambda c, x: tuple(mul(c, a) for a in x)
def bml(p, q, x, y):
    c3 = add(mul(x[1], y[2]), mul(x[2], y[1])); c4 = mul(x[2], y[2])
    return add(mul(x[0], y[0]), mul(q, c3)), add(add(add(mul(x[0], y[1]), mul(x[1], y[0])), mul(p, c3)), mul(q, c4)), add(add(add(mul(x[0], y[2]), mul(x[2], y[0])), mul(x[1], y[1])), mul(p, c4))
def parts(UNK, J, Y, M):
    X = lambda j: (Y[j], ONE if j == J else Y[vpl(J, j)], Z0 if j == J else Y[wpl(J, j)]); p, q = Y[28], Y[29]; S = add(mul(M[0], add(add(M[1], M[2]), M[3])), add(mul(M[1], add(M[2], M[3])), mul(M[2], M[3])))
    if UNK == 'P': T = bad(bad(bsc(M[0], bad(bad(bsc(M[1], X(4)), bsc(M[2], X(5))), bsc(M[3], X(6)))), bsc(M[1], bad(bsc(M[2], X(7)), bsc(M[3], X(8))))), bsc(M[2], bsc(M[3], X(9)))); return list(T) + [S]
    s2 = bml(p, q, X(3), X(3)); A = bad(bsc(M[0], bad(bsc(M[1], X(4)), bsc(M[2], X(5)))), bsc(M[1], bsc(M[2], X(6)))); T = bad(bml(p, q, s2, A), bsc(M[3], bad(bad(bsc(M[0], X(7)), bsc(M[1], X(8))), bsc(M[2], X(9))))); return list(T) + [S] + list(s2) + list(A)
def hold3(C, ci, hi, EX, UNK, J):
    if UNK[0] not in 'PZ': return None
    Y = [Z0] * 30
    for j in jsT(UNK, J): Y[j] = TB.ball(C, 30, j)
    ms = TB.masses(ci, hi, EX, r=3, S=T64)
    if not ms: return None
    pl = [0, 1, 2, 3] if UNK == 'P' else TB.others(int(UNK[1])) + [int(UNK[1])]; M = []
    for i in range(4): l, h = ms[0][pl[i]], ms[1][pl[i]]; a = (l + h) // 2; M.append((a, 0, max(a - l, h - a)))
    mp, mq = nm(Y[28]), nm(Y[29]); w = root(mp, mq); W = parts(UNK, J, Y, M); m1, m2 = nm(W[1]), nm(W[2]); e = w * m1 // T64 + 1 + (w * w * m2 // T128 + 1); T0, S = W[0], W[3]
    rooms = [c * (S[0] - S[2]) + (p * T0[0] - q * T0[1]) - b * e - (abs(p) + abs(q)) * T0[2] for c, p, q, b in F3]; room = min(r / (c * max(1, S[0] - S[2])) for r, (c, p, q, b) in zip(rooms, F3))
    return dict(Y=Y, M=M, W=W, mp=mp, mq=mq, w=w, m1=m1, m2=m2, ml=ms[0], mh=ms[1], S=T64, r=3, room=room) if min(rooms) > 0 else None
def lean3(d, UNK, J, CH, Q, name, st):
    """data and the theorem of the kill for the box in whose namespace T, okc, loc stand; st = statement with KA"""
    D = dict(ml=d['ml'], mh=d['mh'], cr=[], ci=[], r=[], d=0, a=0, c=[], md=[], lo=[], up=[], v=[], ls=0, ua=0, C1=0, C2=0); rt = 'GBT3.rtP %d' % J if UNK == 'P' else 'GBT3.rtZ FWSG.%s.C.σ %d' % (CH, J)
    return [TB.bls('tY', d['Y']), TB.bls('tM', d['M']), TB.bls('tW', d['W']), TB.dat('tD', D), 'theorem %s : %s :=' % (name, st),
            '  GBT3.ka_of_hold (GBT3.hold_three (%s) FWSG.%s.ch.ok okc loc rfl (Y := tY) (Mb := tM) (W := tW) (mp := %d) (mq := %d) (w := %d) (m1 := %d) (m2 := %d) (r := %d) (S := %d) (D := tD) %s)' % (rt, Q, d['mp'], d['mq'], d['w'], d['m1'], d['m2'], d['r'], d['S'], ' '.join(['(by decide +kernel)'] * 6))]
if __name__ == '__main__':
    import pickle, gzip, time; sys.set_int_max_str_digits(0)
    for f in sys.argv[1:]:
        d = pickle.load(gzip.open(f)); EX = [list(map(int, r)) for r in d['EX']]; B = [b for b in d['boxes'] if str(b['kind']).lower() == 'three' and b['rc'] == 0 and b['C']]; t0 = time.time(); V = [hold3(b['C'], b['ci'], b['hi_'], EX, d['unk'], int(b['J'])) for b in B]
        print(os.path.basename(f), d['unk'], 'boxes with three zeros', len(B), 'HOLD by balls passes in', sum(v is not None for v in V), 'least room %.3f' % min([v['room'] for v in V if v], default=0), '%.2f s a box' % ((time.time() - t0) / max(1, len(B))), flush=True)
