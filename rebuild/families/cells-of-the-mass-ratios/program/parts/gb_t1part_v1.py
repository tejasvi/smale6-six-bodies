#!/usr/bin/env python3
"""input 33b, region A1): exact data of the kill T1 at the three zeros of a box, PART BY PART (cuts at halves and quarters of the box, lists of FWSG.PrtW), one disc for all three zeros on a part;
whole-number copy of the Lean checks of GBT3.t1_part3 (module GBT3.TriT1PV1).  t13p(C, ci, hi, EX, UNK, J, most): dict(tree, n) or None;  leanp(..): the Lean text."""
import sys, os
import fwb1_t1box_v1 as TB, gb_hold3_v1 as H3, gb_t1ball_v1 as TBL
T64, Z0 = TB.T64, TB.Z0; nm, root, jsT, eT = H3.nm, H3.root, H3.jsT, TBL.eT
class P1:
    def __init__(s, C, ci, hi, EX, UNK, J, most=64, fine=8):
        s.C, s.c, s.h, s.EX, s.UNK, s.J, s.most, s.fine, s.n = C, [int(v) for v in ci], [int(v) for v in hi], EX, UNK, J, most, fine, 0; s.js = jsT(UNK, J); s.D = {j: (TB.digs(C['cen_st'][j][0][0]), TB.digs(C['cen_st'][j][0][1])) for j in s.js}
    def leaf(s, A, val=False):
        W = TB.weights(A); Y = [Z0] * 30
        for j in s.js: a, ra = TB.rgw(W, s.D[j][0], int(s.C['rinN'][j])); b, rb = TB.rgw(W, s.D[j][1], int(s.C['rinN'][30 + j])); Y[j] = (a, b, max(ra, rb))
        lo = [(16 * c + h * a[0]) // 16 for c, h, a in zip(s.c, s.h, A)]; hi = [-(-(16 * c + h * a[1]) // 16) for c, h, a in zip(s.c, s.h, A)]; c2 = [(l + u) // 2 for l, u in zip(lo, hi)]; h2 = [max(c - l, u - c) for c, l, u in zip(c2, lo, hi)]; M = TB.masses(c2, h2, s.EX)
        if not M: return 1e9 if val else None
        mp, mq = nm(Y[28]), nm(Y[29]); w = root(mp, mq); V, R = TBL.entries3(s.UNK, s.J, Y); m1, m2 = [nm(z[1]) for z in R], [nm(z[2]) for z in R]; rr = [(3 * z[0][2] + 2 * eT(w, a, b) + 1) // 2 for z, a, b in zip(R, m1, m2)]
        if val: v = TB.value(dict(ml=M[0], mh=M[1], cr=[z[0][0] for z in R], ci=[z[0][1] for z in R], r=rr)); return v if v < 99 else 1e6 + w / T64
        D = TB.disc(M, [z[0] for z in R], rr); return D and dict(A=A, Y=Y, V=V, R3=[b for z in R for b in z], mp=mp, mq=mq, w=w, m1=m1, m2=m2, c2=c2, h2=h2, S=1 << 40, r=3, D=D)
    def run(s, A=((-16, 16),) * 3):
        q = s.leaf(A)
        if q: s.n += 1; return q if s.n <= s.most else None
        best = None
        for ax in range(3):
            a, b = A[ax]
            if b - a <= s.fine: continue
            m = (a + b) // 2; z = [s.leaf(A[:ax] + (e,) + A[ax + 1:], True) for e in ((a, m), (m, b))]; z = max(z) + 1e-3 * sum(z)
            if best is None or z < best[0]: best = (z, ax, m)
        if best is None or s.n >= s.most: return None
        _, ax, m = best; a, b = A[ax]; l = s.run(A[:ax] + ((a, m),) + A[ax + 1:]); r = l and s.run(A[:ax] + ((m, b),) + A[ax + 1:]); return (ax, m, l, r) if r else None
leaves = lambda t: [t] if isinstance(t, dict) else leaves(t[2]) + leaves(t[3])
def t13p(C, ci, hi, EX, UNK, J, most=64):
    if UNK[0] not in 'PZ': return None
    P = P1(C, ci, hi, EX, UNK, J, most); t = P.run(); return dict(tree=t, n=P.n, w=max(q['w'] for q in leaves(t)), value=max(q['D']['value'] for q in leaves(t))) if t else None
def leanp(d, UNK, J, CH, Q, Kd, name, st):
    ro = 'GBT3.roP3 %d' % J if UNK == 'P' else 'GBT3.roZ3 FWSG.%s.C.σ %d' % (CH, J); li = lambda l: '[%s]' % ', '.join(map(str, l)); L = []; n = [0]
    def go(t):
        if isinstance(t, tuple): return '(GBT3.kp3_cut%d (m := %d) %s %s)' % (t[0], t[1], go(t[2]), go(t[3]))
        i = str(n[0]); n[0] += 1; w_ = TB.wname(t['A']); assert TB.std(t['A']); L.extend([TB.bls('tY' + i, t['Y']), TB.bls('tV' + i, t['V']), TB.bls('tR' + i, t['R3']), TB.dat('tD' + i, t['D'])])
        L.extend(['theorem kp%s : GBT3.KP3 (%s) %d FWSG.%s.C T c h %s :=' % (i, Kd, J, CH, TB.pA(t['A'])),
                  "  GBT3.t1_part3 (%s) FWSG.%s.ch.ok okc loc rfl rfl FWSG.Sw.len8 FWSG.K.ts8 (A := %s) (LA := FWSG.WP.MA%s) (LB := FWSG.WP.MB%s) FWSG.WP.MA%s_ok FWSG.WP.MB%s_ok (c' := %s) (h' := %s) (Y := tY%s) (V := tV%s) (R3 := tR%s) (mp := %d) (mq := %d) (w := %d) (m1 := %s) (m2 := %s) (r := %d) (S := %d) (D := tD%s) %s" %
                  (ro, Q, TB.pA(t['A']), w_, w_, w_, w_, TB.z3(t['c2']), TB.z3(t['h2']), i, i, i, t['mp'], t['mq'], t['w'], li(t['m1']), li(t['m2']), t['r'], t['S'], i, ' '.join(['(by decide +kernel)'] * 7))]); return 'kp' + i
    top = go(d['tree']); return L + ['theorem %s : %s :=' % (name, st), '  FWSG.K.ka_of_t1 (GBT3.kp3_all okc rfl %s)' % top]
if __name__ == '__main__':
    import pickle, gzip, time; sys.set_int_max_str_digits(0)
    for f in sys.argv[1:]:
        d = pickle.load(gzip.open(f)); EX = [list(map(int, r)) for r in d['EX']]; B = [b for b in d['boxes'] if str(b['kind']).lower() == 'three' and b['rc'] == 0 and b['C']]; n = []
        for b in B: q = t13p(b['C'], b['ci'], b['hi_'], EX, d['unk'], int(b['J'])); n.append(q and q['n'])
        print(os.path.basename(f), d['unk'], 'three-zero boxes', len(B), 'pass', sum(v is not None for v in n), 'parts', sorted(v for v in n if v), 'ALL' if None not in n else '-', flush=True)
