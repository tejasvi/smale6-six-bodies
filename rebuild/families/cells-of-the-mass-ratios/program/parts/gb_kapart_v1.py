#!/usr/bin/env python3
"""input 33b, region A1): exact data of EITHER KILL at the three zeros of a box, PART BY PART (cuts at sixteenths of the half widths): on every part HOLD by balls (GBT3.hold_part3) or T1 by balls (GBT3.t1_part3, kap_of_t1);
whole-number copy of the Lean checks of module GBT3.TriPartV1.  kap(C, ci, hi, EX, UNK, J, most): dict(tree, n, nH, nT) or None;  leank(..): the Lean text."""
import sys, os
import fwb1_t1box_v1 as TB, gb_hold3_v1 as H3, gb_t1ball_v1 as TBL
T64, Z0 = TB.T64, TB.Z0; T128 = T64 * T64; nm, root, jsT, eT = H3.nm, H3.root, H3.jsT, TBL.eT
class KP:
    def __init__(s, C, ci, hi, EX, UNK, J, most=64, fine=2):
        s.C, s.c, s.h, s.EX, s.UNK, s.J, s.most, s.fine, s.n = C, [int(v) for v in ci], [int(v) for v in hi], EX, UNK, J, most, fine, 0; s.js = jsT(UNK, J); s.D = {j: (TB.digs(C['cen_st'][j][0][0]), TB.digs(C['cen_st'][j][0][1])) for j in s.js}; s.pl = [0, 1, 2, 3] if UNK == 'P' else TB.others(int(UNK[1])) + [int(UNK[1])]
    def leaf(s, A):
        """(data or None, score): score > 0 = a kill passes"""
        W = TB.weights(A); Y = [Z0] * 30
        for j in s.js: a, ra = TB.rgw(W, s.D[j][0], int(s.C['rinN'][j])); b, rb = TB.rgw(W, s.D[j][1], int(s.C['rinN'][30 + j])); Y[j] = (a, b, max(ra, rb))
        lo = [(16 * c + h * a[0]) // 16 for c, h, a in zip(s.c, s.h, A)]; hi = [-(-(16 * c + h * a[1]) // 16) for c, h, a in zip(s.c, s.h, A)]; c2 = [(l + u) // 2 for l, u in zip(lo, hi)]; h2 = [max(c - l, u - c) for c, l, u in zip(c2, lo, hi)]; ms = TB.masses(c2, h2, s.EX, r=3, S=T64)
        if not ms: return None, -99.
        M = []
        for i in range(4): l, u = ms[0][s.pl[i]], ms[1][s.pl[i]]; a = (l + u) // 2; M.append((a, 0, max(a - l, u - a)))
        mp, mq = nm(Y[28]), nm(Y[29]); w = root(mp, mq); P = H3.parts(s.UNK, s.J, Y, M); m1, m2 = nm(P[1]), nm(P[2]); e = w * m1 // T64 + 1 + (w * w * m2 // T128 + 1); T0, S = P[0], P[3]
        rooms = [c_ * (S[0] - S[2]) + (p * T0[0] - q * T0[1]) - b * e - (abs(p) + abs(q)) * T0[2] for c_, p, q, b in H3.F3]; sc = min(r / (c_ * max(1, S[0] - S[2])) for r, (c_, p, q, b) in zip(rooms, H3.F3)); base = dict(A=A, Y=Y, c2=c2, h2=h2, mp=mp, mq=mq, w=w, r=3)
        if min(rooms) > 0: return dict(base, k='H', M=M, W=P, m1=m1, m2=m2, ml=ms[0], mh=ms[1], S=T64), sc
        M4 = TB.masses(c2, h2, s.EX); V, R = TBL.entries3(s.UNK, s.J, Y); n1, n2 = [nm(z[1]) for z in R], [nm(z[2]) for z in R]; rr = [(3 * z[0][2] + 2 * eT(w, a, b) + 1) // 2 for z, a, b in zip(R, n1, n2)]
        D = TB.disc(M4, [z[0] for z in R], rr)
        if D: return dict(base, k='T', V=V, R3=[b for z in R for b in z], m1=n1, m2=n2, S=1 << 40, D=D), 1. - D['value']
        v = TB.value(dict(ml=M4[0], mh=M4[1], cr=[z[0][0] for z in R], ci=[z[0][1] for z in R], r=rr)); return None, max(sc, 1. - v)
    def run(s, A=((-16, 16),) * 3, q=None):
        q, _ = q if q else s.leaf(A)
        if q: s.n += 1; return q if s.n <= s.most else None
        best = None
        for ax in range(3):
            a, b = A[ax]
            if b - a <= s.fine: continue
            m = (a + b) // 2; z = [s.leaf(A[:ax] + (e,) + A[ax + 1:]) for e in ((a, m), (m, b))]; v = min(x[1] for x in z) + 1e-3 * sum(min(1., x[1]) for x in z)
            if best is None or v > best[0]: best = (v, ax, m, z)
        if best is None or s.n >= s.most: return None
        _, ax, m, z = best; a, b = A[ax]; l = s.run(A[:ax] + ((a, m),) + A[ax + 1:], z[0]); r = l and s.run(A[:ax] + ((m, b),) + A[ax + 1:], z[1]); return (ax, m, l, r) if r else None
leaves = lambda t: [t] if isinstance(t, dict) else leaves(t[2]) + leaves(t[3])
def kap(C, ci, hi, EX, UNK, J, most=64):
    if UNK[0] not in 'PZ': return None
    P = KP(C, ci, hi, EX, UNK, J, most); t = P.run()
    if not t: return None
    L = leaves(t); return dict(tree=t, n=P.n, w=max(q['w'] for q in L), nH=sum(q['k'] == 'H' for q in L), nT=sum(q['k'] == 'T' for q in L))
def leank(d, UNK, J, CH, Q, Kd, name, st):
    sg = 'FWSG.%s.C.σ' % CH; rt = 'GBT3.rtP %d' % J if UNK == 'P' else 'GBT3.rtZ %s %d' % (sg, J); ro = 'GBT3.roP3 %d' % J if UNK == 'P' else 'GBT3.roZ3 %s %d' % (sg, J); li = lambda l: '[%s]' % ', '.join(map(str, l)); n = [0]; L = []
    odd = sorted({q['A'] for q in leaves(d['tree']) if not TB.std(q['A'])}); L += TB.lean_w(odd, 'WQ')[:-1] if odd else []
    def go(t):
        if isinstance(t, tuple): return '(GBT3.kap_cut%d (m := %d) %s %s)' % (t[0], t[1], go(t[2]), go(t[3]))
        i = str(n[0]); n[0] += 1; w_ = TB.wname(t['A']); nq = 'FWSG.WP' if TB.std(t['A']) else 'WQ'; L.append(TB.bls('tY' + i, t['Y']))
        hd = "FWSG.%s.ch.ok okc loc rfl rfl FWSG.Sw.len8 FWSG.K.ts8 (A := %s) (LA := %s.MA%s) (LB := %s.MB%s) %s.MA%s_ok %s.MB%s_ok (c' := %s) (h' := %s) (Y := tY%s)" % (Q, TB.pA(t['A']), nq, w_, nq, w_, nq, w_, nq, w_, TB.z3(t['c2']), TB.z3(t['h2']), i); dk = ' '.join(['(by decide +kernel)'] * 7); hdr = 'theorem kp%s : GBT3.KAP (%s) %d FWSG.%s.C T c h %s :=' % (i, Kd, J, CH, TB.pA(t['A']))
        if t['k'] == 'H':
            D = dict(ml=t['ml'], mh=t['mh'], cr=[], ci=[], r=[], d=0, a=0, c=[], md=[], lo=[], up=[], v=[], ls=0, ua=0, C1=0, C2=0); L.extend([TB.bls('tM' + i, t['M']), TB.bls('tW' + i, t['W']), TB.dat('tD' + i, D), hdr])
            L.append('  GBT3.hold_part3 (%s) %s (Mb := tM%s) (W := tW%s) (mp := %d) (mq := %d) (w := %d) (m1 := %d) (m2 := %d) (r := %d) (S := %d) (D := tD%s) %s' % (rt, hd, i, i, t['mp'], t['mq'], t['w'], t['m1'], t['m2'], t['r'], t['S'], i, dk))
        else:
            L.extend([TB.bls('tV' + i, t['V']), TB.bls('tR' + i, t['R3']), TB.dat('tD' + i, t['D']), hdr])
            L.append('  GBT3.kap_of_t1 (GBT3.t1_part3 (%s) %s (V := tV%s) (R3 := tR%s) (mp := %d) (mq := %d) (w := %d) (m1 := %s) (m2 := %s) (r := %d) (S := %d) (D := tD%s) %s)' % (ro, hd, i, i, t['mp'], t['mq'], t['w'], li(t['m1']), li(t['m2']), t['r'], t['S'], i, dk))
        return 'kp' + i
    top = go(d['tree']); return L + ['theorem %s : %s :=' % (name, st), '  GBT3.kap_all okc rfl %s' % top]
if __name__ == '__main__':
    import pickle, gzip, time; sys.set_int_max_str_digits(0)
    for f in sys.argv[1:]:
        d = pickle.load(gzip.open(f)); t0 = time.time()
        if d['EX'] is None: print(os.path.basename(f), 'flat'); continue
        EX = [list(map(int, r)) for r in d['EX']]; B = [b for b in d['boxes'] if str(b['kind']).lower() == 'three' and b['rc'] == 0 and b['C']]; o = [kap(b['C'], b['ci'], b['hi_'], EX, d['unk'], int(b['J'])) for b in B]
        print(os.path.basename(f).replace('.pkl.gz', ''), d['unk'], 'three-zero boxes', len(B), 'pass', sum(x is not None for x in o), 'ALL' if all(o) else '-', 'parts HOLD', sum(x['nH'] for x in o if x), 'T1', sum(x['nT'] for x in o if x), 'most', max([x['n'] for x in o if x], default=0), '%.0f s' % (time.time() - t0), flush=True)
