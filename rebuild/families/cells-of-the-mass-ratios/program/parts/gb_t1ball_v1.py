#!/usr/bin/env python3
"""input 33b, region A1): exact data of the second kill T1 at the three zeros of a box, one disc for all three over the whole box; whole-number copy of the Lean checks of GBT3.t1_three (module GBT3.TriT1V1): rngB, rtB, RO3.t (unknowns P:
t13(C, ci, hi, EX, UNK, J): dict(Y, V, R3, mp, mq, w, m1, m2, S, r, D) or None;  leant(d, ..): the Lean text."""
import sys, os
import fwb1_t1box_v1 as TB, gb_hold3_v1 as H3
T64, Z0, ONE = TB.T64, TB.Z0, TB.ONE; T128 = T64 * T64; nm, root, bml, vpl, wpl, jsT = H3.nm, H3.root, H3.bml, H3.vpl, H3.wpl, H3.jsT
eT = lambda w, m1, m2: w * m1 // T64 + 1 + (w * w * m2 // T128 + 1)
def entries3(UNK, J, Y):
    X = lambda j: (Y[j], ONE if j == J else Y[vpl(J, j)], Z0 if j == J else Y[wpl(J, j)]); p, q = Y[28], Y[29]
    if UNK == 'P': return [], [X(4 + k) for k in range(6)]
    pl = TB.others(int(UNK[1])) + [int(UNK[1])]; px = lambda i, k: TB.PQ.index(tuple(sorted((pl[i], pl[k])))); V = bml(p, q, X(3), X(3)); R = [None] * 6
    for j, i, k in ((4, 0, 1), (5, 0, 2), (6, 1, 2)): R[px(i, k)] = bml(p, q, V, X(j))
    for j, i, k in ((7, 0, 3), (8, 1, 3), (9, 2, 3)): R[px(i, k)] = X(j)
    return list(V), R
def t13(C, ci, hi, EX, UNK, J, val=False):
    if UNK[0] not in 'PZ': return None
    Y = [Z0] * 30
    for j in jsT(UNK, J): Y[j] = TB.ball(C, 30, j)
    M = TB.masses(ci, hi, EX)
    if not M: return None
    mp, mq = nm(Y[28]), nm(Y[29]); w = root(mp, mq); V, R = entries3(UNK, J, Y); m1, m2 = [nm(z[1]) for z in R], [nm(z[2]) for z in R]; rr = [(3 * z[0][2] + 2 * eT(w, a, b) + 1) // 2 for z, a, b in zip(R, m1, m2)]
    if val: return TB.value(dict(ml=M[0], mh=M[1], cr=[z[0][0] for z in R], ci=[z[0][1] for z in R], r=rr))
    D = TB.disc(M, [z[0] for z in R], rr); return D and dict(Y=Y, V=V, R3=[b for z in R for b in z], mp=mp, mq=mq, w=w, m1=m1, m2=m2, S=1 << 40, r=3, D=D)
def leant(d, UNK, J, CH, Q, name, st):
    ro = 'GBT3.roP3 %d' % J if UNK == 'P' else 'GBT3.roZ3 FWSG.%s.C.σ %d' % (CH, J); li = lambda l: '[%s]' % ', '.join(map(str, l))
    return [TB.bls('tY', d['Y']), TB.bls('tV', d['V']), TB.bls('tR', d['R3']), TB.dat('tD', d['D']), 'theorem %s : %s :=' % (name, st),
            '  FWSG.K.ka_of_t1 (GBT3.t1_three (%s) FWSG.%s.ch.ok okc loc rfl (Y := tY) (V := tV) (R3 := tR) (mp := %d) (mq := %d) (w := %d) (m1 := %s) (m2 := %s) (r := %d) (S := %d) (D := tD) %s)' % (ro, Q, d['mp'], d['mq'], d['w'], li(d['m1']), li(d['m2']), d['r'], d['S'], ' '.join(['(by decide +kernel)'] * 6))]
if __name__ == '__main__':   # gb_t1ball_v1.py CELL.pkl.gz ..: which of the two kills by balls passes at the boxes with three zeros
    import pickle, gzip, time; sys.set_int_max_str_digits(0)
    for f in sys.argv[1:]:
        d = pickle.load(gzip.open(f)); 
        if d['EX'] is None: print(os.path.basename(f), 'flat', flush=True); continue
        EX = [list(map(int, r)) for r in d['EX']]; B = [b for b in d['boxes'] if str(b['kind']).lower() == 'three' and b['rc'] == 0 and b['C']]; n = [0, 0, 0, 0]; bad = []
        for b in B:
            a = (b['C'], b['ci'], b['hi_'], EX, d['unk'], int(b['J'])); h, t = H3.hold3(*a) is not None, t13(*a) is not None; n[0] += h; n[1] += t; n[2] += h or t
            if not (h or t): bad.append(b['number'])
        print('%s\t%s\tthree-zero boxes %d\tHOLD %d\tT1 %d\teither %d\t%s\tleft %s' % (os.path.basename(f).replace('.pkl.gz', ''), d['unk'], len(B), n[0], n[1], n[2], 'ALL' if n[2] == len(B) else '-', bad[:8]), flush=True)
