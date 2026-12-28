import sys, os, math, cmath; sys.dont_write_bytecode = True; sys.path[:0] = [os.path.dirname(os.path.abspath(__file__))]
from fractions import Fraction as Q
import ea_rtx_v1 as RX, ea_hom_v8 as H8, ea_side_v1 as E, ea_half_v1 as EH, arc_fill_v2 as AF
from ea_side_v1 import ONE
from p_prog_v1 import SG
def sideE(X, neg):
    n, w = AF.fill(X['D'], X['T'][:6], X['R'], RX.SGN[X['cls']], neg)
    if n is None: return None, 'exact arc root%d' % (2 * w[0] + (1 if w[1] else 0))
    return dict(R=n, win=min(min(r['room']) for r in n.values())), None
def arcwin(TT, neg):
    A, ef, ee = TT.envs(); pr = H8.prg(TT.cls)
    try: fl = E.frun(A, pr.ins, ef)
    except AssertionError: return -9.
    t1, t2 = max(0., (TT.box[4] - TT.box[5]) / ONE), (TT.box[4] + TT.box[5]) / ONE; D = {n: H8.disc(fl[i]) for n, i in zip(RX.NMS, RX.REG)}; sn = -1 if neg else 1; sg = SG[TT.cls][4]; h1, h2 = math.sqrt(t1), math.sqrt(t2); hc, hr = sn * (h1 + h2) / 2, (h2 - h1) / 2
    U = {n: abs(c) + e for n, (c, e) in D.items()}; hw = lambda c, e: math.asin(e / abs(c)) if e < .3 * abs(c) else 9.
    S4, eS = hc * D['sM'][0] + D['mu5'][0], hr * U['sM'] + abs(hc) * D['sM'][1] + D['mu5'][1]; aS = hw(S4, eS); a = {n: hw(*D[n]) for n in ('d', 'x3', 'Hk', 'm5', 'K', 'Om', 'E0h')}
    if aS > 1 or max(a.values()) > 1: return -9.
    q1, q2 = t1 ** (2 / 3), t2 ** (2 / 3); qc, qr = (q1 + q2) / 2, (q2 - q1) / 2; k1, k2 = t1 * h1, t2 * h2; kc, kr = sg * sn * (k1 + k2) / 2, (k2 - k1) / 2; tc, tr = sg * (t1 + t2) / 2, (t2 - t1) / 2; best = 9.
    M, aM = S4 * S4 * D['d'][0], 2 * aS + a['d']; P, aP = sn * D['E0h'][0] * S4.conjugate(), a['E0h'] + aS; mu = cmath.phase(M)
    for z in H8.OM:
        G, eG = (1 + qc) * (qc + z), qr * (2 + 2 * qc + 2 * qr + 1); zz, ez = qc * qc - z, 2 * qc * qr + qr * qr; A0 = cmath.sqrt(G); eA = eG / max(1e-9, abs(A0))
        for s in (1, -1):
            g, eg = G * s * A0 - tc, abs(G) * eA + abs(A0) * eG + eG * eA + tr; B, eB = D['mY'][0] * g - kc * D['YMh'][0], D['mY'][1] * (abs(g) + eg) + abs(D['mY'][0]) * eg + kr * U['YMh'] + abs(kc) * D['YMh'][1]; w = [hw(B, eB), hw(G, eG), hw(zz, ez)]
            if max(w) > 1: return -9.
            N = zz * B * D['x3'][0] * D['Hk'][0] * (G * D['m5'][0] * D['K'][0] * D['Om'][0] ** 2).conjugate() * S4.conjugate(); Qz = (N / abs(N)) ** 2 * D['d'][0].conjugate(); aQ = 2 * (sum(w) + a['x3'] + a['Hk'] + a['m5'] + a['K'] + 2 * a['Om'] + aS) + a['d']; r = -9.
            for j in range(3):
                ro = (mu + 2 * math.pi * j) / 3; f = [(cmath.phase(v) - ro) % (2 * math.pi) for v in (P, Qz)]
                if max(f) < 2 * math.pi / 3: r = min(min(v, 2 * math.pi / 3 - v) - e - aM / 3 for v, e in zip(f, (aP, aQ)))
            best = min(best, r)
    return best
def lean_ne(n): return AF.lean(n['R'])
