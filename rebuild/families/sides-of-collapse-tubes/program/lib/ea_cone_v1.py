import sys, os, json, math, time; sys.dont_write_bytecode = True; sys.set_int_max_str_digits(0); sys.path[:0] = [os.path.dirname(os.path.abspath(__file__))]
import numpy as np
import ea_side_v1 as E, ea_half_v1 as EH, ea_progn_v1 as PN
from ea_prog_v1 import T, R, pre, suf0
from ea_side_v1 import ONE
SRC = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'ea_progn_v1.py')).read(); a_ = SRC.index('def sufN(T_):'); b_ = SRC.index('    W2 = N(', a_); exec(SRC[a_:b_].replace('def sufN(T_):', 'def sufX(T_):') + '''    W1 = q_['W1']; W2 = N('W2', a23 * q_['sa2'] * (q_['T'] - q_['Ieps'])); W = N('Om', W1 - W2); iw = inv('iw', W); W3 = N('W3', -(be2 * be * q_['sa3'] * (q_['T'] - q_['Ieps3'])))
    n12k, n13k, n25k, n35k = N('n12k', -(V2k * s1o)), N('n13k', -(V3k * s2o)), N('n25k', (V2k - V5k) * iy2), N('n35k', (V3k - V5k) * iy3)
    def cub(nm, x, n): xk = N('x' + nm, x * K); return N('c' + nm, (xk + n) * (5 * (xk * xk) - 2 * (xk * n) + 5 * (n * n)))
    c12k, c13k, c23k, c25k, c35k = cub('12k', x_12, n12k), cub('13k', x_13, n13k), cub('23k', x_23, n23k), cub('25k', x_25, n25k), cub('35k', x_35, n35k)
    TTk = N('TTk', q * (u * (D1 * c12k + C * (D2 * c13k)) + C * (D3 * c23k)) + p * (d25 * c25k + C * (d35 * c35k) - 5 * (u * (V5k * V5k * V5k))))
    G0 = N('G0', 3 * (C * (C * (W2 * a22) + W3 * be2))); KH = N('KH', K * Hh); Xn = N('Xn', x3 * iu * (G0 * (K * KH) - W * TTk)); c2n = N('c2n', W2 * (q * Y1k) - W1 * Y2h)
    NY = N('NumY', q * YM * Xn + (2 * (W * iMh * V5k) + c2n) * KH); s4 = N('s4', (1 + u + C) * q + p)
    NB = N('NumB', 12 * (q * (YQ * Xn)) + 24 * (q * (W * iMh * (p * V5h + V2k + C * V3k)) * KH) + 12 * (s4 * c2n * KH) - 4 * (q * (u * W1 + W2 + C * W3) * (KH * Hh)))
    PYh = N('PYh', q * (P1 * A2 + C * (P2 * A3)) + p); return T_
''')
def buildX(cls, sd):
    t = T(); n0 = pre(t, cls, sd); suf0(t); t.n1 = len(t.ins); sufX(t); return t, n0
PRX = {}
def prx(cls, sd):
    if (cls, sd) not in PRX: PRX[cls, sd] = buildX(cls, 1 - 2 * sd)[0]
    return PRX[cls, sd]
UP = ('u', 'iu', 'C', 'a2', 'be', 'x3', 'iw', 'A2', 'A3', 'dm', 'Nn', 'iMh', 'Kr', 'Hh', 'YM', 'YQ', 'PYh', 'NumB'); LO = ('dm', 'Nn', 'iMh', 'Kr', 'Hh', 'YM', 'NumY')
def numbers(U, L, tH, th):

    N = dict(tH=tH, th=th, u=U['u'], iu=U['iu'], C=U['C'], a2=U['a2'], be=U['be'], x3=U['x3'], iw=U['iw'], A2=U['A2'], A3=U['A3'], mm=U['Nn'] / L['dm'], M2=U['dm'] / L['iMh'], PY=U['PYh'] / L['dm'], Y1=U['dm'] * U['YM'] / L['iMh'], Yq=U['YQ'] / L['iMh'], H=U['Hh'] / (L['Kr'] * L['dm']),
             iM=U['iMh'] / L['dm'], m=12 * L['Nn'] * L['NumY'] / (28 * U['dm'] * U['Kr'] * U['Hh'] ** 2), Bn=U['NumB'] / (L['Kr'] * L['Hh'] ** 2 * L['dm']))
    return N, dict(mL=L['Nn'] / U['dm'], YL=L['dm'] * L['YM'] / U['iMh'], HL=L['Hh'] / (U['Kr'] * U['dm']))
def cone(N, L, T0=0.):

    th, tH = N['th'], N['tH']; W, q = 1 + th ** 2, 1 - th ** 4; Md = N['u'] + N['a2'] ** 3 + N['C'] * N['be'] ** 3; Mx = N['u'] + N['a2'] + N['C'] * N['be']; X1 = tH * (2 * th ** 4 + 3 * th ** 2 + 1) + th ** 4 + 3 * th ** 2 + 2
    L3 = q ** 2 * (q ** 2 * 28 * N['m'] - tH * N['Bn']) - tH * 4 * W ** 2 * Md * X1; K2 = 12 * N['mm'] * W ** 5 * Md * (th ** 5 + 1); Kb = (th ** 4 + 1) * (W ** 3 * N['mm'] * N['Y1'] + tH * N['Yq']) * N['x3'] * N['iu'] * N['H'] * N['iw'] ** 2 / q
    K10 = 12 * W ** 4 * (tH * W * Mx * (N['M2'] * N['PY']) + (N['a2'] * N['A2'] + N['C'] * N['be'] * N['A3']) * (tH * th ** 2 + 1)); K00 = 12 * W ** 4 * tH * N['Yq'] * Mx
    KL = q * (q ** 2 * L['mL'] * L['YL'] - tH * N['Yq']) * L['HL'] / (N['be'] ** 2 * N['u'] * ((tH + 1) * (1 + N['a2'] ** 3)) ** 2 * W ** 2)
    if L3 <= 0: return None, 'L3 %.2g of %.2g' % (L3, 28 * N['m'])
    if KL <= 0: return None, 'KbL'
    f = lambda r: K2 / r + (Kb * K10 / r ** 2 + Kb * K00 / r ** 3) * N['iM'] - L3; g = lambda r: N['M2'] * r ** 3 * (W * th ** 3 * r + N['mm'] * W ** 3) - KL ** 3
    def root(h, inc):
        lo, hi = -60., 60.
        for _ in range(200):
            m = (lo + hi) / 2
            if (h(10 ** m) > 0) == inc: hi = m
            else: lo = m
        return lo if inc else hi
    a, b = root(f, False), root(g, True); return b - a, (a, b)
def side(TT, sd, t0u=None):
    A, ef, _ = TT.envs(); pr = prx(TT.cls, sd); nm = {n: i for i, n in pr.names.items()}
    try: fl = E.frun(A, pr.ins, ef)
    except AssertionError as e: return None, str(e)[:40]
    U = {n: fl[nm[n]].mag() for n in UP}; L = {}
    for n in LO:
        v = EH.best(fl[nm[n]])[0]
        if v <= 0: return None, 'low %s %.2g' % (n, v / max(abs(fl[nm[n]].c0()), 1e-300))
        L[n] = v
    tH = (TT.box[4] + TT.box[5]) / ONE; th = tH ** (1 / 3) * 1.0000001; N, L_ = numbers(U, L, tH, th); return cone(N, L_)
def job_(a): return job(a)
if __name__ == '__main__':
    import subprocess, ea_piece_v1 as P
    t = prx('mix1', 0); print('instructions', len(t.ins)); F = subprocess.run(['zstdcat', sys.argv[1]], capture_output=True).stdout; mx = int(sys.argv[2]); cnt = [0, 0, 0, 0]; t0 = time.time()
    def rec_(T0, sd, box, st):
        Pp = P.sub(T0, box); st['n'] += 1; Af, ef, ee = Pp.envs()
        if EH.phase(E, Pp, sd, Af, ef, ee)[0]: st['ph'] += 1; return True
        r, w = side(Pp, sd)
        if r is not None and r > .02: st['co'] += 1; st['room'].append(r); return True
        st['why'] = w if r is None else 'room %.2f' % r
        if st['n'] > mx or min(box[1] / T0.box[1], box[3] / T0.box[3]) < 2 ** -7: return False
        ww, rad = P.weights(Pp, sd); ax = max(range(3), key=lambda i: ww[i] if box[2 * i + 1] % 2 == 0 else -1); c, h = box[2 * ax], box[2 * ax + 1] // 2
        for s in (-1, 1):
            b = list(box); b[2 * ax], b[2 * ax + 1] = c + s * h, h
            if not rec_(T0, sd, b, st): return False
        return True
    import multiprocessing as mp
    def job(a):
        l, sd = a; TT = E.Tube(json.loads(l)); st = dict(n=0, ph=0, co=0, room=[], why='')
        try: ok = rec_(TT, sd, TT.box, st)
        except AssertionError as e: ok = False; st['why'] = 'assert ' + str(e)[:60]
        return ok, ' '.join(map(str, (TT.name, 'AB'[sd], TT.cls, 'CLOSED' if ok else 'OPEN', 'phase %d cone %d tests %d' % (st['ph'], st['co'], st['n']), 'room %.2f' % min(st['room']) if st['room'] else '', '' if ok else st['why'])))
    globals()['job'] = job
    with mp.get_context('fork').Pool(int(sys.argv[3])) as pl:
        for ok, m in pl.imap(job_, [(l, sd) for l in F.split(b'\n') if l.strip() for sd in (0, 1)]): cnt[ok] += 1; print(m, flush=True)
    print('closed %d open %d, %.0f s' % (cnt[1], cnt[0], time.time() - t0))
