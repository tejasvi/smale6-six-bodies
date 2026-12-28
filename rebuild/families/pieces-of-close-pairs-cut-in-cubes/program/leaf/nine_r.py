"""The leaf on nine numbers: tests, helping numbers, and its Lean text (lean_leaf)."""
import os, sys, math, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from frontq import *
from leafr import buildR
from leafs import leanES
from leaft import buildRUT, lvH, leanHK
IDX = {tuple(m): i for i, m in enumerate(MON)}; KEYS = ('r2', 'r3', 's', 'a2', 'E', 'D', 'R12', 'R13', 'R23')
FIRST = 'T'
HEAD = 'import EKSZ.UseV5\nset_option autoImplicit false\nset_option maxRecDepth 1000000\nset_option Elab.async false\nopen EBLeaf.Fine EBFront.Fine\n'
def pl(m):
    xs, ys, r = [0] * 35, [0] * 35, int(m[2])
    for P, z in ((m[0], xs), (m[1], ys)):
        k = 0
        for e, v in P:
            e = tuple(e); v = int(v)
            if e in IDX: z[IDX[e]] += v
            else: k += abs(v)
        r = max(r, int(m[2]) + k)
    return xs, ys, r
def ys(raw): return [pl(m) for m in raw]
def tb(p): return tube(cut0(p[0]), cut0(p[1]), 2 * p[2])
def front9(T, side, X=None):
    v = {k: vals(np.array(t.poly())) for k, t in T.items()}; D = {}
    def iv(t, y, k):
        w = free(1 / y); D[k] = w; i = inv(t, w)
        if not i.ok: raise Bad('inverse ' + k)
        return i
    r2, r3, s, a2, E, Dd = [T[k] for k in ('r2', 'r3', 's', 'a2', 'E', 'D')]; mi = lambda z: T4(-z.y, z.x, z.m, z.r, z.ok); it = mi(cub(s)); vt = 1j * v['s'] ** 3
    PP = ONE.add(it).mul(iv(ONE.sub(it), 1 - vt, 'c')); ia = iv(a2, v['a2'], 'ia'); x2 = ia.mul(ia); i3 = iv(r3, v['r3'], 'i3'); a3 = PP.add(r2.mul(a2)).mul(i3).neg(); x3 = ONE.add(r2.mul(x2)).mul(i3).neg()
    if X is None: sg = (lambda z: z) if side > 0 else (lambda z: z.neg()); X = [sg(E.mul(T['R12'])), sg(Dd.mul(T['R13'])), sg(E.mul(Dd).mul(T['R23']))]
    d12, d13, d23 = X; w12, w13, w23 = [vals(np.array(t.poly())) for t in X]; va3 = -((1 + vt) / (1 - vt) + v['r2'] * v['a2']) / v['r3']; vx2 = 1 / v['a2'] ** 2; vx3 = -(1 + v['r2'] * vx2) / v['r3']
    A2, A3 = a2.mul(a2), a3.mul(a3); ie, jf = iv(E, v['E'], 'ne'), iv(Dd, v['D'], 'nf'); y2, y3 = A2.mul(ie.mul(ie)), A3.mul(jf.mul(jf)); nu = cub(d12).mul(A2.sub(ONE)).sub(cub(d13).mul(A3.sub(ONE))).add(cub(d23).mul(A3.sub(A2))); D53 = cub(E).sub(cub(Dd))
    u2, u3 = r2.mul(cub(d12)), r3.mul(cub(d13)); Sm = u2.mul(ONE.sub(x2)).add(u3.mul(ONE.sub(x3))); nv = w12 ** 3 * (v['a2'] ** 2 - 1) - w13 ** 3 * (va3 ** 2 - 1) + w23 ** 3 * (va3 ** 2 - v['a2'] ** 2)
    den = nu.add(Sm.mul(D53)); y = nv + (v['r2'] * w12 ** 3 * (1 - vx2) + v['r3'] * w13 ** 3 * (1 - vx3)) * (v['E'] ** 3 - v['D'] ** 3); w = free(1 / np.where(np.abs(y) > 1e-7, y, 1e-7)); idn = inv(den, w); D['nd'] = w; m1, m5 = D53.mul(idn), nu.mul(idn)
    if not (idn.ok and m1.nmOK and m5.nmOK): m1 = m5 = None
    L = dict(r2=r2, r3=r3, m1=m1, m5=m5, x2=x2, x3=x3, sY=u2.mul(x2.sub(y2)).add(u3.mul(x3.sub(y3))), y2=y2, y3=y3, d12=d12, d13=d13, d23=d23, d25=E, d35=Dd, X23=x2.sub(x3), Y23=y2.sub(y3), a2=a2, a3=a3, rho=mi(s))
    bad = [k for k, t in L.items() if t is not None and not t.nmOK]
    if bad: raise Bad('letters ' + ' '.join(bad))
    return L, D
def axis(T):
    w = np.zeros(3)
    for k in ('E', 'D', 'R12', 'R13', 'R23', 'd1', 'd2', 'd3'):
        if k not in T: continue
        p = np.array(T[k].poly())
        for i, m in enumerate(MON):
            if sum(m):
                for a in range(3): w[a] += abs(p[i]) * m[a] / sum(m) / max(abs(p[0]), 1e-9)
    return int(np.argmax(w))
def close(L):
    L1 = lvH(L); d, m = mass(L1)
    if d is not None: return 'EBFm%.2f' % m, 'M', d
    why = []; near = L['m1'] is None
    if not near: p = L['m1'].poly(); near = abs(p[0]) <= 1.5 * (sum(abs(x) for x in p[1:]) + L['m1'].r / S50)
    if FIRST == 'R' and not near:
        try: H, Es, C = buildQ(L, False, False); return 'EBF%.2f' % min(x[1] for E in Es for x in E['s']), 'V', (H, Es)
        except (Bad, np.linalg.LinAlgError, OverflowError) as e: why.append(str(e)[:30])
    try:
        X = buildRUT(L, False, False, FIRST, L1); ER = X[1]; EZ = X[3] + X[5]
        return ('EBR%.2f' % min(x[1] for E in ER for x in E['s']) if not EZ else 'EBT%d:%.1f' % (len(EZ), min(x[3] for E in EZ for x in E['s']))), 'R', X
    except (Bad, np.linalg.LinAlgError, OverflowError) as e: why.append(str(e)[:120])
    if FIRST != 'R' and not near:
        try: H, Es, C = buildQ(L, False, False); return 'EBF%.2f' % min(x[1] for E in Es for x in E['s']), 'V', (H, Es)
        except (Bad, np.linalg.LinAlgError, OverflowError) as e: why.append(str(e)[:30])
    raise Bad(('near ' if near else '') + ' / '.join(why))
ERR = (Bad, np.linalg.LinAlgError, OverflowError, ZeroDivisionError)
def tubes9(raw): return {k: tb(pl(m)) for k, m in zip(KEYS, raw)}
def spread(t):
    p = np.abs(np.array(t.poly())); w = np.zeros(3)
    for q, m in zip(p, MON):
        if sum(m): w += q * np.array(m) / sum(m)
    return w / max(p[0], 1e-9)
FAIL = {'inverse c': ('s',), 'inverse ia': ('a2',), 'inverse i3': ('r3',), 'inverse ne': ('E',), 'inverse nf': ('D',)}
def axf(T, e, L):
    ks = FAIL.get(e); X = T
    if ks is None and L is not None: X = lvH(L); ks = ('m1', 'm5', 'x3', 'y3', 'd12', 'd13', 'd23')
    if ks is None: ks = [k for k in ('r3', 'a2', 'E', 'D', 'R12', 'R13', 'R23', 'd1', 'd2', 'd3') if k in T]
    w = sum(spread(X[k]) for k in ks); return int(np.argmax(np.where(np.isfinite(w), w, 0)))
def closeT(T, side, X=None):
    L = None
    try: L = front9(T, side, X)[0]; return True, close(L)[0], None
    except ERR as e: return False, 'open ' + str(e).replace(' ', '_')[:60], axf(T, str(e), L)
def n12raw(raw, side): return closeT(tubes9(raw), side)
def n12(num, side):
    T = {k: tb(pl(m)) for k, m in zip(('r2', 'r3', 's', 'a2', 'E', 'D', 'd1', 'd2', 'd3'), num)}; sg = (lambda z: z) if side > 0 else (lambda z: z.neg())
    return closeT(T, side, [sg(T['d1']), sg(T['d2']), sg(T['d3'])])
def lean_leaf(raw, side, name):
    Y = ys(raw); T = {k: tb(p) for k, p in zip(KEYS, Y)}
    try: L, D = front9(T, side); word, kind, X = close(L)
    except ERR as e: return None, 'open ' + str(e)
    lf = 'true' if side < 0 else 'false'; pp = lambda p: '{ x := [%s], y := [%s], r := %d }' % (', '.join(sin(v) for v in cut0(p[0])), ', '.join(sin(v) for v in cut0(p[1])), p[2])
    o = 'def %s_P : EKNN.N9 where\n' % name + ''.join('  %s := %s\n' % (k, pp(p)) for k, p in zip(KEYS, Y)); o += 'def %s_D : EKNN.ND where\n' % name + ''.join('  %s := %s\n' % (k, pkn(D[k])) for k in ('c', 'ia', 'i3', 'ne', 'nf', 'nd'))
    st = 'theorem %s (sl : Int) : SG54LF.LeafF %s sl (EKNN.ysN %s_P) := ' % (name, lf, name); out = 'EKNN.outN %s_P %s_D %s' % (name, name, lf)
    if kind == 'M': return o + 'theorem %s_k : EKSZ.masH (%s) %s = true := by decide +kernel\n' % (name, out, leanPQ(1, 0, X)) + st + 'EKNN.leafF_MH %s_k\n' % name, word
    if kind == 'V':
        H, Es = X; o += 'def %s_H : HL where\n%s' % (name, leanHL(H)) + ''.join('def %s_E%d : EV where\n%s' % (name, i, leanEV(E)) for i, E in enumerate(Es)); es = '[%s]' % ', '.join('%s_E%d' % (name, i) for i in range(len(Es)))
        return o + 'theorem %s_k : leafL (%s) %s_H.T false false %s = true := by decide +kernel\n' % (name, out, name, es) + st + 'EKNN.leafF_V %s_k (by decide +kernel)\n' % name, word
    DR, ER, DU, EU, DT, ET = X; er = '[%s]' % ', '.join('⟨%s_E%d, %d⟩' % (name, E['z'], E['j']) for E in ER); es, eh = ['[%s]' % ', '.join('%s_S%d' % (name, E['z']) for E in Z) for Z in (EU, ET)]; h, k, g = 'EKSZ.H0', 'EKSZ.K1', 'EKSZ.K1'
    if ER: h = name + '_H'; o += 'def %s : HL where\n%s' % (h, leanHL(DR)) + ''.join('def %s_E%d : EV where\n%s' % (name, E['z'], leanEV(E)) for E in ER)
    if EU: k = name + '_K'; o += 'def %s : EKSZ.HK where\n%s' % (k, leanHK(DU))
    if ET: g = name + '_G'; o += 'def %s : EKSZ.HK where\n%s' % (g, leanHK(DT))
    o += ''.join('def %s_S%d : EKSZ.ES where\n%s' % (name, E['z'], leanES(E)) for E in EU + ET)
    return o + 'theorem %s_k : EKSZ.leafRWT (%s) %s %s %s false false %s %s %s = true := by decide +kernel\n' % (name, out, h, k, g, er, es, eh) + st + 'EKNN.leafF_RUT %s_k (by decide +kernel)\n' % name, word
