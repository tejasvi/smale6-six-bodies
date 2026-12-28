"""The leaf cut in intervals of a mass ratio."""
import os, sys, numpy as np
from nine_r import *
import nine_r as NR
from frontq import mass, leanPQ, leanHL, leanEV, sin, pkn
MAXN = int(os.environ.get('RN', '16')); STEP = float(os.environ.get('RSTEP', '1.05'))
def front(T, side):
    v = {k: vals(np.array(t.poly())) for k, t in T.items()}; D = {}
    def iv(t, y, k):
        w = free(1 / y); D[k] = w; i = inv(t, w)
        if not i.ok: raise Bad('inverse ' + k)
        return i
    r2, r3, s, a2, E, Dd = [T[k] for k in ('r2', 'r3', 's', 'a2', 'E', 'D')]; mi = lambda z: T4(-z.y, z.x, z.m, z.r, z.ok); it = mi(cub(s)); vt = 1j * v['s'] ** 3
    PP = ONE.add(it).mul(iv(ONE.sub(it), 1 - vt, 'c')); ia = iv(a2, v['a2'], 'ia'); x2 = ia.mul(ia); i3 = iv(r3, v['r3'], 'i3'); a3 = PP.add(r2.mul(a2)).mul(i3).neg(); x3 = ONE.add(r2.mul(x2)).mul(i3).neg()
    sg = (lambda z: z) if side > 0 else (lambda z: z.neg()); d12, d13, d23 = sg(E.mul(T['R12'])), sg(Dd.mul(T['R13'])), sg(E.mul(Dd).mul(T['R23']))
    A2, A3 = a2.mul(a2), a3.mul(a3); ie, jf = iv(E, v['E'], 'ne'), iv(Dd, v['D'], 'nf'); y2, y3 = A2.mul(ie.mul(ie)), A3.mul(jf.mul(jf))
    nu = cub(d12).mul(A2.sub(ONE)).sub(cub(d13).mul(A3.sub(ONE))).add(cub(d23).mul(A3.sub(A2))); D53 = cub(E).sub(cub(Dd))
    u2, u3 = r2.mul(cub(d12)), r3.mul(cub(d13))
    Sm = m3(r2, d12).mul(ONE.sub(x2)).add(m3(r3, d13).mul(ONE.sub(x3)))
    L = dict(r2=r2, r3=r3, x2=x2, x3=x3, sY=u2.mul(x2.sub(y2)).add(u3.mul(x3.sub(y3))), y2=y2, y3=y3, d12=d12, d13=d13, d23=d23, d25=E, d35=Dd, X23=x2.sub(x3), Y23=y2.sub(y3), a2=a2, a3=a3, rho=mi(s))
    bad = [k for k, t in L.items() if not t.nmOK]
    if bad: raise Bad('letters ' + ' '.join(bad))
    return L, D, Sm, nu, D53
def size(t):
    p = np.abs(np.array(t.poly())); q = p[1:].sum() + 2 * t.r / S50; return max(p[0] - q, 0.), p[0] + q
def rT(a, b): m = (a + b) // 2; return m, b - m
def masses(Sm, kind, a, b):
    m, h = rT(a, b); r = con(m, 0, h); t = Sm.add(r) if kind == 'R' else ONE.add(Sm.mul(r)); w = free(1 / vals(np.array(t.poly()))); i = inv(t, w); o = r.mul(i)
    if not (i.nmOK and o.nmOK): raise Bad('inverse r + Sm')
    return (i, o, w, m, h) if kind == 'R' else (o, i, w, m, h)
def out_of(kind, nu, D53, lo, hi):
    c = lambda R: con(R, 0, 0); q0 = None
    X = nu.sub(c(hi).mul(D53)) if kind == 'R' else D53.sub(c(hi).mul(nu)); q1 = mass(dict(m5=X, m1=D53))[0]
    if q1 is None: return None
    if lo: X = c(lo).mul(D53).sub(nu) if kind == 'R' else c(lo).mul(nu).sub(D53); q0 = mass(dict(m5=X, m1=D53))[0]
    return q0, q1
def ask(L, Sm, kind, a, b):
    m1, m5, w, m, h = masses(Sm, kind, a, b); return NR.close(dict(L, m1=m1, m5=m5)) + (w, m, h)
def plan(T, side, rlim=1e9, want='RS'):
    L, D, Sm, nu, D53 = front(T, side); dl, dh = size(D53); nl, nh = size(nu); best = None
    for kind, a0, a1, b0 in (('R', nl, nh, (dl, dh)), ('S', dl, dh, (nl, nh))):
        if kind not in want or b0[0] <= 0: continue
        r1 = a1 / b0[0] * 1.02; r0 = a0 / b0[1] * .98
        if r1 <= rlim and (best is None or r1 < best[2]): best = (kind, r0, r1)
    if best is None: raise Bad('ratio nu %.1e .. %.1e : D53 %.1e .. %.1e' % (nl, nh, dl, dh))
    kind, r0, r1 = best; lo, hi = int(r0 * S50), int(r1 * S50) + 1; q = out_of(kind, nu, D53, lo, hi)
    if q is None: raise Bad('ratio outside')
    if q[0] is None: lo = 0
    return L, D, Sm, nu, D53, kind, lo, hi, q
def split(T, side, maxn=None, rlim=1e9, verbose=False):
    maxn = maxn or MAXN
    try: L, D, Sm, nu, D53, kind, lo, hi, q = plan(T, side, rlim)
    except ERR as e: return False, str(e)[:60], 0
    st = [(lo, hi)]; out = []; n = 0; F = S50 * 1.; t_ = max(lo, int(hi / STEP))
    if t_ > lo:
        try: ask(L, Sm, kind, t_, hi)
        except ERR as e: return False, (kind, t_ / F, hi / F, str(e)[:80]), 1
    while st:
        a, b = st.pop(); n += 1; w = None; w2 = ''
        try: w = ask(L, Sm, kind, a, b)[0]
        except ERR as e: w2 = str(e)[:80]
        if w: out.append((kind, a, b, w)); continue
        if n > maxn: return False, (kind, a / F, b / F, w2), n
        if verbose: print('     %s in %.2e .. %.2e open: %s' % (kind, a / F, b / F, w2))
        if a == 0: c = b // 4
        elif b > 1.6 * a: c = int((a * b) ** .5)
        elif b > STEP * a: c = (a + b) // 2
        else: return False, (kind, a / F, b / F, w2), n
        st += [(a, c), (c, b)]
    return True, sorted(out), n
def lean(raw, side, name):
    Y = NR.ys(raw); T = {k: NR.tb(p) for k, p in zip(KEYS, Y)}; ok, out, n = split(T, side, maxn=200)
    if not ok: return None, 'open ratio %s' % (out,)
    L, D, Sm, nu, D53, kind, lo, hi, q = plan(T, side); lf = 'true' if side < 0 else 'false'; pp = lambda p: '{ x := [%s], y := [%s], r := %d }' % (', '.join(sin(v) for v in cut0(p[0])), ', '.join(sin(v) for v in cut0(p[1])), p[2])
    o = 'def %s_P : EKNN.N9 where\n' % name + ''.join('  %s := %s\n' % (k, pp(p)) for k, p in zip(KEYS, Y)); o += 'def %s_D : EKNN.ND where\n' % name + ''.join('  %s := %s\n' % (k, pkn(D[k])) for k in ('c', 'ia', 'i3', 'ne', 'nf')) + '  nd := ⟨0, 0⟩\n'
    LV = '(EKNN.outN %s_P %s_D %s)' % (name, name, lf); st = 'theorem %s (sl : Int) : SG54LF.LeafF %s sl (EKNN.ysN %s_P) := ' % (name, lf, name); t = None; pq = lambda d: leanPQ(1, 0, d)
    for i, (k_, a, b, w0) in enumerate(out):
        word, kd, X, w, m, h = ask(L, Sm, kind, a, b); g = '%s_%d' % (name, i); lv = '(H17RT.lv%s %s %d %d %s)' % (kind, LV, m, h, pkn(w)); I = 'H17RT.NoR %s false false (H17RT.In%s %d %d)' % (LV, kind, a, b); assert kd != 'M'
        if kd == 'V':
            H, Es = X; o += 'def %s_H : HL where\n%s' % (g, leanHL(H)) + ''.join('def %s_E%d : EV where\n%s' % (g, j, leanEV(E)) for j, E in enumerate(Es)); es = '[%s]' % ', '.join('%s_E%d' % (g, j) for j in range(len(Es)))
            o += 'theorem %s_k : leafL %s %s_H.T false false %s = true := by decide +kernel\n' % (g, lv, g, es) + 'theorem %s : %s := H17RT.gen%s (by decide +kernel) %s_k (by decide +kernel)\n' % (g, I, kind, g)
        else:
            DR, ER, DU, EU, DT, ET = X; er = '[%s]' % ', '.join('⟨%s_E%d, %d⟩' % (g, E['z'], E['j']) for E in ER); es, eh = ['[%s]' % ', '.join('%s_S%d' % (g, E['z']) for E in Z) for Z in (EU, ET)]; h_, k, g_ = 'EKSZ.H0', 'EKSZ.K1', 'EKSZ.K1'
            if ER: h_ = g + '_H'; o += 'def %s : HL where\n%s' % (h_, leanHL(DR)) + ''.join('def %s_E%d : EV where\n%s' % (g, E['z'], leanEV(E)) for E in ER)
            if EU: k = g + '_K'; o += 'def %s : EKSZ.HK where\n%s' % (k, leanHK(DU))
            if ET: g_ = g + '_G'; o += 'def %s : EKSZ.HK where\n%s' % (g_, leanHK(DT))
            o += ''.join('def %s_S%d : EKSZ.ES where\n%s' % (g, E['z'], leanES(E)) for E in EU + ET)
            o += 'theorem %s_k : EKSZ.leafRWT %s %s %s %s false false %s %s %s = true := by decide +kernel\n' % (g, lv, h_, k, g_, er, es, eh) + 'theorem %s : %s := H17RT.rwt%s (by decide +kernel) %s_k (by decide +kernel)\n' % (g, I, kind, g)
        t = g if t is None else '(H17RT.cut%s (by decide +kernel) %s %s)' % (kind, t, g)
    rt = lambda R: '(H17RT.rT %d 0)' % R; A, C = 'EKFR.nu ' + LV, 'EKFR.D53 ' + LV
    if lo:
        X = '(%s.mul (%s)).sub (%s)' % ((rt(lo), C, A) if kind == 'R' else (rt(lo), A, C)); o += 'theorem %s_lo : ratT (%s) (%s) %s = true := by decide +kernel\n' % (name, X, C, pq(q[0])); t = '(H17RT.low%s %s_lo %s)' % (kind, name, t)
    X = '(%s).sub (%s.mul (%s))' % ((A, rt(hi), C) if kind == 'R' else (C, rt(hi), A)); o += 'theorem %s_hi : ratT (%s) (%s) %s = true := by decide +kernel\n' % (name, X, C, pq(q[1]))
    return o + st + 'EKNN.leafF_ratio (H17RT.top%s %s_hi %s)\n' % (kind, name, t), 'ratio%s%d' % (kind, len(out))
