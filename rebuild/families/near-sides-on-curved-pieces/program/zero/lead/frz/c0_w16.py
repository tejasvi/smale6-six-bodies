import sys, os
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H); sys.dont_write_bytecode = True
import cmath
import c0_w11 as V11
from c0_w11 import *
INF = math.inf
class N:

    __slots__ = ('e', 'c', 'r')
    def __init__(s, e, c, r): s.e, s.c, s.r = tuple(e), c, r
def num(m): g = m.x.g; return N(m.x.e, complex(g.a[0], g.b[0]) / Dn, (g.linL() + g.linQ() + g.r) / Dn)
def rng(E):
    h = [z / 2 ** 30 for z in E.h]; l = [z / 2 ** 30 for z in E.l]
    def f(e):
        lo = hi = 1.
        for q in range(3):
            if e[q] > 0: lo = ml(lo, pw(l[q], e[q])); hi = ml(hi, pw(h[q], e[q])) if hi < INF else INF
            elif e[q] < 0:
                lo = ml(lo, pw(h[q], e[q])) if h[q] > 0 else INF
                hi = (ml(hi, pw(l[q], e[q])) if hi > 0 else INF) if l[q] > 0 else INF
        return lo, hi
    return f
def pw(x, p):
    try: return x ** p
    except OverflowError: return INF
def ml(a, b): return 0. if a == 0 or b == 0 else a * b
UD = [cmath.exp(2j * math.pi * k / 72) for k in range(72)]
def cbrtM(q):

    if any(z % 3 for z in q.x.e): return None
    g = q.x.g; c = complex(g.a[0], g.b[0]) / Dn
    if c == 0: return None
    kc = cconst(1 / c); d = M(MQ((0, 0, 0), g)) * kc - W(1); n = (d.x.g.linL() + d.x.g.linQ() + d.x.g.r) / Dn + abs(complex(d.x.g.a[0], d.x.g.b[0]) / Dn)
    if n > .45: return None
    d2 = d * d; d3 = d2 * d; s = ((W(1) + d * cconst(1 / 3)) - d2 * cconst(1 / 9)) + d3 * cconst(5 / 81); rem = 10 / 243 * n ** 4 / (1 - n); r = c ** (1 / 3); z = s * cconst(r); gz = z.x.g; return M(MQ(tuple(e // 3 for e in q.x.e), XG.GQ(gz.o, gz.a, gz.b, gz.r + int(rem * abs(r) * Dn) + 3)))
def cconst(z): z = complex(z); return M(MQ((0, 0, 0), XG.GQ(0, [round(z.real * Dn)] + [0] * 9, [round(z.imag * Dn)] + [0] * 9, 2)))
sub = lambda a, b, k=1: tuple(x + k * y for x, y in zip(a, b))
def possum(ts):

    best = -9.
    for d in UD:
        P = N_ = tot = 0.
        for c, r, lo, hi in ts:
            p = (c * d.conjugate()).real - r
            if p >= 0: lo = min(lo, 1e200); P += p * lo; tot += (abs(c) + r) * lo
            else:
                if hi == INF: N_ = INF; break
                N_ -= p * hi
        if N_ < INF and tot > 0:
            v = (P - N_) / tot
            if v > best: best = v
    return best
GS = (1e4, 100., 20., 7., 4., 3., 2.4, 2., 1.7, 1.5, 1.35, 1.25, 1.17, 1.1, 1.04, .98, .92, .86, .8, .74, .67, .6, .5, .4, .3, .2, .1, .03, .01, 1e-3)
CH.update(M3=dict(p0=(1, 0, 0), p1=(0, 18, 3), th=(0, 8, 8)), B3w=dict(p0=(1, 0, 0), p1=(0, 3, 18), th=(0, 0, 8)), M5=dict(p0=(6, 0, 1), p1=(0, 1, 0), th=(2, 0, 2)), B5w=dict(p0=(1, 0, 6), p1=(0, 1, 0), th=(0, 0, 2)))
class Lab12:
    def __init__(s, Z, A, E, U2, Th, T0):
        M.E = E; s.R = rng(E); one = W(1); s.b = num(Z['b']); s.b3 = num(c3(Z['b'])); s.V3 = num(Z['V3']); s.V4 = num(Z['V4']); s.T2 = num(Z['T2']); s.T3 = num(Z['T3']); a2j = (W(9) * Z['al2']) * A['j']
        s.R0f = Z['Yr'] * U2; s.R0 = num(s.R0f); s.R1f = Z['fY'] * Z['Wt']; bn = Z['b'] * a2j; s.T0 = num(bn * s.R0f); s.T1 = num(bn * s.R1f); s.why = ''; s.eth = tuple(2 * z for z in Th.x.e); s.cT = T0 * nrm(Th) ** 2; s.cTlo = T0 * low(Th) ** 2 if low(Th) > 0 else 0.
        q = (A['r5'] * A['r5']) * inv(A['j'] * A['j']); mu = cbrtM(q); s.mu = mu; s.FS = None
        if mu is not None:
            s.fY, s.S, s.Wt = Z['fY'], Z['S'], Z['Wt']; s.muS = [(mu * cconst(cmath.exp(2j * math.pi * k / 3))) * Z['S'] for k in range(3)]; s.FS = {}

        def quo(a, b):
            l = abs(b.c) - b.r
            if l <= 0: return None
            c = a.c / b.c; return N(sub(a.e, b.e, -1), c, (a.r + abs(c) * b.r) / l)
        s.v4 = quo(s.V4, s.V3); s.t3 = quo(s.T3, s.T2)
    def eq(s, ts, lo_, hi_):

        best = -9.
        for ref in range(len(ts)):
            n0, p0 = ts[ref]; r = []; bad = False
            for n, p in ts:
                q = p - p0; e = sub(n.e, n0.e, -1)
                if q == 0: lo, hi = s.R(e)
                else:
                    z = [lo_, hi_] if q > 0 else [hi_, lo_]
                    if z[0] is None: lo = 0.
                    else: lo = ml(s.R(sub(e, z[0][0], q))[0], pw(z[0][1], q) if q > 0 else 1 / pw(z[0][1], -q) if z[0][1] > 0 and pw(z[0][1], -q) > 0 else INF)
                    if z[1] is None: hi = INF
                    else: hi = ml(s.R(sub(e, z[1][0], q))[1], pw(z[1][1], q) if q > 0 else 1 / pw(z[1][1], -q) if z[1][1] > 0 and pw(z[1][1], -q) > 0 else INF)
                if hi != hi or lo != lo: bad = True; break
                r.append((n.c, n.r, lo, hi))
            if bad: continue
            best = max(best, possum(r))
        return best
    def A_(s, lo, hi): return s.eq([(s.b3, 0), (s.V3, 3), (s.V4, 4)], lo, hi)
    def B_(s, lo, hi): return s.eq([(s.T0, 0), (s.T1, 1), (s.T2, 2), (s.T3, 3)], lo, hi)
    def F_(s, lo_, hi_):

        if s.FS is None or s.v4 is None or s.t3 is None: return -9.
        cap = (s.eth, s.cT)
        def xr(n):
            lo = ml(s.R(sub(n.e, lo_[0]))[0], lo_[1]) if lo_ else 0.; hi = min(ml(s.R(sub(n.e, z[0]))[1], z[1]) for z in ((hi_, cap) if hi_ else (cap,))); return min(lo, hi), hi
        l4, h4 = xr(s.v4); l3, h3 = xr(s.t3)
        if h4 == INF or h3 == INF: return -9.
        def disc(n, lo, hi): m = (lo + hi) / 2; return 1 + n.c * m, abs(n.c) * (hi - lo) / 2 + n.r * hi
        c4, r4 = disc(s.v4, l4, h4); c3_, r3 = disc(s.t3, l3, h3)
        if r4 >= .6 * abs(c4): return -9.
        w = cmath.exp(cmath.log(c4) / 3); rw = abs(w) * (r4 / abs(c4)) / 3 / (1 - r4 / abs(c4)); iw = 1 / w; riw = rw / (abs(w) * (abs(w) - rw)); rc = c3_ * iw; rr = r3 * abs(iw) + abs(c3_) * riw + r3 * riw; m = 9.
        for k in range(3):
            key = (k, rc); f = s.FS.get(key)
            if f is None:
                ms = s.muS[k]; g = s.fY + ms * cconst(rc); f = s.FS[key] = (num(g * s.Wt), num(ms * s.Wt))
            Zk, MS = f; lo, hi = s.R(sub(MS.e, Zk.e, -1))
            if hi == INF: return -9.
            zr = Zk.r + (abs(MS.c) + MS.r) * hi * rr; e = sub(s.R0.e, Zk.e, -1)
            l0 = ml(s.R(sub(e, hi_[0], -1))[0], 1 / hi_[1]) if hi_ else 0.; h0 = ml(s.R(sub(e, lo_[0], -1))[1], 1 / lo_[1]) if lo_ else INF; m = min(m, max(possum([(s.R0.c, s.R0.r, l0, h0), (Zk.c, zr, 1., 1.)]), -1.))
            if m <= 0: return m
        return m
    def walk(s, need=.004, verbose=False):

        E = M.E; h = [z / 2 ** 30 for z in E.h]; l = [z / 2 ** 30 for z in E.l]; pts = [[(1 - f) * a + f * b for a, b in zip(l, h)] for f in (.5, .97)] + [[(1 - f) * a + f * b for a, b, f in zip(l, h, g)] for g in ((.5, .2, .97), (.5, .97, .2))]
        def at(z, p):
            r = math.log(z[1]) if z[1] > 0 else -1e9
            for q in range(3): r += z[0][q] * math.log(max(p[q], 1e-30))
            return r
        d3 = lambda e: tuple(z // 3 for z in e) if all(z % 3 == 0 for z in e) else None
        def base(e, c): return None if e is None or c <= 0 or c > 1e200 else (e, c)
        q = lambda a, b: abs(a.c) / abs(b.c) if abs(b.c) > 0 else 0.
        BS = []
        for z in (base(d3(sub(s.b3.e, s.V3.e, -1)), q(s.b3, s.V3) ** (1 / 3)), base(sub(s.T0.e, s.T1.e, -1), q(s.T0, s.T1)), base(sub(s.T1.e, s.T2.e, -1), q(s.T1, s.T2)), base(sub(s.V3.e, s.V4.e, -1), q(s.V3, s.V4)), base(sub(s.T2.e, s.T3.e, -1), q(s.T2, s.T3))):
            if z is not None and all(z[0] != y[0] or not .7 < z[1] / y[1] < 1.4 for y in BS): BS.append(z)
        BS.sort(key=lambda z: -sum(at(z, p) for p in pts)); cap = (s.eth, s.cT); lo = None; wins = []; mm = 9.; s.cuts = []; s.BS = BS; tests = (('A', s.A_), ('B', s.B_), ('F', s.F_)); nmax = 24
        while True:
            best = None
            for nm, f in tests:
                m = f(lo, cap)
                if m > need: best = (nm, m); break
            if best: wins.append('E' + best[0]); s.cuts.append((lo, cap, best[0])); return (True, min(mm, best[1]), wins, '', 1.)
            if len(wins) >= nmax: return (False, mm, wins, 'many windows', .5)
            got = None; worst = -9.
            for X, c in BS:
                for g in GS:
                    hi = (X, c * g); pr = [(at(hi, p) - at(lo, p)) if lo else 9. for p in pts]
                    if max(pr) < .035 or min(pr) < -1.: break
                    for nm, f in tests:
                        m = f(lo, hi)
                        if m > need: got = (nm, m, hi); break
                        worst = max(worst, m)
                    if got: break
                if got: break
            if not got: return (False, worst, wins, 'stuck at %s %s best %.3f' % (lo and ('%.3g X %s' % (lo[1], lo[0])), ''.join(wins)[-12:], worst), .6 + max(-.4, worst))
            wins.append(got[0]); mm = min(mm, got[1]); s.cuts.append((lo, got[2], got[0])); lo = got[2]
def test12(st, sp, S, ref=0, Ts=None, all_=False, k4=(4,)):
    try: r0 = own0(st, sp, S, 0)
    except EN.Fail as e: return dict(ok=False, kind='-', why='block %.3g' % getattr(e, 'rel', -1), meas=9. + min(6., math.log2(1 + width(st, sp, S) * 4)))
    if r0 is None: return dict(ok=True, kind='empty', ways='', why='', meas=0.)
    X, U, O0, Cd, td, E, rho2, rho3, R5, Jm = r0; Ow = own0.O; ph = min(mrange(sp['p0'], S)[1], (Fr(st[3][0][0]) + Fr(st[3][0][1])) / 2 ** 64); E00 = (E, Ow, U, Cd, td); sg = lambda g: any(HG.reNeg(a, c, convG(g)) for a, c in ((0, 1), (0, -1), (1, 0)))
    if sg(R5.x.g): return dict(ok=True, kind='S', ways='', why='', meas=0.)
    if ref:
        try: X, U, O0, Cd, td, E, rho2, rho3, R5, Jm = own0(st, sp, S, ref)
        except EN.Fail as e: return dict(ok=False, kind='-', why='ref block', meas=9.)
        if sg(R5.x.g): return dict(ok=True, kind='S', ways='', why='', meas=0.)
    env = C.block2(X, rho2, rho3, R5, Jm); best = None; wb = None
    if sg(env['r5'].x.g): return dict(ok=True, kind='S2', ways='', why='', meas=0.)
    for f, b in ('31', '32', '21', '12'):
        try: n, P_ = C.netw(env, f, b)
        except EN.Fail as e: r_ = getattr(e, 'rel', 50.); wb = r_ if wb is None else min(wb, r_); continue
        s = max(rad(n['Q'])[0], rad(n['C0'])[0])
        if best is None or s < best[0]: best = (s, f, b, n, P_)
    if best is None: return dict(ok=False, kind='-', why='no network %.3g' % (wb or -1), meas=6. + min(3., math.log2(1 + (wb or 8.))))
    _, f, b, n, P_ = best
    if Ts is None: Ts = [Fr(max(1, math.ceil(float(ph) * k * 256)), 256) for k in k4]
    en = energy(*E00, st[4], st[5], Ts, W(3) * n['Q']); M.E = E
    if en[0] == 'S': return dict(ok=True, kind='S3', ways='', why='', meas=0.)
    if en[0] != 'H': return dict(ok=False, kind='-', why='no energy ' + str(en[1]), meas=5.)
    A = dict({k: env[k] for k in D2.FA if k in env}, C0=n['C0'], Q=n['Q'], **P_); ep, ep3, chs = C.CL['mix2']; M.E = E
    if not mok(A['r5'].x): return dict(ok=False, kind='-', why='m5 %.3g' % sum(rad(A['r5'])), meas=6. + min(3., math.log2(1 + sum(rad(A['r5'])))))
    ways = []; why = []; mg = 9.; one = W(1); U2 = W(2) * inv(one - M(KT.IQ) * td); nw = 0
    try: LB = LL.Lab(E, td)
    except EN.Fail as e: return dict(ok=False, kind='-', why='theta', meas=7.)
    for sb, sc in chs:
        for zi in range(3):
            for pos in (True, False):
                nm = 'z%d%s' % (zi, '+' if pos else '-')
                try: L = dict(R3=LB.R3, ep=W(ep), ep3=W(ep3), sb=W(sb), sc=W(sc), al=LB.al(zi, pos), ze=LB.ze(zi), rK=LB.rK); Z = C.ev(D2.DA, dict(A, **L))
                except EN.Fail as e:
                    why.append(nm + ' inverse %.3g' % getattr(e, 'rel', -1))
                    if not all_: return dict(ok=False, kind='L', ways=''.join(ways), why=why[0], meas=6., fb=f + b)
                    continue
                la = Lab12(Z, A, E, U2, LB.Th, float(en[1])); r = la.walk(); mg = min(mg, r[1]); nw += len(r[2])
                if not r[0]:
                    why.append(nm + ' ' + r[3]); ways.append('x')
                    if not all_: return dict(ok=False, kind='L', ways=''.join(ways), why=why[0], meas=2.5 - 1.5 * r[4], fb=f + b, T0=str(en[1]))
                else: ways.append('W')
    ok = 'x' not in ways and not why; return dict(ok=ok, kind='L', T0=str(en[1]), lit=en[2], ways=''.join(ways), why='; '.join(why), meas=0. if ok else 2., marg=mg, nw=nw, fb=f + b)
