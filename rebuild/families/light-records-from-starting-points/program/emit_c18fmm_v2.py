import json
import math
import os
import re
import sys
import time
from fractions import Fraction as Fr
sys.dont_write_bytecode = True
sys.setrecursionlimit(1000000)
sys.set_int_max_str_digits(0)
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), 'data')
import npa_kt4_emit_fcone_v4 as EM
import gen_mm_v1 as G6
EM.CFGS['MMC18F'] = dict(pm=False, chart='C18F', keys=list(G6.KEYS))
import npa_light_v3 as NL
import w_convert_v3 as WC
import kt4fast_guard_v2 as FG
import light_rec_v3 as LR
import router3_v1 as R3
import fastpy6_v2 as FP
SC = 2 ** 80
KMARG = 0.02

class Fail(Exception):
    pass

def parse_sk(s):
    tok = re.findall(r'\(|\)|\.[a-z0-9]+|-?\d+', s)
    pos = [0]

    def go():
        t = tok[pos[0]]
        pos[0] += 1
        if t in ('.x0', '.x1', '.x2'):
            return ('x', int(t[2]))
        if t == '-' or t.lstrip('-').isdigit():
            return int(t)
        assert t == '(', t
        op = tok[pos[0]]
        pos[0] += 1
        a = []
        while tok[pos[0]] != ')':
            if tok[pos[0]] == '(' and op == '.c':
                pos[0] += 1
                a.append(int(tok[pos[0]]))
                pos[0] += 2
            else:
                a.append(go())
        pos[0] += 1
        return (op[1:],) + tuple(a)
    return go()

def subst(t, m):
    if t[0] == 'c':
        return ('c', m.get(t[1], t[1]))
    if t[0] in ('x', 's'):
        return t
    return (t[0], subst(t[1], m), subst(t[2], m))

def iv(t, B, F):
    op = t[0]
    if op == 'c':
        r = Fr(t[1], SC)
        return r, r
    if op == 'x':
        return B[t[1]]
    if op == 's':
        return F[t[1]]
    a, b = iv(t[1], B, F), iv(t[2], B, F)
    if op == 'add':
        return (None if a[0] is None or b[0] is None else a[0] + b[0]), (None if a[1] is None or b[1] is None else a[1] + b[1])
    if op == 'sub':
        return (None if a[0] is None or b[1] is None else a[0] - b[1]), (None if a[1] is None or b[0] is None else a[1] - b[0])
    if a[0] is None or b[0] is None:
        return None, None
    if a[0] >= 0 and b[0] >= 0:
        return a[0] * b[0], (None if a[1] is None or b[1] is None else a[1] * b[1])
    if a[1] is None or b[1] is None:
        return None, None
    p = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return min(p), max(p)

def pos(t, B, F):
    lo = iv(t, B, F)[0]
    return lo is not None and lo > 0

def Hvalid(slo, mlo, mhi, sglo, cn, cd):
    if not (2 * SC <= slo and 0 <= mlo and 0 <= mhi and 0 <= sglo and 0 < cd and 0 <= cn):
        return False, 9e9
    a = cn * (mhi * slo ** 3 + SC ** 4 + mhi * SC ** 3) * SC ** 14
    b = cd * (mlo ** 2 * slo ** 4 + mlo * (SC + mlo) * slo ** 3 * SC + mlo * SC ** 5 + sglo * SC ** 5) ** 3
    return a <= b, float(Fr(a, b)) if b else 9e9

HEXP = {'PFe': ((10, 12, 0), (0, 0, 0), (8, 0, 0)), 'PFf': ((6, 12, 0), (16, 0, 0), (0, 0, 0))}
FN = {'PFe': ['num', 'L0d', 'KQ', 'L0s', 'HN', 'HD', 'HE', 'HB'], 'PFf': ['num', 'L0d', 'KQ', 'L0n', 'HN', 'HD', 'HE', 'HB']}
Z7 = set(range(8, 15))
YF = {'PFf': ({4, 5, 7} | Z7, {4, 5, 7} | Z7), 'PFe': ({0, 1, 5, 7} | Z7, {2, 3, 6} | Z7)}

class Cert:

    def __init__(self, G, SK, key, DC, box):
        self.key, self.DC, self.box = key, DC, box
        self.f = [WC.KO.tup(x) for x in G.k[key]['facs']] + ([('var', 3 + j) for j in range(7)] if key in YF else [])
        fam = key[:4] if key.startswith('PFaE') or key.startswith('PFbE') else key
        self.tests = [SK[key + s] for s in {'PFe': ('_TKpDD', '_TKmDD'), 'PFf': ('_TKpD', '_TKmD'), 'PFaE': ('_TKmSD',), 'PFbE': ('_TKmS',)}[fam]]
        self.H = {x: SK[key + '_' + x] for x in ('Ha', 'Hb', 'Hc', 'Hslo', 'Hsig')} if key in HEXP else None
        self.lo, self.hi = {}, {}
        self.env = lambda t: WC.envX4W(DC, t)

    def low(self, j):
        if j not in self.lo:
            f = self.f[j]
            v = WC.KO.c4eval(f, self.env, list(self.DC['h']), {}, False)
            z = complex(v[0].c / SC, v[1].c / SC)
            self.lo[j] = None
            if abs(z) > 0:
                n = abs(z) * (1 + 2.0 ** -40)
                a, b = int(z.real / n * SC), int(-z.imag / n * SC)
                assert a * a + b * b <= SC * SC
                d, c = WC.killval(self.DC, ('mul', ('cst', a, b), f), WC.envX4W)
                c -= d + (d >> 9) + (1 << 16)
                if c > 0 and FG.fast_ok(('sub', ('mul', ('cst', a, b), f), ('cst', c, 0)), self.env, self.DC['h'], 384):
                    self.lo[j] = (a, b, c)
        t = self.lo[j]
        return Fr(0) if t is None else Fr(t[2], SC) ** 2

    def high(self, j):
        if j not in self.hi:
            f = self.f[j]
            E = ('mul', f, ('conj', f))
            d, c = WC.killval(self.DC, E, WC.envX4W)
            c += d + (d >> 9) + (1 << 16)
            ok = FG.fast_ok(('sub', ('cst', c, 0), E), self.env, self.DC['h'], 384)
            self.hi[j] = c if ok else None
        return None if self.hi[j] is None else Fr(self.hi[j], SC)

    def F(self, lo, hi):
        return {j: ((self.low(j) if j in lo else Fr(0)), (self.high(j) if j in hi else None)) for j in range(len(self.f))}

    @staticmethod
    def sq(t):
        return {t[1]} if t[0] == 's' else set() if t[0] in ('c', 'x') else Cert.sq(t[1]) | Cert.sq(t[2])

    def leaf(self, B):
        best = []
        for i, t in enumerate(self.tests):
            A, C = self.sq(t[1]), self.sq(t[2])
            F = self.F(A, C)
            a, b = iv(t[1], B, F)[0], iv(t[2], B, F)[1]
            if a is not None and b is not None and a > b:
                best.append((float(b / a), ('t', i)))
        if best and min(best)[0] < .9:
            return min(best)
        if self.H:
            h = self.Hleaf(B)
            if h:
                best.append(h)
        return min(best, key=lambda x: x[0]) if best else (9e9, None)

    @staticmethod
    def up(x, bits=24):
        x = Fr(x)
        n = x.numerator.bit_length() - x.denominator.bit_length()
        s = max(bits - n, 0)
        return Fr(-((-x.numerator * 2 ** s) // x.denominator), 2 ** s)

    @staticmethod
    def root(x, up):
        n = Fr(x) * 2 ** 48
        r = math.isqrt(n.numerator // n.denominator)
        return Fr(r + 1 if up else r, 2 ** 24)

    def ychk(self, F, l):
        _, a, b, c, r, g = l
        X1, (Q0, Q1), S1 = self.box[0][1], self.box[1], self.box[2][1]
        if not (0 < a and 0 <= b and all(F[8 + j][0] >= a * a and F[8 + j][1] is not None and F[8 + j][1] <= b * b for j in range(7))):
            return False
        if not (0 <= c and 0 < Q0 and Q1 <= 1 and 2 * X1 ** 2 <= 1 and X1 <= 1):
            return False
        rB = lambda i, j, k: F[i][1] is not None and F[j][0] > 0 and F[i][1] <= k * F[j][0]
        if self.key == 'PFf':
            if not (0 <= g and 0 < r and a * a - X1 ** 2 * b * b > 0 and rB(5, 7, c) and rB(5, 4, r) and rB(7, 5, g * g) and rB(4, 5, g * g)):
                return False
            e = b + X1 * (4 * b ** 6 / (a ** 2 * (a ** 2 - X1 ** 2 * b ** 2)) + g * (1 + 2 * b))
            k = X1 ** 20 * e ** 6 * c
            return 4 * k <= 1 and 8 * k * (1 + X1 ** 6 * g ** 2) * S1 ** 36 < Q0 ** 36 * (1 / r) ** 3
        k1 = a ** 8 - X1 ** 2 * (b ** 6 * (4 + b ** 2))
        k2 = X1 ** 3 * (b ** 3 * b ** 2 * (b ** 4 + b ** 2) * (b ** 2 + 1))
        if not (0 <= r and k1 >= 0 and a ** 3 * k1 - k2 >= 0 and 1 - X1 ** 3 * b ** 3 > 0 and a ** 4 - X1 ** 8 * b ** 2 > 0 and a ** 2 - X1 ** 4 * b ** 2 > 0 and a ** 3 - X1 ** 6 > 0):
            return False
        m2 = X1 ** 5 * (b * b ** 2 / ((a ** 2 - X1 ** 4 * b ** 2) * (a ** 3 - X1 ** 6)))
        mu = (a ** 3 * k1 - k2) / ((1 + X1 ** 3 * b ** 3) * b ** 2 * b ** 2 * (b ** 4 + X1 ** 8 * b ** 2)) - m2
        nu = (b ** 3 * (b ** 4 * b ** 2 * b ** 2 + X1 ** 2 * (b ** 6 * (4 + b ** 2))) + k2) / ((1 - X1 ** 3 * b ** 3) * a ** 2 * a ** 2 * (a ** 4 - X1 ** 8 * b ** 2)) + m2
        if not (mu > 0 and F[5][0] > 0 and F[7][0] > 0 and F[6][1] is not None and F[6][1] ** 3 <= c * (F[5][0] ** 2 * F[7][0])):
            return False
        if not (F[0][0] > 0 and F[1][0] > 0 and F[2][1] is not None and F[3][1] is not None and F[2][1] * F[3][1] <= r * (F[0][0] * F[1][0])):
            return False
        return 4 * (X1 ** 8 * c) <= 1 and 8 * c * (1 + X1 ** 14 * nu ** 2) * r ** 3 * X1 ** 14 < Q0 ** 12 * mu ** 6

    def yleaf(self):
        if self.key not in YF:
            return None
        lo, hi = YF[self.key]
        F = self.F(lo, hi)
        if any(F[j][0] <= 0 for j in lo) or any(F[j][1] is None for j in hi):
            return None
        a, b = self.root(min(F[8 + j][0] for j in range(7)), False), self.root(max(F[8 + j][1] for j in range(7)), True)
        if self.key == 'PFf':
            l = ('y', a, b, self.up(F[5][1] / F[7][0]), self.up(F[5][1] / F[4][0]), self.root(max(F[7][1], F[4][1]) / F[5][0], True))
        else:
            l = ('y', a, b, self.up(F[6][1] ** 3 / (F[5][0] ** 2 * F[7][0])), self.up(F[2][1] * F[3][1] / (F[0][0] * F[1][0])), Fr(0))
        return l if self.ychk(F, l) else None

    def Hleaf(self, B):
        MA, C1, C2 = HEXP[self.key]
        F = self.F({4, 5, 7}, {4, 5, 6})
        hn, hd, he, hb = F[4], F[5], F[6], F[7]
        if B[0][0] <= 0 or B[2][0] <= 0 or hd[0] <= 0 or hb[0] <= 0 or hn[1] is None or hd[1] is None or he[1] is None:
            return None

        def mono(m, i):
            return math.prod([B[t][i] ** m[t] for t in range(3)], start=Fr(1))

        def rt(x, up):
            n = x * SC * SC
            r = math.isqrt(n.numerator // n.denominator)
            return r + 2 + (r >> 40) if up else max(r - 2 - (r >> 40), 0)
        tl, th = B[0][0] * B[2][0] ** 2, B[0][1] * B[2][1] ** 2
        x = (1 + tl * tl) / th * SC
        slo = x.numerator // x.denominator
        slo -= (slo >> 40) + 2
        mlo = rt(mono(MA, 0) * hn[0] / hd[1], False)
        mhi = rt(mono(MA, 1) * hn[1] / hd[0], True)
        cd = SC
        cn = rt(mono(C2, 1) * he[1] ** 3 / (mono(C1, 0) * hb[0] * hd[0] ** 2), True)
        g = iv(subst(self.H['Hsig'], {666666: 0}), B, F)[0] * SC
        sglo = g.numerator // g.denominator - 2
        ok, ra = Hvalid(slo, mlo, mhi, sglo, cn, cd)
        if not ok or ra > .97 or sglo <= 0:
            return None
        T = [subst(self.H['Ha'], {111111: mlo}), subst(self.H['Hb'], {222222: mhi}), subst(self.H['Hc'], {333333: cn, 444444: cd}), subst(self.H['Hslo'], {555555: slo}), subst(self.H['Hsig'], {666666: sglo})]
        if not all(pos(t, B, F) for t in T):
            return None
        return ra, ('h', slo, mlo, mhi, sglo, cn, cd)

    def search(self, maxleaves=40, maxdepth=9):
        y = self.yleaf()
        if y is not None:
            return y
        left = [maxleaves]

        def go(B, l, d):
            if l[1] is not None:
                left[0] -= 1
                return l[1] if left[0] >= 0 else None
            if d >= maxdepth or left[0] <= 1:
                return None
            cand = None
            for t in (2, 0, 1):
                lo, hi = B[t]
                x = Fr(round((float(lo) + float(hi)) / 2 * 2 ** 20), 2 ** 20)
                if not lo < x < hi:
                    continue
                B1, B2 = list(B), list(B)
                B1[t], B2[t] = (lo, x), (x, hi)
                l1, l2 = self.leaf(B1), self.leaf(B2)
                sc = ((l1[1] is not None) + (l2[1] is not None), t == 2)
                if cand is None or sc > cand[0]:
                    cand = (sc, t, x, B1, B2, l1, l2)
            if cand is None:
                return None
            _, t, x, B1, B2, l1, l2 = cand
            u = go(B1, l1, d + 1)
            v = go(B2, l2, d + 1) if u else None
            return ('c', t, x, u, v) if v else None
        B = [tuple(x) for x in self.box]
        return go(B, self.leaf(B), 0)

    def facts(self, T):
        lo, hi = set(), set()

        def go(t):
            if t[0] == 'c':
                go(t[3])
                go(t[4])
            elif t[0] == 't':
                lo.update(self.sq(self.tests[t[1]][1]))
                hi.update(self.sq(self.tests[t[1]][2]))
            elif t[0] == 'y':
                lo.update(YF[self.key][0])
                hi.update(YF[self.key][1])
            else:
                lo.update({4, 5, 7})
                hi.update({4, 5, 6})
        go(T)
        return [(self.lo.get(j) if j in lo else None, self.hi.get(j) if j in hi else None) for j in range(len(self.f))]

    def check(self, T, ds):
        F = {j: ((Fr(0) if d[0] is None else Fr(d[0][2], SC) ** 2), (None if d[1] is None else Fr(d[1], SC))) for j, d in enumerate(ds)}

        def go(t, B):
            if t[0] == 'c':
                B1, B2 = list(B), list(B)
                B1[t[1]], B2[t[1]] = (B[t[1]][0], t[2]), (t[2], B[t[1]][1])
                return go(t[3], B1) and go(t[4], B2)
            if t[0] == 'y':
                return self.ychk(F, t)
            if t[0] == 't':
                return pos(self.tests[t[1]], B, F)
            _, slo, mlo, mhi, sglo, cn, cd = t
            T5 = [subst(self.H['Ha'], {111111: mlo}), subst(self.H['Hb'], {222222: mhi}), subst(self.H['Hc'], {333333: cn, 444444: cd}), subst(self.H['Hslo'], {555555: slo}), subst(self.H['Hsig'], {666666: sglo})]
            return Hvalid(slo, mlo, mhi, sglo, cn, cd)[0] and all(pos(x, B, F) for x in T5)
        return go(T, [tuple(x) for x in self.box])

def records(cfg, gen, seeds, cell, out):
    import numpy as np
    import npa_tm2_gen_jit_v1 as GM
    C = EM.CFGS[cfg]
    TR = json.load(open(gen))
    S = json.load(open(seeds))['seeds']
    a0, a1, q0, q1, c0, c1 = cell
    H, HG, kinds, boxes, recs = {}, {}, {}, {}, []
    FP.install_twin(EM.twin())
    FP.install()
    for key in C['keys']:
        spec = TR['kinds'][key]
        kinds[key] = GM.Kind(dict(spec, kills={}), 3, 7, HG)
        boxes[key] = EM.keybox(int(spec['kw']), a0, a1, q0, q1, c0, c1)
    P0, ZW = {}, {}
    for s in S:
        key = s.get('key')
        if key in C['keys']:
            blo, bhi = GM.parse_box(boxes[key])
            P0[(key, s['idx'])] = (np.array([float(Fr(x)) for x in s['pt'][:3]]), np.array([complex(float(u), float(v)) for u, v in s['zeta']]), np.array([float((x + y) / 2) for x, y in zip(blo, bhi)]))

    def twins():
        L, B = {}, set()
        for (k, i), (z, ok) in ZW.items():
            L.setdefault(k, []).append((i, z))
        for k, v in L.items():
            for i in range(len(v)):
                for j in range(i):
                    if float(np.max(np.abs(v[i][1] - v[j][1]))) < 1e-6:
                        B |= {(k, v[i][0]), (k, v[j][0])}
        return sorted(B)
    for x, (p0, z, pc) in P0.items():
        ZW[x] = EM.walk(kinds[x[0]], p0, z, pc) if float(np.max(np.abs(p0 - pc))) > 1e-12 else kinds[x[0]].newton(pc, z)
    for mj, st in ((.03, 100), (.006, 400), (.0015, 1500)):
        B = twins() + [x for x, v in ZW.items() if not v[1]]
        if not B:
            break
        print('walked again with step 1/%d: %s' % (st, ' '.join('%s:%s' % x for x in B)), flush=True)
        for x in B:
            z, ok = EM.walk(kinds[x[0]], P0[x][0], P0[x][1], P0[x][2], st, mj)
            if ok or not ZW[x][1]:
                ZW[x] = (z, ok)
    if twins():
        raise Fail('double zero %s' % ' '.join('%s:%s' % x for x in twins()[:4]))
    for s in S:
        key = s.get('key')
        if key not in C['keys']:
            continue
        spec, K_ = TR['kinds'][key], kinds[key]
        FP.clear()
        blo, bhi = GM.parse_box(boxes[key])
        pc = np.array([float((x + y) / 2) for x, y in zip(blo, bhi)])
        p0 = np.array([float(Fr(x)) for x in s['pt'][:3]])
        z = np.array([complex(float(u), float(v)) for u, v in s['zeta']])
        z, ok = ZW[(key, s['idx'])]
        if not ok:
            raise Fail('walk %s:%s' % (key, s['idx']))
        zs = [[repr(float(v.real)), repr(float(v.imag))] for v in z]
        rec = EM.C4.build(spec, key, zs, boxes[key], H, want_kills=False)
        okc, rc_, ellc, wc = EM.canon_radius(rec['D'], rec['Q'], spec['rows'])
        if not okc:
            raise Fail('tube %s:%s %.4g' % (key, s['idx'], wc))
        n_ = rec['D']['n']
        rec['D']['rR'], rec['D']['rI'] = rc_[:n_], rc_[n_:]
        D3 = EM.d3_of(rec['D'])
        recs.append({'key': key, 'idx': s['idx'], 'D': D3, 'D4': rec['D'], 'Q': rec['Q'], 'ell_worst': wc, 'z': zs})
    if out:
        with open(out + '.tmp', 'w') as f:
            for r in recs:
                f.write(json.dumps(r) + '\n')
        os.replace(out + '.tmp', out)
    return recs

def value(DC, E):
    d, c = WC.killval(DC, E, WC.envX4W)
    return d, c

def passes(DC, E, marg=0.0):
    d, c = value(DC, E)
    return c > 0 and d * 1.002 < c * (1 - marg) and FG.fast_ok(E, lambda t: WC.envX4W(DC, t), DC['h'], 384), (c - d) / max(abs(c), 1)

def nonzero(DC, E):
    d, c = value(DC, E)
    if d * 1.002 < abs(c):
        return True
    d, c = value(DC, ('mul', ('cst', 0, -SC), E))
    return d * 1.002 < abs(c)

def ephL(T, aU, eS, eT):
    v, c, A, S, M = R3.var, R3.cst, R3.add, R3.sub, R3.mul
    w6 = M(v(1), v(1))
    d0 = S(v(3), A(A(c(T['cR'][0], T['cI'][0]), M(c(T['V'][0][0], T['V'][1][0]), S(eS, c(T['pc'][0])))), M(c(T['V'][0][2], T['V'][1][2]), S(eT, c(T['pc'][2])))))
    d = S(M(w6, d0), M(c(T['V'][0][1], T['V'][1][1]), S(c(SC), M(c(T['pc'][1]), w6))))
    return S(M(c(aU), M(w6, w6)), M(d, R3.conj(d)))

def router(cell, pm, W0):
    a0, a1, q0, q1, z0, z1 = cell
    lo = [q0 ** 6 * a0 ** 6, 1 / q1 ** 6, z0 ** 6 * a0 ** 18]
    hi = [q1 ** 6 * a1 ** 6, 1 / q0 ** 6, z1 ** 6 * a1 ** 18]
    b2, b3 = -1, -1
    UTB = EM.UTB
    pc, h = [], []
    for x, y in zip(lo, hi):
        p = ((x + y) * SC) // 2
        w = max(Fr(p, SC) - x, y - Fr(p, SC)) * SC
        pc.append(int(p))
        h.append(int(-((-w.numerator) // w.denominator)) + 2)
    m = [p / SC for p in pc]

    def nw(m_, W):
        for _ in range(80):
            f, df = UTB.poly_val(False, m_[0], m_[1], m_[2], W, b2, b3)
            W -= f / df
            if abs(f / df) < 1e-17 * max(1, abs(W)):
                break
        return W
    W = nw(m, W0)
    g = 1 / UTB.poly_val(False, m[0], m[1], m[2], W, b2, b3)[1]
    dv = []
    for t in range(3):
        d = 1e-6 * max(m[t], 1e-12)
        a, b = list(m), list(m)
        a[t] += d
        b[t] -= d
        dv.append(-((UTB.poly_val(False, a[0], a[1], a[2], W, b2, b3)[0] - UTB.poly_val(False, b[0], b[1], b[2], W, b2, b3)[0]) / (2 * d)) * g)

    def I(x):
        return int(round(x * SC))
    return {'pc': pc, 'h': h, 'cR': [I(W.real)], 'cI': [I(W.imag)], 'V': [[I(x.real) for x in dv], [I(x.imag) for x in dv]], 'Y': [[I(g.real), I(-g.imag)], [I(g.imag), I(g.real)]], 'F': [UTB.rowF2(False, False)], 'W': W}

def q(x):
    x = Fr(x)
    return '(%d / %d : ℚ)' % (x.numerator, x.denominator) if x.denominator != 1 else '(%d : ℚ)' % x.numerator

def il(xs):
    return '[' + ', '.join('(%d)' % int(x) for x in xs) + ']'

def fdl(ds):
    return '[' + ', '.join('(%s, %s)' % ('none' if lo is None else 'some ((%d), (%d), (%d))' % lo, 'none' if hi is None else 'some (%d)' % hi) for lo, hi in ds) + ']'

def tree(T):
    if T[0] == 'c':
        return '(.cut %d %s %s %s)' % (T[1], q(T[2]), tree(T[3]), tree(T[4]))
    if T[0] == 'y':
        return '(.leaf (.y %s))' % ' '.join(q(x) for x in T[1:])
    if T[0] == 't':
        return '(.leaf (.t %d))' % T[1]
    return '(.leaf (.h %s))' % ' '.join('(%d)' % x for x in T[1:])

HDL = 'set_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'

def write(out, mod, lab, G, recs, T, ellU, aU, cell, ti, batch=24):
    K = len(recs)
    assert lab == 'MM'
    km = 'NPAMMF2L.KeyC18FMM'
    ns = 'NPAMMF2.LYMM'
    base = os.path.join(out, *mod.split('.'))
    os.makedirs(base, exist_ok=True)
    PH = {}
    for r in recs:
        PH.setdefault((r['pack'][0], r['pack'][1]), len(PH))
    first = {}
    for r in recs:
        first.setdefault(G.k[r['key']]['kk'], G.k[r['key']]['i'])
    rep = {kk: i for kk, i in first.items()}
    for k in G.keys:
        rep.setdefault(G.k[k]['kk'], G.k[k]['i'])
    num = 'eP %s %s %s %s %s' % ('', '', '', '', '')
    args = ' '.join('(%d)' % x for x in (T['cR'][0], T['cI'][0], T['V'][0][0], T['V'][1][0], T['V'][0][1], T['V'][1][1], T['V'][0][2], T['V'][1][2], T['pc'][0], T['pc'][1], T['pc'][2], aU))
    U = ['import ' + km, 'import NPRLC6L.FactZ', '', HDL, '/-! # %s.LU (npaMMF2 emit_c18fmm_v2): parameter boxes and router tests of the piece -/' % mod, '', 'namespace %s' % mod, 'open KT4L', '']
    for (P, h), j in PH.items():
        U += ['noncomputable def bP%d : Nat := nat_lit 0x%x' % (j, P), 'noncomputable def bh%d : Nat := nat_lit 0x%x' % (j, h)]
    for kk, i in sorted(rep.items()):
        U.append('noncomputable def ph%d : LE := NPRLC6L.ePhL %s %s.eS%d %s.eT%d' % (kk, args, km, i, km, i))
    U += ['', 'end %s' % mod, '']
    files = {'LU': '\n'.join(U)}
    nb = (K + batch - 1) // batch
    for b in range(nb):
        L = ['import KT4X.CokL', 'import %s.LU' % mod, '', HDL, '/-! # %s.L%d (npaMMF2 emit_c18fmm_v2): light records -/' % (mod, b), '', 'namespace %s' % mod, 'open KT4L', '']
        for i in range(b * batch, min(K, (b + 1) * batch)):
            r = recs[i]
            k = G.k[r['key']]
            p = r['pack']
            j = PH[(p[0], p[1])]
            L += ['/-- %s %s: %s -/' % (r['key'], r['idx'], r['how']), 'noncomputable def r%03d : KT4X.CRec := ⟨bP%d, bh%d, nat_lit 0x%x⟩' % (i, j, j, p[2])]
            if r['kc'][0] == 'm':
                es = '[ph%d, KT4X.kill %s.k%d %d]' % (k['kk'], km, k['i'], r['kc'][1])
            else:
                L.append('noncomputable def ds%03d : List NPRLC6L.FDL := %s' % (i, fdl(r['kc'][1])))
                es = ('(ph%d :: NPRLC6L.feL (%s.fac%d ++ NPRLC6L.zL) ds%03d)' if r['key'] in YF else '(ph%d :: NPRLC6L.feL %s.fac%d ds%03d)') % (k['kk'], km, k['i'], i)
            L += ['theorem ok%03d : KT4X.cA2 %s.k%d r%03d %s = true := by decide +kernel' % (i, km, k['i'], i, es), '']
        files['L%d' % b] = '\n'.join(L + ['end %s' % mod, ''])
    row = 'false false'
    files['UD'] = '\n'.join(['import NPAMMF2.PieceC18FMMK47V1', '', HDL, '/-! # %s.UD (npaMMF2 emit_c18fmm_v2): router tube, one-unknown order-4 record on the far row with slopes in s_r, rho, T -/' % mod, '', 'namespace %s' % mod, '',
                             'noncomputable def D4 : HA1.GK.TM2.KDataT :=', '  { k := 3, n := 1, F := fun _ => NPAL1.UT.rowF2 %s,' % row, '    pc := fun t => (%s : List Int).getD t 0, h := fun t => (%s : List Int).getD t 0,' % (il(T['pc']), il(T['h'])),
                             '    cR := fun _ => (%d), cI := fun _ => (%d),' % (T['cR'][0], T['cI'][0]), '    V := fun a t => (([%s, %s] : List (List Int)).getD a []).getD t 0,' % (il(T['V'][0]), il(T['V'][1])),
                             '    rR := fun _ => (%d), rI := fun _ => (%d),' % (T['R'], T['R']), '    Y := fun a c => (([%s, %s] : List (List Int)).getD a []).getD c 0,' % (il(T['Y'][0]), il(T['Y'][1])), '    Y1 := fun _ _ _ => 0 }', '',
                             'noncomputable def ellU : Nat → Int := fun a => (%s : List Int).getD a 0' % il(ellU), 'noncomputable def aU : Int := (%d)' % aU, '', 'theorem D4_ok : HKD.P43C.ellOK4PPE D4 ellU = true := by decide +kernel', '', 'end %s' % mod, ''])
    fam = {}
    for r in recs:
        fam.setdefault(r['key'], (list(r['DC']['pc'][:3]), list(r['DC']['h'][:3])))
        assert fam[r['key']] == (list(r['DC']['pc'][:3]), list(r['DC']['h'][:3])), 'boxes of a key differ'
    W6 = ' '.join(q(x) for x in cell)
    W3 = lambda s: ' '.join(q(cell[i]) for i in s)
    t = ti
    P = ['import NPAMMF2.LightC18FMMV2', 'import %s.UD' % mod] + ['import %s.L%d' % (mod, b) for b in range(nb)] + ['', 'set_option linter.all false', HDL,
         '/-! # %s.Piece (npaMMF2 emit_c18fmm_v2): the %s cone piece on chart C18F over w [%s, %s], q [%s, %s], s [%s, %s] from %d light records -/' % ((mod, lab) + tuple(cell) + (K,)), '', 'namespace %s' % mod, '',
         'open HA1.GK CHTail.GK L8B.F1.Iv HA1.GK.TM2 HRA1.RA NPAL1.RAG NPAL1.FNR', 'open KT4B (toCE toD)', 'open NPASUB NPASUB.SC', 'open NPRLC6.MC (PT)', 'open NPRLC6.HY (LF2)', 'open %s (KL KC esOf kcOK recAll)' % ns, 'open NPAMMF2.PC18FMM47 (TDM pairMM pieceC18FMM47)', '',
         'noncomputable section', '', 'def RcL : List KT4X.CRec := [%s]' % ', '.join('r%03d' % i for i in range(K)), 'def tagL : List (Fin 10) := [%s]' % ', '.join(str(G.k[r['key']]['i']) for r in recs),
         'def KcL : List KC := [%s]' % ',\n  '.join(('.m %d' % r['kc'][1]) if r['kc'][0] == 'm' else '.x ds%03d %s' % (i, tree(r['kc'][2])) for i, r in enumerate(recs)),
         'def cenL : List (List Int) := [%s]' % ', '.join(il(fam[k][0]) for k in G.keys), 'def widL : List (List Int) := [%s]' % ', '.join(il(fam[k][1]) for k in G.keys),
         'def rec (i : Fin %d) : KT4L.Rec := KT4X.ofC (RcL.getD i.val r000)' % K, 'def rcF (i : Fin %d) : Nat := KT4X.rcC (RcL.getD i.val r000)' % K, 'def tag (i : Fin %d) : Fin 10 := tagL.getD i.val 0' % K, 'def kcF (i : Fin %d) : KC := KcL.getD i.val (.m 0)' % K,
         'def cenK (a : Fin 10) : Nat → Int := fun t => (cenL.getD a.val []).getD t 0', 'def widK (a : Fin 10) : Nat → Int := fun t => (widL.getD a.val []).getD t 0',
         'def phL (a : Fin 10) : KT4L.LE := match a with'] + ['  | ⟨%d, _⟩ => ph%d' % (i, G.k[k]['kk']) for i, k in enumerate(G.keys)] + ['  | ⟨n + 10, h⟩ => absurd h (by omega)', '',
         'theorem hB : NPRLC.RC18.boxOKC18 %s = true := by decide +kernel' % W6,
         'theorem hq : ∀ a, NPRLC.PGTK.qchkN 3 (cenK a) (widK a) (NPRLC3.PC18FMP4.LK4 %s a) (NPRLC3.PC18FMP4.HK4 %s a) = true := by decide +kernel' % (W3((0, 2, 4)), W3((1, 3, 5)))] + [
         'theorem phEq%d : toCE (phL ⟨%d, by decide⟩) = NPRLC8.PC18FMM45.ePhMM D4.toKDataA aU ⟨%d, by decide⟩ := NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)' % (i, i, i) for i in range(10)] + [
         'theorem phEq : ∀ a : Fin 10, toCE (phL a) = NPRLC8.PC18FMM45.ePhMM D4.toKDataA aU a := fun a => match a with'] + ['  | ⟨%d, _⟩ => phEq%d' % (i, i) for i in range(10)] + ['  | ⟨n + 10, h⟩ => absurd h (by omega)', '',
         'theorem facts : ∀ i : Fin %d, KT4Y.FactsA (KL (tag i)) (rec i) (esOf phL (tag i) (kcF i)) (rcF i) := fun i => match i with' % K] + [
         '  | ⟨%d, _⟩ => KT4Y.cA2_facts %s.ok%d ok%03d' % (i, km, G.k[r['key']]['i'], i) for i, r in enumerate(recs)] + ['  | ⟨n + %d, h⟩ => absurd h (by omega)' % K, '',
         'theorem shp : ∀ i : Fin %d, shapeOK (twin (toD (KL (tag i)) (rec i))).toKDataA 3 (cenK (tag i)) (widK (tag i)) = true := by decide +kernel' % K,
         'theorem kcA : ∀ i : Fin %d, kcOK %s (tag i) (kcF i) = true := by decide +kernel' % (K, W6), '',
         'theorem okAll : ∀ i : Fin %d, NPRLC6.EK46.RecOKFE46 certAny NPAMMF2.YMM.kf6 (NPRL1.FS.inBoxS %s) NPRLC8.PC18FMM45.exnMM (NPRLC8.PC18FMM45.ePhMM D4.toKDataA aU) 3 cenK widK (tag i)' % (K, W6),
         '    (QsC (toD (KL (tag i)) (rec i))) (NPRL1.LGT.rectOf (fun _ => true) (rcF i)) (twin (toD (KL (tag i)) (rec i))) := fun i =>',
         '  recAll hB cenK widK hq phL D4.toKDataA aU phEq (tag i) (kcF i) (rec i) (rcF i) (facts i) (shp i) (kcA i) (fun _ => true)', '',
         'def td : TDM := ⟨%s, %s, %s, %s, %s⟩' % (il(t.LN), il(t.LD), ', '.join('(%d)' % x for x in t.KAP), il(t.M0), il(t.M1)),
         'def Rj (i : Nat) : NPTL1.PT2.RectZ := NPRL1.LGT.rectOf (fun _ => true) (KT4X.rcC (RcL.getD i r000))',
         'def check (i j : Nat) : Bool := pairMM td (Rj i) (Rj j) (tagL.getD i 0) (tagL.getD j 0)', 'theorem pairsOK : pairsB %d check = true := by decide +kernel' % K, '',
         '/-- **the piece** (light records, whole cell) -/', 'def piece : RGK1.D3G.PieceC (CHTail.LC.LeadCoreS 1) :=',
         '  pieceC18FMM47 certAny %s hB cenK widK hq D4 ellU D4_ok rfl rfl rfl aU (by decide +kernel) td (by decide +kernel) %d tag' % (W6, K),
         '    (fun i => QsC (toD (KL (tag i)) (rec i))) (fun i => NPRL1.LGT.rectOf (fun _ => true) (rcF i)) (fun i => twin (toD (KL (tag i)) (rec i))) okAll',
         '    (fun i j h => pairs_of_pairsB %d check pairsOK i j h) (by norm_num)' % K, '', 'end', '', 'end %s' % mod, '', '#print axioms %s.piece' % mod, '']
    files['Piece'] = '\n'.join(P).replace('\ndef ', '\nnoncomputable def ')
    for n, x in files.items():
        with open(os.path.join(base, n + '.lean'), 'w') as f:
            f.write(x)
    return [mod + '.LU', mod + '.UD'] + [mod + '.L%d' % b for b in range(nb)] + [mod + '.Piece']

def main():
    lab, seeds = sys.argv[1], sys.argv[2]
    if lab != 'MM':
        raise Fail('label %s: this emitter makes MM pieces only' % lab)
    cell = [Fr(x) for x in sys.argv[3:9]]
    gs = max(cell[1] ** k - cell[0] ** k for k in (1, 2, 3, 6)) / 2 + (cell[3] ** 3 - cell[2] ** 3) / 2 + (cell[5] - cell[4]) / 2
    if gs >= Fr(1, 4) - Fr(1, 2 ** 16):
        raise Fail("guard half widths %.4f" % float(gs))
    out, mod = sys.argv[9], sys.argv[10]
    recf = sys.argv[11] if len(sys.argv) > 11 and sys.argv[11] != '-' else None
    t0 = time.time()
    G = G6.load(os.path.join(DATA, 'lean6_%s.jl' % lab))
    SK = {}
    for l in open(os.path.join(DATA, 'sk2.txt')):
        w = l.split(' ', 2)
        SK[w[1]] = parse_sk(w[2])
    if recf and os.path.exists(recf):
        recs = [json.loads(l) for l in open(recf)]
    else:
        recs = records(lab + 'C18F', os.path.join(DATA, lab + '18.json'), seeds, cell, recf)
    if len(recs) != 120:
        raise Fail('records %d' % len(recs))
    recs.sort(key=lambda r: (G.k[r['key']]['i'], r['idx']))
    t1 = time.time()
    for r in recs:
        k = G.k[r['key']]
        DC = NL.cubic(r, k['rows'])
        bad = NL.fix_radii(DC)
        if bad is not None:
            raise Fail('enclosure %s:%s %.4f' % (r['key'], r['idx'], bad))
        r['DC'] = DC
        for n in ('ex', 'ey', 'dom'):
            if not nonzero(DC, WC.KO.tup(k[n])):
                raise Fail('nonzero %s %s:%s' % (n, r['key'], r['idx']))
        wide = [[1 << 100, -(1 << 100), 1 << 100, -(1 << 100)] for _ in range(7)]
        r['rect'] = NL.slots_ok(DC, wide)
    t2 = time.time()
    d0 = recs[0]['DC']
    W0 = complex(d0['cR'][0] / SC, d0['cI'][0] / SC)
    T = router(cell, G.pm, W0)
    TW = EM.twin()
    best, R, tab, cand = None, .0015, [], []
    T['F0'] = T['F'][0]
    while R < .2:
        Rr = int(R * SC)
        e = R3.ell_of(TW, T, Rr)
        ra = max(e) / Rr
        tab.append((round(R, 5), round(ra, 3)))
        if ra < .93:
            cand.append((Rr, e, ra))
        elif cand:
            break
        R *= 1.12
    for Rr, e, ra in reversed(cand):
        aU = Rr * Rr // SC
        ex = {}
        bad = None
        for r in recs:
            k = G.k[r['key']]
            if k['kk'] not in ex:
                ex[k['kk']] = WC.KO.tup(ephL(T, aU, k['eS'], k['eT']))
            if not passes(r['DC'], ex[k['kk']])[0]:
                bad = '%s:%s' % (r['key'], r['idx'])
                break
        if bad is None:
            best = (Rr, aU, e, ra)
            break
    if best is None:
        raise Fail('router tube %s' % tab[:12])
    T['R'], aU, ellU, ra = best
    ellU = [int(x) for x in ellU]
    t3 = time.time()
    print("U " + json.dumps({"pc": T["pc"], "h": T["h"], "cR": [T["cR"][0]], "cI": [T["cI"][0]], "V": T["V"], "rR": [T["R"]], "rI": [T["R"]]}), flush=True)
    nm = nx = nl = 0
    how = {}
    worst = 9.0
    for r in recs:
        k = G.k[r['key']]
        trees = [WC.KO.tup(x) for x in k['kills'] + k['hs']]
        names = k['kn'] + k['hn']
        Q = [EM.to_tuple(x) for x in r['Q']]
        pre = []
        for i, e in enumerate(trees):
            ok, mg = EM.posT4(r['D4'], EM.shK(e, Q, EM.KN))
            if ok and mg > KMARG / 2:
                pre.append((-round(min(mg, .5), 1), EM.tsize(e), i, mg))
        r['kc'] = None
        for _, _, i, mg in sorted(pre)[:4]:
            ok, m2 = passes(r['DC'], trees[i], KMARG / 2)
            if ok:
                r['kc'], r['how'] = ('m', i), '%s margin %.3g' % (names[i], m2)
                worst = min(worst, m2)
                how[names[i]] = how.get(names[i], 0) + 1
                nm += 1
                break
        if r['kc'] is None:
            if not k.get('facs'):
                raise Fail('kill %s:%s best %s' % (r['key'], r['idx'], sorted(pre)[:1]))
            kk = k['kk']
            C = Cert(G, SK, r['key'], r['DC'], [(cell[0] ** kk, cell[1] ** kk), (cell[2] ** 3, cell[3] ** 3), (cell[4], cell[5])])
            Tr = None
            for ml, md in ((40, 9), (400, 14)):
                Tr = C.search(ml, md)
                if Tr is not None:
                    break
            if Tr is None:
                raise Fail('kill certificate %s:%s' % (r['key'], r['idx']))
            ds = C.facts(Tr)
            if not C.check(Tr, ds):
                raise Fail('certificate check %s:%s' % (r['key'], r['idx']))
            s = json.dumps(Tr, default=str)
            n = s.count('"t"') + s.count('"h"') + s.count('"y"')
            r['kc'], r['how'] = ('x', ds, Tr), 'modulus certificate, %d leaves (%d H), %d facts' % (n, s.count('"h"'), sum((d[0] is not None) + (d[1] is not None) for d in ds))
            hk = 'modY' if '"y"' in s else 'modH' if '"h"' in s else 'mod'
            how[hk] = how.get(hk, 0) + 1
            nx += 1
            nl += n
    t4 = time.time()
    ti = G6.Ties(os.path.join(DATA, 'TieC18FMMV1.lean'), os.path.join(DATA, 'TieScaleC18FMMV1.lean'), cell)
    tg = [G.k[r['key']]['i'] for r in recs]
    w = {}
    for i in range(120):
        for j in range(i + 1, 120):
            m = EM.pairFE4(recs[i]['rect'], recs[j]['rect'], tg[i], tg[j], ti.C, ti.LN, ti.LD, ti.KAP)
            if m is None:
                raise Fail('pair %s:%s / %s:%s' % (recs[i]['key'], recs[i]['idx'], recs[j]['key'], recs[j]['idx']))
            w[m] = w.get(m, 0) + 1
    for r in recs:
        r['pack'] = LR.pack_crec(r['DC'], r['rect'])
    mods = write(out, mod, lab, G, recs, T, ellU, aU, cell, ti)
    print('EMITTED %s %s kills %s (trees %d least margin %.3g, certificates %d with %d leaves) router R %.4g ratio %.3f pairs %s modules %d | records %.0f s light %.0f s router %.0f s kills %.0f s rest %.0f s' % (
        mod, lab, how, nm, worst, nx, nl, T['R'] / SC, ra, w, len(mods), t1 - t0, t2 - t1, t3 - t2, t4 - t3, time.time() - t4), flush=True)

if __name__ == '__main__':
    try:
        main()
    except Fail as ex:
        print('FAIL %s' % ex, flush=True)
        sys.exit(3)
