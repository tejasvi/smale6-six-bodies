import math

import numpy as np

import killtree_v1 as KT
from fastplan_v2 import TOP, half, leaf_data

COST_LEAF, COST_BASE = 0.09, {(1,): 0.13, (2, 3): 0.16, (0,): 0.18, (1, 2, 3): 0.22, (0, 1, 2, 3, 4): 0.36}
OLD7, OLD8 = 1.0, 1.6
_TAB, _PROG = {}, {}

def nleaf(t):
    return 1 if t[0] == 'leaf' else nleaf(t[1]) + nleaf(t[2])

def grow(C, e, Tc, dT, kinds, maxleaf, safe=1.02):

    cnt = [0]

    def rec(P, dep):
        cn, hn, k = P
        box = [(cn[i] / 2.0 ** k, hn[i] / 2.0 ** k) for i in range(3)]
        S = KT.shift(C, box)
        Tm, Th = (Tc + dT * box[2][0]) / 2.0 ** 30, dT * box[2][1] / 2.0 ** 30
        best = None
        for kd in kinds:
            if kd == 2:
                kl = KT.kapT(Tm + Th) * (1 - 2e-3)
                p, er, sided = kl * kl * S[2] - S[3], kl * kl * e[2] + e[3], True
            elif kd == 3:
                if Tm - Th <= 1e-9:
                    continue
                kh = KT.kapT(Tm - Th) * (1 + 2e-3)
                if not kh < 1e6:
                    continue
                p, er, sided = S[3] - kh * kh * S[2], kh * kh * e[2] + e[3], True
            else:
                p, er, sided = S[{0: 0, 1: 1, 4: 4}[kd]], e[{0: 0, 1: 1, 4: 4}[kd]], kd == 4
            c0 = p[0, 0, 0]
            rest = float(np.abs(p).sum()) - abs(c0)
            a0 = c0 if sided else abs(c0)
            if a0 > safe * (rest + er) + 1e-14:
                cnt[0] += 1
                return ('leaf', leaf_data(kd, P, Tc, dT))
            mg = (a0 - rest - er) / (abs(c0) + rest + er + 1e-300)
            if best is None or mg > best[0]:
                best = (mg, p, er)
        if best is None or dep >= 9 or cnt[0] + 2 > maxleaf:
            return None
        p = np.abs(best[1])
        v = [float(p.sum() - p[0].sum()), float(p.sum() - p[:, 0].sum()), float(p.sum() - p[:, :, 0].sum())]
        ax = int(np.argmax(v))
        lo = rec(half(P, ax, -1), dep + 1)
        if lo is None:
            return None
        up = rec(half(P, ax, 1), dep + 1)
        return None if up is None else (ax, lo, up)
    return rec(TOP, 0)

def propose(C, e, Tc, dT, maxleaf=20):

    best = None
    for ks, b0 in COST_BASE.items():
        lim = maxleaf if best is None else min(maxleaf, int((best[0] - b0) / COST_LEAF))
        if lim < 1:
            continue
        t = grow(C, e, Tc, dT, ks, lim)
        if t is not None:
            c = b0 + COST_LEAF * nleaf(t)
            if best is None or c < best[0]:
                best = (c, t)
    return best

class Exact:

    def __init__(self, X, c, ch, cen, rad, hi):
        R, KL = X.R, X.KL
        l6 = c['ly']
        self.R, self.KL = R, KL
        self.ly, pins = (c['H']['ly'], c['H']['PINSH']) if hi else (l6, c['PINS'])
        ly = self.ly
        f = [R.cm_adde(X.SDA.up(l6, ly, p) if hi else R.cm_mk(ly, *p)[0], r) for p, r in zip(cen, rad)]
        conj = lambda M: (M[0], -M[1], M[2], M[3])
        if ch not in _PROG:
            Bk = X.P.Builder(1 << 60, 5)
            n_, l_ = X.PDT.V1.kq(Bk, '12' in ch, '13' in ch)
            pr_, pos_ = Bk.emit([n_, l_])
            _PROG[ch] = (pr_, [pos_[n_], pos_[l_]])
        prog, KO = _PROG[ch]
        res, okq = R.eval_prog(ly, prog, f, pins, [])
        N, Lq = R.node_at(res, KO[0]), R.node_at(res, KO[1])
        hp, ho = X.KH.program(ch)
        res, okh = R.eval_prog(ly, hp, f, pins, [])
        A, NH = R.node_at(res, ho[0]), R.node_at(res, ho[1])
        no = ((0, 0, 0, 0), False)
        self.a, self.b, self.p4 = (R.cm_mul(ly, N, conj(N)), R.cm_mul(ly, Lq, conj(Lq)), R.cm_mul(ly, N, conj(Lq))) if okq else (no, no, no)
        self.p5 = R.cm_mul(ly, NH, conj(A)) if okh else no
        self.w = R.cm_mul(ly, self.p5[0], self.p4[0]) if self.p5[1] and self.p4[1] else no

    def floats(self):
        n = self.ly.d + 1
        C = np.zeros((5, n, n, n))
        e = np.zeros(5)
        for q, ((M, ok), part, sg) in enumerate(((self.p5, 1, 1), (self.p4, 1, 1), (self.b, 0, 1), (self.a, 0, 1), (self.w, 0, -1))):
            if not ok:
                e[q] = 1e30
                continue
            for a_, v in (self.ly.unpack(M[part]) if M[part] else {}).items():
                C[(q,) + tuple(a_)] = sg * v / 2.0 ** 60
            e[q] = M[3] / 2.0 ** 60
        return C, e

    def sign(self, d):

        R, (kd, _, _, kl, _, _, kh) = self.R, d
        if kd in (0, 1):
            M, ok = self.p5 if kd == 0 else self.p4
            return (M[1], 0, M[2], M[3]), ok
        if kd in (2, 3):
            ok = self.a[1] and self.b[1] and (kd == 2 or kh > 0)
            if not ok:
                return (0, 0, 0, 0), False
            a, b = R.cm_smul(1 << 20, self.a[0]), R.cm_smul(kl * kl if kd == 2 else kh * kh, self.b[0])
            M = R.cm_sub(b, a) if kd == 2 else R.cm_sub(a, b)
            return (M[0], 0, M[2], M[3]), True
        M = R.cm_neg(self.w[0])
        return (M[0], 0, M[2], M[3]), self.w[1]

    def leaf(self, d, P):
        ly, KL, R = self.ly, self.KL, self.R
        M, ok = self.sign(d)
        if not ok or not M[2] < ly.HALF:
            return False
        M = subst(ly, M, P)
        if d[0] in (0, 1):
            return bool(KL.lo_ok(ly, M, 1))
        c0 = KL.dig0(ly, M[0])
        Df = R.cm_sub((c0, 0, abs(c0), 0), (M[0], 0, M[2], M[3]))
        return Df[2] < ly.HALF and KL.hiv(ly, Df) < max(c0, 0)

    def tree(self, t, P=TOP):
        if t[0] == 'leaf':
            return self.leaf(t[1], P)
        return self.tree(t[1], half(P, t[0], -1)) and self.tree(t[2], half(P, t[0], 1))

def table(ly, P):
    key = (ly.d, P)
    if key not in _TAB:
        if len(_TAB) > 400:
            _TAB.clear()
        cn, hn, k = P
        out = {}
        for a in ly.K:
            a = tuple(a)
            e = [[math.comb(a[i], j) * cn[i] ** (a[i] - j) * hn[i] ** j for j in range(a[i] + 1)] for i in range(3)]
            sc = k * (3 * ly.d - sum(a))
            out[a] = [((j0, j1, j2), (v0 * v1 * v2) << sc) for j0, v0 in enumerate(e[0]) for j1, v1 in enumerate(e[1]) for j2, v2 in enumerate(e[2]) if v0 * v1 * v2]
        _TAB[key] = out
    return _TAB[key]

def subst(ly, M, P):

    k = P[2]
    if k == 0:
        pass
    Q = 1 << (3 * k * ly.d)
    tab, T = table(ly, P), {}
    for a, c in (ly.unpack(M[0]) if M[0] else {}).items():
        if c:
            for j, v in tab[tuple(a)]:
                T[j] = T.get(j, 0) + c * v
    nd = {j: (2 * v + Q) // (2 * Q) for j, v in T.items()}
    err = sum(abs(v - Q * nd[j]) for j, v in T.items())
    return ly.pack(nd) if nd else 0, 0, sum(abs(v) for v in nd.values()), M[3] + -(-err // Q)

def cost(s):

    kd = s['kd']
    if kd == 9:
        return s['cost'] * (1.0 if s['lay'] == 6 else 3.4)
    if kd == 8:
        return OLD8 * s['leaves'] * (1.0 if s['lay'] == 6 else 3.4)
    return OLD7 if kd == 7 else 0.25

def best(X, c, ch, t, maxleaf=20, stat=None):

    old = cost(t['sing'])
    for hi in (False, True):
        if old <= (1.0 if hi else 0.2):
            return None
        E = Exact(X, c, ch, t['cenD'], t['rad'], hi)
        C, e = E.floats()
        f = 3.4 if hi else 1.0
        for safe_leaf in (maxleaf if not hi else maxleaf // 2,):
            r = propose(C, e, c['Tcq'], c['dTq'], min(safe_leaf, max(1, int(old / f / COST_LEAF))))
            if r is not None and r[0] * f < old:
                if E.tree(r[1]):
                    return dict(kd=9, l=0, lm=0, tree=r[1], lay=E.ly.d, leaves=nleaf(r[1]), cost=r[0])
                if stat is not None:
                    stat['exact_no'] = stat.get('exact_no', 0) + 1
    return None
