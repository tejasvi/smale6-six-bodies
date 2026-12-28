import math

import numpy as np

import fmir_v1 as M

_B = {}

def binom(n):
    if n not in _B:
        _B[n] = np.array([[math.comb(k, j) if j <= k else 0 for k in range(n)] for j in range(n)], float)
    return _B[n]

def smat(n, m, h):
    p = np.array([[m ** (k - j) if k >= j else 0.0 for k in range(n)] for j in range(n)])
    return binom(n) * p * (h ** np.arange(n))[:, None]

def shift(c, box):

    n = c.shape[1]
    for ax, (m, h) in enumerate(box):
        if m != 0.0 or h != 1.0:
            c = np.moveaxis(np.tensordot(smat(n, m, h), c, axes=(1, ax + 1)), 0, ax + 1)
    return c

def kapT(T):
    if T <= 0:
        return math.inf
    t = T ** (1.0 / 3)
    return 1 + (t + 1 / t) ** 3

def conj(m):
    return M.Mod(np.conj(m.c), m.L, m.e, m.deg)

class Killer:
    def __init__(self, X):
        self.X = X
        self.kp = {}

    def progs(self, ch):
        if ch not in self.kp:
            X = self.X
            Bk = X.P.Builder(M.ULP ** -1 if False else 1 << 60, 5)
            n, l = X.PDT.V1.kq(Bk, '12' in ch, '13' in ch)
            prog, pos = Bk.emit([n, l])
            self.kp[ch] = (prog, [pos[n], pos[l]]) + tuple(X.KH.program(ch))
        return self.kp[ch]

    def data(self, ch, K, rad, pins, D):

        p1, o1, p2, o2 = self.progs(ch)
        f = [M.poly(K[:, q], e=rad[:, q]) for q in range(5)]
        r1 = M.run(p1, f, pins, D, outs=o1)
        r2 = M.run(p2, f, pins, D, outs=list(o2))
        N, L = r1[o1[0]], r1[o1[1]]
        A, NH = r2[o2[0]], r2[o2[1]]
        p4, p5 = M.mul(N, conj(L), D), M.mul(NH, conj(A), D)
        n2, l2 = M.mul(N, conj(N), D), M.mul(L, conj(L), D)
        w = M.mul(p5, p4, D)
        out = []
        n = D + 1
        nc = K.shape[0]
        for i in range(nc):
            C = np.zeros((5, n, n, n))
            for q, (m, part, sg) in enumerate(((p5, 'i', 1), (p4, 'i', 1), (l2, 'r', 1), (n2, 'r', 1), (w, 'r', -1))):
                c = m.c[min(i, m.c.shape[0] - 1)]
                k = c.shape[0]
                C[q, :k, :k, :k] = sg * (c.imag if part == 'i' else c.real)
            out.append((C, np.array([float(np.broadcast_to(m.e, (nc,))[i]) for m in (p5, p4, l2, n2, w)])))
        return out

    @staticmethod
    def tree(C, e, T0, T1, maxleaf=32, margin=1.02):

        cnt = [0]

        def rec(box, dep):
            S = shift(C, box)
            m, h = box[2]
            Tm, Th = 0.5 * (T0 + T1) + 0.5 * (T1 - T0) * m, 0.5 * (T1 - T0) * h
            kl, kh = kapT(Tm + Th), kapT(Tm - Th)
            best = None
            P = [(0, S[0], e[0], 0), (1, S[1], e[1], 0), (2, kl * kl * S[2] - S[3], kl * kl * e[2] + e[3], 1)]
            if math.isfinite(kh) and kh < 1e9:
                P.append((3, S[3] - kh * kh * S[2], kh * kh * e[2] + e[3], 1))
            P.append((4, S[4], e[4], 1))
            for kind, p, er, sided in P:
                c0 = p[0, 0, 0]
                rest = float(np.abs(p).sum()) - abs(c0)
                a = c0 if sided else abs(c0)
                mg = (a - margin * (rest + er)) / (abs(c0) + rest + er + 1e-300)
                if best is None or mg > best[0]:
                    best = (mg, kind, p, er)
                if mg > 0:
                    cnt[0] += 1
                    return ('leaf', kind)
            if dep >= 9 or cnt[0] >= maxleaf:
                return None

            p = np.abs(best[2])
            v = [float(p.sum() - p[0].sum()), float(p.sum() - p[:, 0].sum()), float(p.sum() - p[:, :, 0].sum())]
            ax = int(np.argmax(v))
            kids = []
            for s in (-1, 1):
                b2 = list(box)
                b2[ax] = (box[ax][0] + s * box[ax][1] / 2, box[ax][1] / 2)
                r = rec(b2, dep + 1)
                if r is None or cnt[0] > maxleaf:
                    return None
                kids.append(r)
            return (ax, kids[0], kids[1])
        t = rec([(0.0, 1.0)] * 3, 0)
        return (cnt[0] if t is not None else 0), t
