import numpy as np

import mma_group_v2 as G2
import mma_grpm5_v1 as M5

T60 = 1 << 60
Stop = M5.Stop

class GroupN(M5.GroupN):
    k1sfirst = True

    def norms(self, ly, w, d, A, k):

        R = self.R
        fl = []

        def mul(a, b):
            m, g = R.cm_mul(ly, a, b)
            fl.append(bool(g))
            return m
        S, AD = R.cm_sub, R.cm_add
        X = lambda e: [mul(e[k - 1], w[0])] + [AD(e[i], mul(e[k - 1], w[i + 1])) for i in range(k - 1)]
        if k == 2:
            d1, a1 = X(d), X(A)
            det = lambda e, g: S(mul(e[0], g[1]), mul(e[1], g[0]))
            C = [det(d, d1), AD(det(A, d1), det(d, a1)), det(A, a1)]
        else:
            d1, a1 = X(d), X(A)
            d2, a2 = X(d1), X(a1)
            det = lambda e, g, q: AD(S(mul(e[0], S(mul(g[1], q[2]), mul(g[2], q[1]))), mul(e[1], S(mul(g[0], q[2]), mul(g[2], q[0])))), mul(e[2], S(mul(g[0], q[1]), mul(g[1], q[0]))))
            C = [det(d, d1, d2), AD(det(A, d1, d2), AD(det(d, a1, d2), det(d, d1, a2))), AD(det(A, a1, d2), AD(det(A, d1, a2), det(d, a1, a2))), det(A, a1, a2)]
        return C if all(fl) and all(m[2] < ly.HALF for m in C) else None

    def k1s(self, ly, V, w, k, klh, num):

        KL, (kl, kh), (nn, ll, zw) = self.KL, klh, num
        W = [complex(np.mean(np.broadcast_to(z, np.broadcast(*zw).shape))) for z in zw]
        ts = np.roots([1.0] + [-W[i] for i in range(k - 1, -1, -1)])
        ce = lambda v: 0j if v is None else complex(np.mean(v))
        ev = lambda q, t: sum(ce(v) * t ** i for i, v in enumerate(q))
        q = [1024 * abs(ev(nn, t)) / max(abs(ev(ll, t)), 1e-30) for t in ts]
        note = 'size ' + ' '.join('%.3g' % v for v in q)
        if max(q) < .97 * kl:
            o, VV, d, a = False, kl << 50, V[:k], V[k:]
        elif kh and min(q) > 1.03 * kh:
            o, VV, d, a = True, (1 << 70) // kh, V[k:], V[:k]
        else:
            return None, note + ' in between'
        C = self.norms(ly, w, d, a, k)
        if C is None:
            return None, note + ' layout'
        l = int(KL.lo_best(ly, C[k]))
        l -= (l >> 20) + 1
        if l <= 0 or not KL.lo_ok(ly, C[k], l):
            return None, note + ' norm'
        h = [int(KL.hiv(ly, m)) for m in C[:k]]
        le, ri = sum(h[j] * VV ** j * T60 ** (k - j) for j in range(k)), l * VV ** k
        note += ' ratio %.2e' % (le / ri)
        return ((o, l), note) if le < ri else (None, note)

    def exclN(self, ly, n, l, w, klh, num=None):

        self.k1s_ = None
        n0 = ''
        if self.k1sfirst and num is not None:
            r, n0 = self.k1s(ly, list(n) + list(l), w, len(n), klh, num)
            if r is not None:
                self.k1s_ = r
                return True, ('k1s',) + r, n0
        g, hs, w2 = super().exclN(ly, n, l, w, klh, num)
        return g, hs, w2 if g else '%s; %s' % (n0, w2)

    def tubeN(self, *args, **kw):
        t, w = super().tubeN(*args, **kw)
        if t is not None and isinstance(t.get('hints'), tuple) and t['hints'] and t['hints'][0] == 'k1s':
            t['k1s'] = (bool(t['hints'][1]), int(t['hints'][2]))
            del t['hints']
        return t, w
