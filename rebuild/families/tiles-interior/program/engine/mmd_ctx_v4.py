import numpy as np

import mmd_engine_v1 as E
import mmd_ctx_v3 as C3
from mmd_ctx_v3 import *
from mmd_ctx_v3 import UC, Q, even, to_chart, to_full

def _coef(m1, m2, T):
    m3 = 1 - m1 - m2
    om = (T + 1j) / (T - 1j)
    return np.array([m1 * m2 ** 2, 2 * m1 ** 2 * m2 * om, m1 ** 3 * om ** 2 + m2 ** 3 + m3 ** 3, 2 * m1 * m2 ** 2 * om, m1 ** 2 * m2 * om ** 2])

def follow1s(m1a, m2a, Ta, ua, m1b, m2b, Tb, hmin=1e-9):
    p0 = np.array([m1a, m2a, Ta], dtype=float)
    d = np.array([m1b, m2b, Tb], dtype=float) - p0
    r = np.roots(_coef(*p0))
    u = complex(r[np.argmin(np.abs(r - complex(ua)))])
    if not np.any(d):
        return u
    s, h, e = 0.0, 0.25, 1e-6
    while s < 1.0 - 1e-14:
        q = p0 + s * d
        c0 = _coef(*q)
        v = -np.polyval((_coef(*(q + e * d)) - _coef(*(q - e * d))) / (2 * e), u) / np.polyval(np.polyder(c0), u)
        gap = float(np.sort(np.abs(np.roots(c0) - u))[1])
        h = min(h, 1.0 - s, 0.2 * gap / max(abs(v), 1e-12))
        while True:
            r1 = np.roots(_coef(*(p0 + (s + h) * d)))
            g = u + h * v
            o = int(np.argmin(np.abs(r1 - g)))
            gap1 = float(np.sort(np.abs(r1 - r1[o]))[1])
            if abs(r1[o] - g) < 0.1 * min(gap, gap1):
                u, s, h = complex(r1[o]), s + h, 2 * h
                break
            h /= 2
            if h < hmin:
                raise RuntimeError('follow1: double root on the segment near s = %.6f (T %.6f)' % (s, Ta + s * (Tb - Ta)))
    return u

E.follow1 = follow1s

class Ctx(C3.Ctx):
    def root_at(self, m1, m2, T):
        t3 = self.S['t'] ** 3
        i0 = int(np.argmin(np.abs(t3 - T)))
        T0, a0 = float(t3[i0]), complex(self.S['a'][i0])
        u0 = min(E.roots_at(self.m1c, self.m2c, T0), key=lambda u: abs(u * u - a0))
        return complex(follow1s(self.m1c, self.m2c, T0, u0, m1, m2, T))

    def move_class(self, full, p0, u0, p1, depth=16, n0=8):

        from ptm_pp_gen_v1 import newton
        P = self.P
        chart, z = to_chart(full)
        ukey = (p0, p1, round(u0.real, 9), round(u0.imag, 9))

        def step(z, chart, u, s0, s1, dep):
            q = [p0[i] + s1 * (p1[i] - p0[i]) for i in range(3)]
            v = UC.get((ukey, s1))
            if v is None:
                qa = [p0[i] + s0 * (p1[i] - p0[i]) for i in range(3)]
                v = UC[(ukey, s1)] = E.follow1(qa[0], qa[1], qa[2], u, q[0], q[1], q[2])
            try:
                z1, err = newton(P.system_for(chart), [np.array([w], dtype=complex) for w in z], self.base_at(q[0], q[1], v * v), iters=6)
                z1 = [complex(w[0]) for w in z1]
            except np.linalg.LinAlgError:
                z1, err = list(z), float('inf')
            mv = max(abs(x - y) for x, y in zip(z1, z))
            if np.isfinite(err) and err <= 1e-9 and mv < 0.15 and abs(v - u) < 0.2 * abs(u):
                return z1, complex(v), True
            if dep <= 0:
                return z1, complex(v), False
            sm = 0.5 * (s0 + s1)
            zm, um, ok = step(z, chart, u, s0, sm, dep - 1)
            return step(zm, chart, um, sm, s1, dep - 1) if ok else (zm, um, False)
        u, ok_all = u0, True
        for k in range(n0):
            z, u, ok = step(z, chart, u, k / n0, (k + 1) / n0, depth)
            ok_all = ok_all and ok
            c2, z2 = to_chart(to_full(chart, z))
            if c2 != chart:
                chart, z = c2, z2
        return to_full(chart, z), ok_all
