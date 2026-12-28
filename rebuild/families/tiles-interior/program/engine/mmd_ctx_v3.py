import json
import os

import numpy as np

import mmd_engine_v1 as E
UC = {}

Q = 1 << 30

def even(x):
    return 2 * int(round(x * Q / 2))

def to_chart(full):
    h = full[2:]
    chart = tuple(k for k, v in zip(('12', '13', '23'), h) if abs(1 / v) < 0.5)
    return chart, [full[0], full[1]] + [(1 / v if k in chart else v) for k, v in zip(('12', '13', '23'), h)]

def to_full(chart, z):
    return [z[0], z[1]] + [(1 / z[2 + i] if k in chart else z[2 + i]) for i, k in enumerate(('12', '13', '23'))]

class Ctx:
    def __init__(self, P, boxes, box, j, end2):
        if box[0] in 'mp':
            box = box.replace('m', '-').replace('p', '+')
        self.P, self.box, self.j = P, box, j
        self.b = E.load_box(boxes, box)
        self.S = dict(np.load(os.path.join(end2, 'states_%d.npz' % j)))
        self.tl = json.load(open(os.path.join(end2, 'tiles_%d.json' % j)))
        self.END = set(self.tl['end'])
        self.m1c, self.m2c = self.b['m1q'] / Q, self.b['m2q'] / Q
        self.T02 = float(self.S['t'][0]) ** 3
        self.u02 = min(E.roots_at(self.m1c, self.m2c, self.T02), key=lambda u: abs(u * u - complex(self.S['a'][0])))

    def root_at(self, m1, m2, T):
        return complex(E.follow1(self.m1c, self.m2c, self.T02, self.u02, m1, m2, T))

    @staticmethod
    def base_at(m1, m2, av):
        m3 = 1 - m1 - m2
        return [np.array([v], dtype=complex) for v in (m1, m2, m3, av, -m3 * av / (m1 * av + m2))]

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
            z1, err = newton(P.system_for(chart), [np.array([w], dtype=complex) for w in z], self.base_at(q[0], q[1], v * v), iters=6)
            z1 = [complex(w[0]) for w in z1]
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

    def classes_at(self, pc, labels):

        S = self.S
        i0 = int(np.argmin(np.abs(S['t'] ** 3 - pc[2])))
        p0 = (self.m1c, self.m2c, float(S['t'][i0]) ** 3)
        us0 = self.root_at(*p0)
        out, bad = {}, []
        for k in labels:
            f0 = [complex(S['x'][i0, k]), complex(S['y'][i0, k])] + [complex(S['g'][i0, q, k]) for q in range(3)]
            out[k], ok = self.move_class(f0, p0, us0, pc, n0=16)
            if not ok:
                bad.append(k)
        return out, bad
