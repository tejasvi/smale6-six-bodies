"""dz_float_v1.py: T1 angles of all sign codes at a state, in floating point; pair tubes of a table"""
import json, cmath, math, sys
sys.set_int_max_str_digits(0); S64 = 2.0 ** 64
E98 = [(0, -3, -2), (0, -7, -2), (0, -6, 1), (0, 9, 1), (0, 13, 2), (0, 5, 0), (0, 5, 0), (0, 6, 0), (0, 2, 0), (0, -1, 0)]
E175 = [(0, 6, -2), (0, -7, -2), (0, -6, 1), (0, 8, 1), (0, 2, 2), (0, 1, 0), (0, 0, 0), (0, 7, 0), (0, 2, 0), (0, 0, 0)]
class FT:
    def __init__(s, d):
        s.id, s.J = d['id'], d['J']; s.c = [v / S64 for v in d['c']]; s.h = [v / S64 for v in d['h']]; s.E = E98 if '0098' in d['chart'] else E175; s.e0 = 12 if d['chart'] == 'G0175H2' else 2
        s.P = [[(tuple(m[0]), complex(m[1] / S64, m[2] / S64)) for m in P if abs(m[1]) + abs(m[2]) > 1e9] for P in d['centre_poly']]; s.rad = d['radius']
    def val(s, t):
        pw = [[1.0] for _ in range(3)]
        for k in range(3):
            for _ in range(10): pw[k].append(pw[k][-1] * t[k])
        return [sum(c * pw[0][e[0]] * pw[1][e[1]] * pw[2][e[2]] for e, c in P) for P in s.P]
    def state(s, t, w=None, sg=1):
        y = s.val(t); w = sg * cmath.sqrt(y[19]) if w is None else w; v = [y[10 + j] if j < s.J else 1.0 if j == s.J else y[9 + j] for j in range(10)]; x = [s.c[k] + s.h[k] * t[k] for k in range(3)]
        u = [x[1] ** s.E[j][1] * x[2] ** s.E[j][2] * (y[j] + w * v[j]) for j in range(10)]; u = [math.sqrt(x[2]) * q if j < 4 else q for j, q in enumerate(u)]
        a2 = x[1] ** 12; a1 = x[2] ** 3 * a2; a0 = x[0] ** s.e0 * a1; return (a0, a1, a2, 1.0), u, y[19], w
def load(p='tubes.jsonl', pre='FT0098H8J6'): return {d['id']: FT(d) for d in map(json.loads, open(p)) if d['id'].startswith(pre)}
def quad(a, b, c): d = cmath.sqrt(b * b - 4 * a * c); return (-b + d) / (2 * a), (-b - d) / (2 * a)
def frames(m, u, tol=1e-3):
    """position pairings: (res, Z, W)"""
    R = u[9]; out = []
    for z0 in quad(R, -(u[5] + R - u[6]), u[5]):
        for z1 in quad(R, -(u[7] + R - u[8]), u[7]):
            x0, x1 = u[5] / z0, u[7] / z1; r = abs((z0 - z1) * (x0 - x1) - u[4])
            if r < tol: M = sum(m); c = (m[0] * z0 + m[1] * z1 + m[3]) / M; e = (m[0] * x0 + m[1] * x1 + m[3] * R) / M; out.append((r, [z0 - c, z1 - c, -c, 1 - c], [x0 - e, x1 - e, -e, R - e]))
    return out
def t1(m, Z):
    """sorted angles of i w_a / v_b to the positive half line"""
    y = [1 / cmath.sqrt(z) for z in Z]; W = [sum(m[j] * (-1 if c >> j & 1 else 1) * y[j] for j in range(4)) for c in range(16)]; r = []
    for a in range(16):
        for b in range(16):
            if W[b] != 0 and W[a] != 0: r.append((abs(cmath.phase(1j * W[a] / W[b])), a, b, abs(W[a] / W[b])))
    r.sort(); return r
