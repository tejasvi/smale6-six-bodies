#!/usr/bin/env python3
"""the floating-point part of the pair-tube generators in C (pk2k_v3.so, pf_solve): program values, gradients and Newton. Replaces the point-by-point Python loops eval_prog / rows_jac /
solve_y of pk2_gen_v5 .. v17.  To port your own copy of the generator, delete the bodies of these functions inside main() and write
    FV = FC.View()
    def rows_jac(dat, u, xi, y, want_gE=False): return FC.rows_jac(FV, prog, out, regE, nu, KP, dat, u, xi, y, want_gE)
    def solve_y(dat, u, xi, y0): return FC.solve_y(FV, prog, out, regE, nu, KP, dat, u, xi, y0, rsk)
(View keeps the values of the parameter, B0, B1 and lambda polynomials at the last u; extra data keys are ignored: extend View.at if your program has more inputs).  compile_polys(list of dy_poly triples) gives fast evaluation of many
polynomials at one point.  Floating point only: the last digits differ from the Python loops, the exact test decides as before."""
import ctypes, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); _l = ctypes.CDLL(HERE + '/pk2k_v3.so'); OPC = dict(var=0, cst=1, add=2, sub=3, mul=4, neg=5, kmul=6, pow=7, cstD=8); _P = {}; _V = ctypes.c_void_p; _l.pf_solve.argtypes = [ctypes.c_int] + [_V] * 5 + [ctypes.c_int] * 3 + [_V] * 3 + [ctypes.c_double, ctypes.c_int] + [_V] * 4


def _prog(prog, out):
    k = id(prog)
    if k not in _P or _P[k][0] is not prog or _P[k][1] is not out:
        n = len(prog); op, a, b = np.zeros(n, np.int32), np.zeros(n, np.int32), np.zeros(n, np.int32); c = np.zeros(n, complex)
        for i, t in enumerate(prog):
            op[i] = OPC[t[0]]
            if t[0] in ('add', 'sub', 'mul', 'pow'): a[i], b[i] = t[1], t[2]
            elif t[0] in ('var', 'neg'): a[i] = t[1]
            elif t[0] == 'cst': c[i] = complex(t[1], t[2])
            elif t[0] == 'cstD': c[i] = complex(t[1], t[2]) / 2.0 ** t[3]
            elif t[0] == 'kmul': a[i] = t[1]; c[i] = complex(t[2], t[3])
        _P[k] = (prog, out, n, op, a, b, c, np.array(out, np.int32))
    return _P[k][2:]


def run(prog, out, regE, nu, KP, env, y, rsk, tol, maxit):
    n, op, a, b, c, o = _prog(prog, out); y = np.array(y, complex); env = np.ascontiguousarray(env, complex); rsk = np.ascontiguousarray(rsk, float); F, J, v, g = np.zeros(nu, complex), np.zeros((nu, nu), complex), np.zeros(1, complex), np.zeros(nu, complex); assert len(env) >= KP
    r = _l.pf_solve(n, op.ctypes.data, a.ctypes.data, b.ctypes.data, c.ctypes.data, o.ctypes.data, -1 if regE is None else regE, nu, KP, env.ctypes.data, y.ctypes.data, rsk.ctypes.data, tol, maxit, F.ctypes.data, J.ctypes.data, v.ctypes.data, g.ctypes.data)
    if r < 0: raise np.linalg.LinAlgError('pf_solve rc %d' % r)
    return y, F, J, v[0], g, r


def compile_polys(ps):
    """ps: dy_poly triples (re, im, ex) or plain dicts {monomial: complex}; returns f(u) = array of the values"""
    ex = [p if isinstance(p, dict) else p[2] for p in ps]; ms = sorted(set(m for e in ex for m in e)); C = np.zeros((len(ex), max(1, len(ms))), complex); ix = {m: i for i, m in enumerate(ms)}
    for i, e in enumerate(ex):
        for m, c in e.items(): C[i, ix[m]] += c
    E = np.array(ms or [(0, 0, 0)], int); d = int(E.max()) + 1

    def f(u): w = np.array([[x ** k for k in range(d)] for x in u]); return C @ (w[0][E[:, 0]] * w[1][E[:, 1]] * w[2][E[:, 2]])
    return f


class View:
    def __init__(s): s.dat = None; s.u = None

    def at(s, dat, u):
        if s.dat is not dat:
            s.dat = dat; s.u = None; s.N = len(dat['B0']); s.nl = [len(q) for q in dat['lam']]; s.K = max(s.nl) if s.nl else 0; ps = list(dat['p']) + list(dat['B0']) + list(dat['B1'])
            for q in dat['lam']: ps += list(q) + [{}] * (s.K - len(q))
            s.f = compile_polys(ps)
        k = np.asarray(u, float).tobytes()
        if s.u != k: s.u = k; w = s.f(np.asarray(u, float)); N = s.N; s.p, s.B0, s.B1, s.L = w[:3].real.astype(complex), w[3:3 + N], w[3 + N:3 + 2 * N], w[3 + 2 * N:].reshape(len(s.nl), s.K)
        return s.p, s.B0, s.B1, s.L

    def env(s, dat, u, xi): p, B0, B1, L = s.at(dat, u); return np.concatenate([p, B0 + B1 * xi, L @ (complex(xi) ** np.arange(s.K))])


def rows_jac(FV, prog, out, regE, nu, KP, dat, u, xi, y, want_gE=False):
    _, F, J, v, g, _ = run(prog, out, regE, nu, KP, FV.env(dat, u, xi), y, np.ones(nu), -1., 0); return (F, J, v, g) if want_gE else (F, J, v)


def solve_y(FV, prog, out, regE, nu, KP, dat, u, xi, y0, rsk): return run(prog, out, None, nu, KP, FV.env(dat, u, xi), y0, rsk, 1e-15, 40)[0]
