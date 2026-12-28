#!/usr/bin/env python3
"""Floating-point side: systems of polynomial equations as straight-line programs, Newton steps, continuation over a torus of parameters, Fourier fits of the centre polynomials, and the loop that finds the radii."""
import os
import sys
import itertools
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ptmc1_base_v1 as B  # noqa: E402
import ptmc1_rb_v1 as RB  # noqa: E402


# ---------------------------------------------------------------- layout helpers (mirror Lay has no pack)
def monos(n, d):
    out = [a for k in range(d + 1) for a in itertools.product(range(k + 1), repeat=n) if sum(a) == k]
    out.sort(key=lambda a: (sum(a), tuple(-x for x in a)))
    return out


def idx(ly, a):
    D = 2 * ly.d + 1
    return sum(x * D ** i for i, x in enumerate(a))


def pack(ly, co):
    return sum(int(c) << (ly.s * idx(ly, a)) for a, c in co.items() if c)


def model_pair(ly, co, keep_bits=None):
    """"""
    vals = {a: complex(c) for a, c in co.items() if sum(a) <= ly.d}
    re = {a: int(round(v.real * ly.ONE)) for a, v in vals.items()}
    im = {a: int(round(v.imag * ly.ONE)) for a, v in vals.items()}
    if keep_bits:
        mx = max([abs(x) for x in list(re.values()) + list(im.values())] + [1])
        drop = max(0, mx.bit_length() - keep_bits)
        if drop:
            re = {a: (x >> drop) << drop for a, x in re.items()}
            im = {a: (x >> drop) << drop for a, x in im.items()}
    return (pack(ly, re), pack(ly, im))


# ---------------------------------------------------------------- float evaluation of emitted programs
def fevalP(prog, fins, pins, SC):
    """"""
    one = 2.0 ** SC
    res = []

    def getB(x):
        i = len(res) - 1 - (x - 1 if x >= 1 else 0)
        return res[i] if 0 <= i < len(res) else 0.0
    for nd in prog:
        t = nd[0]
        if t == 'fv':
            res.append(fins[nd[1]])
        elif t == 'pv':
            res.append(pins[nd[1]] if nd[1] < len(pins) else 0.0)
        elif t == 'cst':
            res.append(complex(nd[1] / one, nd[2] / one))
        elif t == 'add':
            res.append(getB(nd[1]) + getB(nd[2]))
        elif t == 'sub':
            res.append(getB(nd[1]) - getB(nd[2]))
        elif t == 'neg':
            res.append(-getB(nd[1]))
        elif t == 'mul':
            res.append(getB(nd[1]) * getB(nd[2]))
        elif t == 'smul':
            res.append(nd[1] * getB(nd[2]))
        else:
            raise ValueError(nd)
    return res


class FSys:
    """float system of a Kind (FP / FO rows, JP / JO Jacobian from diffP)."""

    def __init__(self, K, SC):
        self.K, self.SC, self.m = K, SC, K['m']

    def F(self, z, p):
        r = fevalP(self.K['FP'], z, p, self.SC)
        return [r[k] for k in self.K['FO']]

    def J(self, z, p):
        r = fevalP(self.K['JP'], z, p, self.SC)
        return [[r[k] for k in row] for row in self.K['JO']]

    def Fm(self, z, p):
        F = self.F(z, p)
        shp = np.broadcast(*z, *[np.asarray(q) for q in p]).shape
        return np.stack([np.broadcast_to(np.asarray(f, dtype=complex), shp) for f in F], -1)

    def Jm(self, z, p):
        J = self.J(z, p)
        shp = np.broadcast(*z, *[np.asarray(q) for q in p]).shape
        return np.stack([np.stack([np.broadcast_to(np.asarray(J[i][j], dtype=complex), shp) for j in range(self.m)], -1)
                         for i in range(self.m)], -2)


def newton(fs, z, p, iters=6):
    err = np.inf
    for _ in range(iters):
        dz = np.linalg.solve(fs.Jm(z, p), fs.Fm(z, p)[..., None])[..., 0]
        z = [z[k] - dz[..., k] for k in range(fs.m)]
        err = float(np.max(np.abs(dz)))
    return z, err


def torus(n, N):
    w = np.exp(2j * np.pi * np.arange(N) / N)
    return [g.ravel() for g in np.meshgrid(*([w] * n), indexing='ij')]


def fft_coeffs(vals, n, N, d):
    """vals (N^n,) -> (dict a -> c for |a| <= d, tail = sum |c_a| over the other modes with a_i < N / 2)."""
    C = np.fft.fftn(vals.reshape((N,) * n)) / (N ** n)
    co = {a: C[a] for a in monos(n, d)}
    tail = sum(abs(C[a]) for a in itertools.product(range(N // 2), repeat=n) if sum(a) > d)
    return co, float(tail)


def peval(co, Z):
    acc = 0
    for a, c in co.items():
        t = c
        for zi, ai in zip(Z, a):
            if ai:
                t = t * zi ** ai
        acc = acc + t
    return acc


def base_arrays(c, h, Z, sig):
    return [ci + sig * hi * zi for ci, hi, zi in zip(c, h, Z)]


def track(fs, seed, c, h, Z, nsteps=40):
    z = [np.full(Z[0].shape, complex(v), dtype=complex) for v in seed]
    ok = True
    for sig in np.linspace(0.0, 1.0, nsteps + 1)[1:]:
        z, err = newton(fs, z, base_arrays(c, h, Z, sig), iters=4)
        if not np.isfinite(err) or err > 1e-3:
            ok = False
    z, err = newton(fs, z, base_arrays(c, h, Z, 1.0), iters=3)
    return z, bool(ok and np.isfinite(err) and err < 1e-9), err


# ---------------------------------------------------------------- exact radii loop on tubeCheckF
def check(ly, K, cenD, rad, YD, ps):
    diag = []
    ok = RB.tubeCheckF(ly, K['FP'], K['FO'], K['JP'], K['JO'], cenD, rad, YD, ps, [], diag)
    rows = [x for x in diag if x[0] == 'rowF']
    guards = [x for x in diag if x[0] == 'tube_guards']
    return ok, rows, guards


def radii_loop(ly, K, cenD, YD, ps, rad0, maxit=12):
    rad = list(rad0)
    hist = []
    for it in range(maxit):
        ok, rows, guards = check(ly, K, cenD, rad, YD, ps)
        if guards:
            return False, rad, it + 1, ('guards', guards), hist
        hist.append([(r[2], r[3]) for r in rows])
        if ok:
            return True, rad, it + 1, None, hist
        new = []
        for (_, i, rh, bs, radiONE, g0, gb) in rows:
            v = (rh * ly.ONE + bs) // ly.ONE
            new.append(max(1, v * 27 // 20 + 1))
        if max(new) > 64 * ly.ONE:
            return False, new, it + 1, 'radius blowup', hist
        rad = new
    return False, rad, maxit, 'maxit', hist


def make_box(ly, K, c_int, h_int):
    """exact pins and float box (c, h as floats = c_int / 2^SC, h_int / 2^SC)."""
    ps = RB.pins(ly, c_int, h_int)
    c = [x / ly.ONE for x in c_int]
    h = [x / ly.ONE for x in h_int]
    return ps, c, h


def build_tube(ly, K, fs, seed, c_int, h_int, dY, N=16, keep_c=52, keep_y=32, nsteps=40):
    n = ly.n
    ps, c, h = make_box(ly, K, c_int, h_int)
    Z = torus(n, N)
    z, okt, terr = track(fs, seed, c, h, Z, nsteps=nsteps)
    cos, tails = [], []
    for k in range(K['m']):
        co, tail = fft_coeffs(z[k], n, N, ly.d)
        cos.append(co)
        tails.append(tail)
    cenD = [model_pair(ly, co, keep_c) for co in cos]
    cv = [peval(co, Z) for co in cos]
    Yv = np.linalg.inv(fs.Jm(cv, base_arrays(c, h, Z, 1.0)))
    YD = [[model_pair(ly, fft_coeffs(Yv[:, i, j], n, N, dY)[0], keep_y) for j in range(K['m'])] for i in range(K['m'])]
    ok, rad, its, why, hist = radii_loop(ly, K, cenD, YD, ps, [1 << (ly.SC - 40)] * K['m'])
    return dict(ok=ok, track_ok=okt, track_err=terr, its=its, why=why, tails=tails, rad=rad,
                rad_f=[r / ly.ONE for r in rad], cenD=cenD, YD=YD, hist=hist[-1] if hist else None)
