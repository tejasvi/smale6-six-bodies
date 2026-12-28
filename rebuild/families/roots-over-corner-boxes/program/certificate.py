"""certificate.py: the 642 whole numbers of a Krawczyk certificate, computed again from its box and a rough start.

A certificate proves that over a box of the three parameters (centre pc, half widths h) one zero of the six equations of a chart exists and moves continuously.
Its numbers, scale 2^80:  pc, h (3 + 3) | centre of the zero, real and imaginary parts (6 + 6) | radii (6 + 6) | slope V of the zero (12 x 3) |
inverse Y of the Jacobian matrix (12 x 12, real form) | derivatives Y1 of the inverse by the three parameters (3 x 12 x 12).
The centre comes from Newton's method, V, Y and Y1 are computed in double precision, the radii with whole numbers (second slopes).

THE LAST DIGITS of V, Y, Y1 and of the radii depend on the order of the steps in the small linear systems and products, and on the digits in force when the derivatives were
worked out.  Four settings occur: 40 or 15 digits, and the order of steps of numpy's library on processors with AVX-512 or on those without.  The tables say which one a file
needs.  linear.py takes the steps one by one in that order, so the digits do not hang on the processor nor on the version of numpy.  Versions used: numpy 2.5.3, mpmath 1.3.0.

Three helper programs do the long arithmetic (all are in this folder, make.sh compiles them):  newton (zeros and derivatives), radius and second (bounds with whole numbers).
They are named by the variables NEWTON, RADIUS, SECOND."""
import math
import os
import subprocess

import mpmath as mp
import numpy as np

import linear
import slopes
from chart import read_chart

SC = 1 << 80
mp.mp.dps = 40


def helper(name):
    return subprocess.Popen([os.environ[name]], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1 << 20)


def ask(p, text):
    p.stdin.write(text)
    p.stdin.flush()
    return p.stdout.readline().split()


class Chart:
    """equations, slopes, and the helpers that know them"""
    def __init__(self, path):
        self.F = read_chart(path)
        self.S = slopes.first(self.F)
        self.name = os.path.basename(path).rsplit('.', 1)[0]
        self.second = slopes.Second(self.S)
        self.pid = None

    def start(self):
        if self.pid == os.getpid():
            return
        self.pid = os.getpid()
        o, ix = slopes.order(self.F)
        self.newton = helper('NEWTON')
        self.newton.stdin.write('G f %d\n%s\n%s\n' % (len(o), '\n'.join(slopes.lines(o, ix)), ' '.join(str(ix[id(f)]) for f in self.F)))
        r = [f for row in self.S for f in row]
        q, iq = slopes.order(r)
        self.radius = helper('RADIUS')
        if ask(self.radius, 'DAG F %d\n%s\nDAG S %d\n%s\nROOTF %s\nROOTS %s\n' % (len(o), '\n'.join(slopes.lines(o, ix)), len(q), '\n'.join(slopes.lines(q, iq)),
                                                                              ' '.join(str(ix[id(f)]) for f in self.F), ' '.join(str(iq[id(f)]) for f in r)))[0] != 'READY':
            raise RuntimeError('radius helper')
        t = self.second
        self.sec = helper('SECOND')
        if ask(self.sec, 'DAG %d\n%s\nTINFO 3 6\nJL %s\nENT %s\n' % (len(t.lines), '\n'.join(t.lines), ' '.join(map(str, t.jlist)), ' '.join(map(str, t.entry))))[0] != 'READY':
            raise RuntimeError('second helper')

    def stop(self):
        if self.pid == os.getpid():
            for p in (self.newton, self.radius, self.sec):
                p.stdin.close()
                p.wait()
        self.pid = None


def cpx(v):
    return np.array([complex(float.fromhex(v[i]), float.fromhex(v[i + 1])) for i in range(0, len(v), 2)], dtype=complex)


def mpc_rows(ch, env, digits):
    """derivatives by all nine variables with mpmath (only where 113-bit numbers do not settle the last digit)"""
    val = {}
    o, ix = slopes.order(ch.F)
    for e in o:
        t = e[0]
        if t == 'cst':
            r = mp.mpc(mp.mpf(e[1]) / SC, mp.mpf(e[2]) / SC), None
        elif t == 'var':
            r = env[e[1]], [int(k == e[1]) for k in range(9)]
        elif t == 'neg':
            a, g = val[id(e[1])]
            r = -a, None if g is None else [-x for x in g]
        elif t == 'conj':
            r = mp.conj(val[id(e[1])][0]), None
        else:
            (a, g), (b, h) = val[id(e[1])], val[id(e[2])]
            if t == 'mul':
                d = None if g is None and h is None else [x * a for x in h] if g is None else [x * b for x in g] if h is None else [x * b + y * a for x, y in zip(g, h)]
                r = a * b, d
            else:
                s = 1 if t == 'add' else -1
                d = None if g is None and h is None else [x + s * y for x, y in zip(g or [0] * 9, h or [0] * 9)]
                r = (a + b if s == 1 else a - b), d
        val[id(e)] = r
    return [val[id(f)] for f in ch.F]


def zero(ch, start, pcI, digits):
    """zero near the start; derivatives there by the unknowns (6 x 6) and by the parameters (6 x 3), rounded to double"""
    s = ' '.join('%s %s' % (complex(v).real.hex(), complex(v).imag.hex()) for v in start)
    r = ask(ch.newton, 'Z f %d %s %s\n' % (digits, ' '.join((float(v) / 2.0 ** 80).hex() if digits == 15 else str(v) for v in pcI), s))
    old, mp.mp.dps = mp.mp.dps, 40
    try:
        if r and r[0] != '?' and float(r[0]) < 1e-28:
            y = [mp.ldexp(int(r[1 + 2 * i], 16), int(r[2 + 2 * i])) for i in range(12)]
            return [mp.mpc(y[2 * i], y[2 * i + 1]) for i in range(6)], cpx(r[25:97]).reshape(6, 6), cpx(r[97:133]).reshape(6, 3)
        mp.mp.dps = digits
        pc = [mp.mpf(v) / SC for v in pcI]
        mp.mp.dps = 40
        X = [mp.mpc(complex(v)) for v in start]
        if r and r[0] != '?':
            y = [mp.ldexp(int(r[1 + 2 * i], 16), int(r[2 + 2 * i])) for i in range(12)]
            X = [mp.mpc(y[2 * i], y[2 * i + 1]) for i in range(6)]
        for _ in range(60):
            w = mpc_rows(ch, [mp.mpc(v) for v in pc] + X, 40)
            d = mp.lu_solve(mp.matrix([[g[3 + j] for j in range(6)] for v, g in w]), mp.matrix([v for v, g in w]))
            X = [X[i] - d[i] for i in range(6)]
            if max(abs(v) for v in d) < mp.mpf(10) ** -35 * max(1, max(abs(v) for v in X)):
                break
        mp.mp.dps = digits
        w = mpc_rows(ch, [mp.mpc(v) for v in pc] + X, digits)
        return X, np.array([[complex(g[3 + j]) for j in range(6)] for v, g in w], dtype=complex), np.array([[complex(g[j]) for j in range(3)] for v, g in w], dtype=complex)
    finally:
        mp.mp.dps = old


def real(M):
    return np.block([[M.real, -M.imag], [M.imag, M.real]])


def whole(M):
    return [[int(round(v * SC)) for v in row] for row in M]


def certificate(ch, pcI, hI, start, digits=40, near=None):
    """all numbers of the certificate on the box pcI, hI (whole numbers) for the zero near the start (six complex numbers); near: the centre when it is known, another zero gives (None, X)"""
    ch.start()
    X, J0, P0 = zero(ch, start, pcI, digits)
    mp.mp.dps = 40
    if near and max(abs(mp.re(X[i]) * SC - near[i]) + abs(mp.im(X[i]) * SC - near[6 + i]) for i in range(6)) > 1 << 40:
        return None, X
    mp.mp.dps = digits
    D = dict(pc=list(pcI), h=list(hI), cR=[int(mp.nint(mp.re(v) * SC)) for v in X], cI=[int(mp.nint(mp.im(v) * SC)) for v in X])
    pc = [float(mp.mpf(v) / SC) for v in pcI]
    mp.mp.dps = 40
    Y0 = linear.inverse(J0)
    dx = linear.product(-Y0, P0)
    D['V'] = whole(dx.real) + whole(dx.imag)
    D['Y'] = whole(real(Y0))
    xf = [complex(v) for v in X]
    q, hh = [], []
    for t in range(3):                                      # derivative of the Jacobian matrix along the zero, central difference
        h = 1e-6 * max(abs(pc[t]), 1e-3)
        d = [h if s == t else 0.0 for s in range(3)]
        hh.append(h)
        q.append([pc[s] + d[s] for s in range(3)] + [z for j in range(6) for w in (xf[j] + dx[j, t] * h,) for z in (float(w.real), float(w.imag))])
        q.append([pc[s] - d[s] for s in range(3)] + [z for j in range(6) for w in (xf[j] - dx[j, t] * h,) for z in (float(w.real), float(w.imag))])
    J = cpx(ask(ch.newton, 'D f %d 6 %s\n' % (digits, ' '.join(v.hex() for p in q for v in p)))).reshape(6, 6, 6)
    D['Y1'] = [whole(real(linear.product(linear.product(-Y0, (J[2 * t] - J[2 * t + 1]) / (2 * hh[t])), Y0))) for t in range(3)]
    r = radii(ch, D)
    D['rR'], D['rI'] = r[:6], r[6:]
    return D, X


def cdiv(a, b):
    return -((-a) // b)


def radii(ch, D, rounds=8):
    """smallest radii with a margin of one part in sixteen: the bound of the Krawczyk operator is linear in the radii once the second slopes are bounded; solve, round up, repeat"""
    v = D['pc'] + D['h'] + D['cR'] + D['cI'] + [x for row in D['V'] for x in row] + [x for row in D['Y'] for x in row] + [x for M in D['Y1'] for row in M for x in row]
    s = ' '.join(map(str, v))
    ch.radius.stdin.write('PARTS 3 3 6 %s%s\n' % (s, ' 0' * 12))
    ch.radius.stdin.flush()
    Y = [int(x) for x in ch.radius.stdout.readline().split()[1:]]
    m = [int(x) for x in ch.radius.stdout.readline().split()[1:]]
    if ask(ch.sec, 'BOX 3 %s\n' % s)[0] != 'BOXOK':
        raise RuntimeError('second helper')
    r = [1] * 12
    for _ in range(rounds):
        t = [int(x) for x in ask(ch.sec, 'BND %s\n' % ' '.join(map(str, r)))[1:]]
        M = [[m[12 * a + b] + t[12 * a + b] for b in range(12)] for a in range(6)]
        M += [[row[b + 6] if b < 6 else row[b - 6] for b in range(12)] for row in M]
        T = [Y[a] * SC + sum(M[a][b] * r[b] for b in range(12)) for a in range(12)]
        if all(T[a] < r[a] * SC for a in range(12)):
            return r
        Mf = np.array([[float(x) for x in row] for row in M]) / float(SC)
        A = np.array([float(x) for x in Y])
        if not float(max(abs(np.linalg.eigvals(Mf)))) < 0.999:
            break
        x = linear.solve(np.eye(12) - Mf, A)
        if not np.all(np.isfinite(x)) or np.min(x) < 0:
            break
        r = [max(1, int(math.ceil(v * (1 + 1.0 / 16)))) + 1 for v in x]
    raise ArithmeticError('no radii')


def pack(D):
    """(W, P): width and packed number as they stand in the Lean text"""
    v = D['pc'] + D['h'] + D['cR'] + D['cI'] + D['rR'] + D['rI'] + [x for row in D['V'] for x in row] + [x for row in D['Y'] for x in row] + [x for M in D['Y1'] for row in M for x in row]
    W = max(abs(x) for x in v).bit_length() + 2
    off, P = 1 << (W - 1), 0
    for i, x in enumerate(v):
        P |= (x + off) << (W * i)
    return W, P
