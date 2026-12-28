"""start_slab.py KIND START C0 C1 C2 OUT: the six solutions of kind L or B at the point (C0, C1, C2) = (tau, sg, s) of the base in which the curve runs along s = 0, followed by Newton steps from the solutions in START (the
record of another point). For L every solution also gets its scale class (data/six_L_scales.json): the one whose exponents fit two of the numbers of the tests best."""
import json
import os
import sys
from fractions import Fraction as Fr
import flint
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import linear as LA
from flint import acb, arb
flint.ctx.prec = 128
DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data')


def third(tau, sg, s):
    a = tau ** 3 + sg ** 2
    return sg * (1 + a / 2 + 3 * a * a / 8 + 5 * a ** 3 / 16) + s


def pins(kind, x):
    """the three parameters of the equations at x = (tau, sg, s)"""
    return [x[0], x[1] ** 2 if kind == 'L' else x[1], third(*x)]


def rows(S, pv, w):
    """values and derivatives of the ten equations"""
    n = len(w)
    one = float(S['ONE'])
    V, D = [], []
    zero = np.zeros(n, complex)
    for p, nd in enumerate(S['FP']):
        op = nd[0]
        if op == 'cst':
            v, d = complex(nd[1] / one, nd[2] / one), zero
        elif op == 'pv':
            v, d = complex(pv[nd[1]]), zero
        elif op == 'fv':
            v = w[nd[1]]
            d = zero.copy()
            d[nd[1]] = 1
        elif op == 'add':
            v, d = V[p - nd[1]] + V[p - nd[2]], D[p - nd[1]] + D[p - nd[2]]
        elif op == 'sub':
            v, d = V[p - nd[1]] - V[p - nd[2]], D[p - nd[1]] - D[p - nd[2]]
        elif op == 'mul':
            a, b = V[p - nd[1]], V[p - nd[2]]
            v, d = a * b, a * D[p - nd[2]] + b * D[p - nd[1]]
        elif op == 'smul':
            v, d = nd[1] * V[p - nd[2]], nd[1] * D[p - nd[2]]
        elif op == 'neg':
            v, d = -V[p - nd[1]], -D[p - nd[1]]
        else:
            raise ValueError(op)
        V.append(v)
        D.append(d)
    return np.array([V[o] for o in S['FO']]), np.array([D[o] for o in S['FO']])


def newton(S, pv, w, tol=1e-13, maxit=12):
    w = np.array(w, complex)
    for it in range(maxit):
        F, J = rows(S, pv, w)
        try:
            dw = LA.solve(J, F)
        except np.linalg.LinAlgError:
            return None, 9.9
        w = w - dw
        e = np.max(np.abs(dw) / np.maximum(1e-3, np.abs(w)))
        if e < tol:
            return w, e
        if not np.isfinite(e) or e > 1e3:
            return None, e
    return (w, e) if e < 1e-9 else (None, e)


def track(kind, S, x0, x1, W):
    lam, h = 0.0, 1.0
    W = [np.array(w, complex) for w in W]
    while lam < 1 - 1e-15:
        h = min(h, 1 - lam)
        x = [a + (lam + h) * (b - a) for a, b in zip(x0, x1)]
        pv = pins(kind, x)
        new = []
        for w in W:
            z, e = newton(S, pv, w)
            if z is None or np.max(np.abs(z - w) / np.maximum(1e-2, np.abs(w))) > 0.35:
                new = None
                break
            new.append(z)
        if new is None:
            h /= 2
            if h < 1e-7:
                return None
            continue
        W, lam = new, lam + h
        h *= 2
    return W


def evaluate(prog, one, pv, fv):
    V = []
    for p, nd in enumerate(prog):
        op = nd[0]
        if op == 'cst':
            v = acb(arb(nd[1]) / arb(one), arb(nd[2]) / arb(one))
        elif op == 'pv':
            v = pv[nd[1]]
        elif op == 'fv':
            v = fv[nd[1]]
        elif op == 'add':
            v = V[p - nd[1]] + V[p - nd[2]]
        elif op == 'sub':
            v = V[p - nd[1]] - V[p - nd[2]]
        elif op == 'mul':
            v = V[p - nd[1]] * V[p - nd[2]]
        elif op == 'neg':
            v = -V[p - nd[1]]
        else:
            v = nd[1] * V[p - nd[2]]
        V.append(v)
    return V


def exponent(z):
    a = abs(z).mid()
    return 0 if a == 0 else int(round(float(-a.log() / arb(2).log())))


def scale_class(C, pv, w):
    V = evaluate(C['KP'], C['ONE'], [arb(x) for x in pv], [acb(arb(z.real), arb(z.imag)) for z in w])
    e6, e8 = exponent(V[C['KO'][6]]), exponent(V[C['KO'][8]])
    return min((abs(e6 + e8 - c['kK3'] - c['k8']), c['name']) for c in C['classes'])[1]


def main():
    kind, start = sys.argv[1:3]
    x1 = tuple(float(Fr(v)) for v in sys.argv[3:6])
    A = json.load(open(start))
    S = json.load(open(os.path.join(DATA, 'six_%s_start.json' % kind)))
    q0 = float(A['m2']) ** 0.5
    x0 = (float(A['tau']), q0, float(A['t']) - third(float(A['tau']), q0, 0.0))
    W = track(kind, S, x0, x1, [[complex(*z) for z in e['z']] for e in A['seeds']])
    if W is None:
        sys.exit('the solutions could not be followed')
    pv = pins(kind, x1)
    u2, u3 = complex(W[0][0]), complex(W[0][1])
    out = dict(A, tau=x1[0], m2=x1[1] ** 2, t=pv[2], roots=dict(A['roots']))
    out['roots']['2'] = dict(u2=[u2.real, u2.imag], u3=[u3.real, u3.imag], U2=[u2.real, u2.imag])
    C = json.load(open(os.path.join(DATA, 'six_L_scales.json'))) if kind == 'L' else None
    out['seeds'] = [dict(e, fam=scale_class(C, pv, [complex(z) for z in w]) if C else 'VDB', z=[[complex(z).real, complex(z).imag] for z in w]) for e, w in zip(A['seeds'], W)]
    json.dump(out, open(sys.argv[6], 'w'))


main()
