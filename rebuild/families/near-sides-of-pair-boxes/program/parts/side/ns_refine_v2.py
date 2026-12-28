# The sum with a running correction is the method of A. Neumaier (1974) in the order of steps of the function sum() of CPython:
# Copyright (c) 2001-2025 Python Software Foundation, PSF-2.0; the licence text stands in THIRD_PARTY of this release.
0
import sys
exec(open('ROOT/side/ns_front_v1.py').read().split("\nif __name__ == '__main__':")[0])
import os
import numpy as np
sys.path.insert(0, 'ROOT/steps')
import launch_same_linear_algebra_v5 as same
FORM = os.environ['NEAR_FORM']; same.form, same.piece = same.FORM[FORM]; matmul, solve = same.matmul, same.solve
if abs(17 + 27j).hex() != '0x1.fe7f6f939a553p+4': raise SystemExit('same_digits.so is not in effect; without it the last digits depend on the C library')
add, mul, neg = XG.addE, XG.mul, XG.neg
sub = lambda a, b: add(a, neg(b))
one = XG.gint(1)
NM = ['al', 'ph', 'ya', 'yb', 'yd', 'ep']


def pr(*a):
    r = a[0]
    for x in a[1:]: r = mul(r, x)
    return r


def ctx(pc, al):
    0
    tb = pc.tb; (c0, h0), (c1, h1), (c2, h2) = tb['box']; p = pc.P
    z, C, t = KT.qaP(c0, h0, p), KT.cdP(c1, h1, p), KT.tdP(c2, h2, p); it = mul(KT.IQ.g, t); pl, mi = add(one, it), sub(one, it)
    w0, w1, c = {0: (pl, mi, mi), 1: (mi, pl, mi), 2: (mi, mi, pl)}[tb['cls']]
    v = mul(C, z); q0 = mul(pr(v, v, v), w0); Q = add(q0, mul(w1, al))
    return dict(z=z, C=C, c=c, v=v, al=al, Q=Q, q0=q0, w1=w1, al2=mul(al, al), Q2=mul(Q, Q), v2=mul(v, v), c2=mul(c, c), C2=mul(C, C), C3=pr(C, C, C), z3=pr(z, z, z))


def row(k, X, L, S):
    0
    al, ph, ya, yb, yd, ep = (L[n] for n in NM)
    if k == 'al':
        Qs = add(X['q0'], mul(X['w1'], S)); g = mul(X['C3'], X['c2']); S2 = mul(S, S); zs = add(al, S); Q = X['Q']
        return neg(add(mul(mul(Qs, Qs), add(one, S2)), mul(g, S2))), add(add(mul(X['w1'], add(Q, Qs)), mul(add(mul(al, Q), mul(S, Qs)), add(X['q0'], mul(X['w1'], zs)))), mul(g, zs))
    if k == 'ph':
        K = sub(X['Q'], mul(mul(X['c'], X['al']), mul(X['C3'], pr(ep, ep, ep)))); S2 = mul(S, S)
        return sub(X['c'], mul(mul(S2, S), K)), mul(add(add(mul(ph, ph), mul(ph, S)), S2), K)
    if k == 'ya':
        N = mul(sub(X['al2'], X['v2']), sub(mul(mul(X['C2'], X['v2']), mul(mul(ph, ph), mul(ep, ep))), one)); return sub(X['al2'], mul(mul(S, S), N)), mul(add(ya, S), N)
    if k == 'yb':
        N = mul(sub(X['Q2'], mul(mul(X['C2'], X['v2']), X['c2'])), sub(mul(X['v2'], mul(ph, ph)), one)); return sub(X['Q2'], mul(mul(S, S), N)), mul(add(yb, S), N)
    if k == 'yd':
        N = mul(sub(X['Q2'], mul(X['C2'], mul(X['c2'], X['al2']))), sub(one, mul(X['C2'], mul(ep, ep)))); return sub(X['Q2'], mul(mul(S, S), N)), mul(add(yd, S), N)
    a, b, g = abc(X, L); S2 = mul(S, S)
    return neg(add(add(mul(a, mul(S2, S)), mul(b, S)), g)), add(mul(a, add(add(mul(ep, ep), mul(ep, S)), S2)), b)


def abc(X, L):
    0
    ph, ya, yb, yd = L['ph'], L['ya'], L['yb'], L['yd']; m = mul(mul(X['v2'], X['v2']), mul(ph, ph)); Ya = mul(mul(X['z3'], mul(X['C3'], X['c2'])), pr(ya, ya, ya)); Yd = mul(mul(X['al2'], X['al']), pr(yd, yd, yd))
    return sub(mul(Ya, mul(X['C2'], m)), mul(Yd, X['Q2'])), sub(mul(Yd, mul(X['c2'], X['al2'])), mul(Ya, X['al2'])), mul(mul(X['z3'], sub(X['Q2'], mul(X['C2'], mul(X['c2'], m)))), pr(yb, yb, yb))


MO = lambda u: np.array([1, u[0], u[1], u[2], u[0] * u[0], u[0] * u[1], u[0] * u[2], u[1] * u[1], u[1] * u[2], u[2] * u[2]])
NODES = [(a, b, c) for a in (-1, 0, 1) for b in (-1, 0, 1) for c in (-1, 0, 1)]
AM = np.array([float.fromhex(x) for x in open('ROOT/side/fit_%s.txt' % FORM).read().split()]).reshape(10, 27)


def total(L):
    s, e = [0.0, 0.0], [0.0, 0.0]
    for z in L:
        for i, x in enumerate((z.real, z.imag)): t = s[i] + x; e[i] += (s[i] - t) + x if abs(s[i]) >= abs(x) else (x - t) + s[i]; s[i] = t
    return complex(s[0] + e[0], s[1] + e[1])


def member_float(pc, neg_, u):
    0
    tb = pc.tb; q = [float(pc.P[i] + pc.P[3 + i] * Fr(u[i])) for i in range(3)]; (c0, h0), (c1, h1), (c2, h2) = tb['box']; z, C, t = [(c + h * x) / 2 ** 64 for (c, h), x in zip(tb['box'], q)]
    c = [total(complex(tb['dR'][l][m], tb['dI'][l][m]) * q[0] ** m[0] * q[1] ** m[1] * q[2] ** m[2] for m in tb['ts']) / 2 ** 64 for l in range(12)]
    s0 = complex(pc.S.a[0], pc.S.b[0]) / D; r = cmath.sqrt(c[11]); r = r if (r * s0.conjugate()).real >= 0 or pc.fold else -r; r = -r if neg_ else r
    x = np.array([c[0], c[1] + c[7] * r, c[2] + r, c[3] + c[8] * r, c[4] + c[9] * r, c[5] + c[10] * r]); v = C * z
    w0, w1, cK = {0: (1 + 1j * t, 1 - 1j * t, 1 - 1j * t), 1: (1 - 1j * t, 1 + 1j * t, 1 - 1j * t), 2: (1 - 1j * t, 1 - 1j * t, 1 + 1j * t)}[tb['cls']]
    def F(x):
        al, ph, ep, ya, yb, yd = x; Q = v ** 3 * w0 + w1 * al
        return np.array([Q ** 2 * (1 + al ** 2) + C ** 3 * cK ** 2 * al ** 2, ph ** 3 * (Q - cK * al * C ** 3 * ep ** 3) - cK, ya ** 2 * (al ** 2 - v ** 2) * (C ** 2 * v ** 2 * ph ** 2 * ep ** 2 - 1) - al ** 2, yb ** 2 * (Q ** 2 - C ** 2 * v ** 2 * cK ** 2) * (v ** 2 * ph ** 2 - 1) - Q ** 2,
                         yd ** 2 * (Q ** 2 - C ** 2 * cK ** 2 * al ** 2) * (1 - C ** 2 * ep ** 2) - Q ** 2, z ** 3 * (C ** 3 * cK ** 2 * ep * (C ** 2 * v ** 4 * ph ** 2 * ep ** 2 - al ** 2) * ya ** 3 + (Q ** 2 - C ** 2 * cK ** 2 * v ** 4 * ph ** 2) * yb ** 3) - ep * al ** 3 * (Q ** 2 * ep ** 2 - cK ** 2 * al ** 2) * yd ** 3])
    for _ in range(4):
        f = F(x); J = np.array([(F(x + 1e-7 * np.eye(6)[k]) - F(x - 1e-7 * np.eye(6)[k])) / 2e-7 for k in range(6)]).T; x = x - solve(J, f)
    return x


def fits(pc, neg_):
    V = np.array([member_float(pc, neg_, u) for u in NODES]); C_ = matmul(AM, V); o = {}
    for n, j in (('al', 0), ('ph', 1), ('ep', 2), ('ya', 3), ('yb', 4), ('yd', 5)): o[n] = gq([round(z.real * D) for z in C_[:, j]], [round(z.imag * D) for z in C_[:, j]], 0)
    return o


ORDER = ['al', 'ph', 'ya', 'yb', 'yd', 'ep', 'yd', 'ph', 'ya', 'ep', 'yd', 'ph', 'ya', 'yb', 'ep']


def refine(pc, m, order=ORDER, verb=False):
    F = pc.member(m); L = {n: F[n].x.g for n in NM}; S = fits(pc, m); st = []
    for k in order:
        X = ctx(pc, L['al'])
        R, N = row(k, X, L, S[k]); l = XG.lQ(N)
        if l <= 0: return None, k
        q = XG.uQ(R) * D / l; r = -((-q.numerator) // q.denominator); g = gq(list(S[k].a), list(S[k].b), r)
        if verb: print('   ', k, 'radius %.2e -> %.2e' % (L[k].r / D, r / D))
        if r < L[k].r: L[k] = g; st.append((k, S[k], r))
    return dict(**{n: M(MQ((0, 0, 0), L[n])) for n in NM}), st


def IN2(pc, m, sd):
    F, st = refine(pc, m)
    if F is None: raise EN.Fail('refine ' + st)
    old = pc.member; pc.member = lambda k: F
    try: return pc.IN(m, sd), st
    finally: pc.member = old


if __name__ == '__main__':
    tube, side = sys.argv[1:3]; P0 = [Fr(x) for x in sys.argv[3:6]]; tb = load(tube); rr = lambda g: g.r / max(1, math.hypot(g.a[0], g.b[0])); sp = lambda g: sum(math.hypot(g.a[i], g.b[i]) for i in range(1, 10)) / max(1, math.hypot(g.a[0], g.b[0]))
    for w in sys.argv[6].split(','):
        w = [Fr(x) for x in w.split(':')]; w = w * 3 if len(w) == 1 else w; pc = Piece(tb, P0 + w, 'cub' in sys.argv[7:])
        for m in (False, True):
            print('half widths', [str(x) for x in w], 'member', m, 'rho %.1e' % (pc.rho / D))
            try:
                F, st = refine(pc, m, verb=len(sys.argv) > 7 and 'v' in sys.argv[7:])
                if F is None: print('   refine fails at', st); continue
                I, st = IN2(pc, m, side == 'B'); BB, X = bf(I); print('  smallOK', small(I), 'steps', len(st)); print('  ' + '  '.join('%s %.1e|%.1e' % (k, rr(v.x.g), sp(v.x.g)) for k, v in BB.items()))
            except EN.Fail as e: print('   FAIL', e)
