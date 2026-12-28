"""ln_ptm_w.py: pins e, s, v, U2, V3; unknowns xi, eta, a, b, h.
PM values: y = k e U2 xi, x = k e U3 eta, c13 = a y, c12 = b x, c23 = k e U2 U3 xi eta h;  weight k by number w: 0 = e s (S zeros; all zeros at the top of the neck), 1 = 1 (O zeros), 2 = e U2 (Oa zeros).
  rows_W(V, w)   five rows as ring code (tracer nodes, sympy, floats, Lean text): r12, r13, r23, Gc, Kh;
  prog_F(w)      -> (FP, FO)  pruned row program (fibre kind)
  prog_K(w)      -> (KP, KO, CHK, DENS)  exclusion program 'WK': KO = [u2^2, u3^2, xi^2, eta^2, K, Kf, M]  (PM u2 = e U3, u3 = e U2):
                    K = kTn L - T nu, Kf = -(kTn L) - T nu, L0x = c L, num = c nu (c = e^4 s, e, e^4 for w = 0, 1, 2);  M = N2 / (1 - x^3), M5x = - k^3 e M (w = 2: M carries the factor U2^3, M5x = - e^4 M)
  prog_R(w)      -> exclusion program 'WR': KO = [u2^2, u3^2, xi^2, eta^2, mu, Bq, Eq, 1, - sigma]  (route H in size form, NPC5.KRFormsV1), one division by k^3 e N2 (w = 0: m1 N2)"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, 'nk'))
import ln_ptm_v2 as LN
from neck1h_kill_vk import prune


def rows_W(V, w):
    e, s, G, m2, m3, U2, U3, x, y, a, b, h = [V[k] for k in ('e', 's', 'G', 'm2', 'm3', 'U2', 'U3', 'x', 'y', 'a', 'b', 'h')]
    e2 = e * e; A, B = U2 * U2, U3 * U3; x2, y2, a2, b2, h2 = x * x, y * y, a * a, b * b, h * h; kx, ky = (x2, y2) if w == 1 else ((s * s) * x2, (s * s) * y2) if w == 0 else (A * x2, A * y2)
    ex, ey = (kx, ky) if w == 1 else (e2 * kx, e2 * ky); pb, pa = e2 * A, e2 * B
    f1 = (a2 * (1 - pb)) * (1 - ex) - 1
    f2 = (b2 * (1 - pa)) * (1 - ey) - 1
    f3 = (h2 * (A - B)) * (x2 - y2) - 1
    n2, n3 = m2 * U2, m3 * U3; cub = n2 * (x2 * x) + n3 * (y2 * y)
    f4 = cub + 1 if w == 0 else cub + G if w == 1 else (A * U2) * cub + (s * s) * s
    g = (e2 * e) * G; tA, tB = (pb - kx, pa - ky) if w == 1 else (A - kx, B - ky); last = (n3 * (A * U2)) * (((x * y) * (h2 * h)) * (A * y2 - B * x2))
    f5 = (U2 * (m2 + g * A)) * ((x * (a2 * a)) * tA) + n3 * ((y * (b2 * b)) * tB) + (e2 * last if w == 1 else last)
    return [f1, f2, f3, f4, f5]


def _vars(P):
    Bq = LN.base_trace(P); U2, V3 = LN.pv(P, 3), LN.pv(P, 4); Z = [LN.fv(P, j) for j in range(5)]; U3 = Bq['iu'] * U2 + Bq['G'] * V3
    return Bq, dict(e=Bq['e'], s=Bq['s'], G=Bq['G'], m2=Bq['m2'], m3=Bq['m3'], U2=U2, U3=U3, x=Z[0], y=Z[1], a=Z[2], b=Z[3], h=Z[4])


BASE = ('S', 'C', 'Pv', 'Qv', 'G', 'm1', 'dl', 'm2', 'm3', 't', 'T', 'tau3', 'kTn')


def prog_F(w, names=False):
    P = LN.Prog(); Bq, V = _vars(P); R = rows_W(V, w); outs = [r.i for r in R]; FP, FO, sd, new = prune(P.nodes, outs, list(range(5))); assert sd == {0: 0}, sd
    if not names: return FP, FO
    CHK = {k: new[Bq[k].i] for k in BASE if Bq[k].i in new}; CHK['U3'] = new[V['U3'].i]; CHK.update({'r%d' % i: FO[i] for i in range(5)}); return FP, FO, CHK


def _n2(Bq, V, w):
    """common pieces of the exclusions: PM u2^2, u3^2, x^3, N2, B2"""
    e, s, G, m1, m2, m3, U2, U3, x, y, a, b, h = Bq['e'], Bq['s'], Bq['G'], Bq['m1'], V['m2'], V['m3'], V['U2'], V['U3'], V['x'], V['y'], V['a'], V['b'], V['h']
    e2 = e * e; A, B = U2 * U2, U3 * U3; pa, pb = e2 * B, e2 * A; xs, ys = x * x, y * y; e3 = e2 * e; k3 = G if w == 0 else None if w == 1 else e3 * (A * U2)
    u3c = (U3 * B) * (y * ys); x3 = e3 * u3c if w == 1 else (e3 * k3) * u3c; a3, b3 = (a * a) * a, (b * b) * b
    t1 = (b3 * (U3 * (y * ys))) * (pa - 1); mx = m2 * (U2 * (x * xs)); t3 = (e2 * (B - A)) * (u3c * ((h * h) * h)); a3b = a3 * (pb - 1); return e2, A, B, pa, pb, xs, ys, e3, k3, x3, a3, b3, t1, mx, t3, a3b


def prog_K(w):
    P = LN.Prog(); Bq, V = _vars(P); s, G, m1, m2, m3, U2, U3, x, y = Bq['s'], Bq['G'], Bq['m1'], V['m2'], V['m3'], V['U2'], V['U3'], V['x'], V['y']; e2, A, B, pa, pb, xs, ys, e3, k3, x3, a3, b3, t1, mx, t3, a3b = _n2(Bq, V, w)
    n2, n3 = m2 * U2, m3 * U3; kx, ky = (xs, ys) if w == 1 else ((s * s) * xs, (s * s) * ys) if w == 0 else (A * xs, A * ys); tA, tB = (pb - kx, pa - ky) if w == 1 else (A - kx, B - ky); L = n2 * ((x * a3) * tA) + n3 * ((y * b3) * tB); nn = n2 * (A * x) + n3 * (B * y)
    if w == 2: L = U2 * L
    nu = s * s + nn if w == 0 else G + e2 * nn if w == 1 else (s * s) * s + U2 * nn
    q, r = Bq['kTn'] * L, Bq['T'] * nu; K, Kf = q - r, -(q + r); N2 = t1 * (m1 * pa + m3) + mx * (a3b + t3); D1 = 1 - x3; rD = LN.T(P, P.node1('rcp', D1.i, 1)); M = (A * U2) * (N2 * rD) if w == 2 else N2 * rD; O = [pa, pb, xs, ys, K, Kf, M]
    KP, KO, sd, new = prune(P.nodes, [o.i for o in O], list(range(len(O)))); assert sd == {0: 0, 1: 1}, sd
    CHK = {k: new[Bq[k].i] for k in BASE if Bq[k].i in new}; CHK.update({k: new[v.i] for k, v in dict(U3=V['U3'], pa=pa, pb=pb, xs=xs, ys=ys, L=L, nu=nu, K=K, Kf=Kf, x3=x3, N2=N2, D1=D1, rD=rD, M=M).items()}); return KP, KO, CHK, [new[D1.i]]


def prog_R(w):
    P = LN.Prog(); Bq, V = _vars(P); e, s, G, m1, m2, m3, U2, U3, x, y = Bq['e'], Bq['s'], Bq['G'], Bq['m1'], V['m2'], V['m3'], V['U2'], V['U3'], V['x'], V['y']; e2, A, B, pa, pb, xs, ys, e3, k3, x3, a3, b3, t1, mx, t3, a3b = _n2(Bq, V, w)
    N2 = t1 * (m1 * pa + m3) + mx * (a3b + t3); B2 = t1 * (m1 * pa + m3 * x3) + mx * (a3b * x3 + t3); c = m1 if w == 0 else e if w == 1 else e * k3; Nq = c * N2; rN = LN.T(P, P.node1('rcp', Nq.i, 1)); mu = -((1 - x3) * rN); Bqq = (c * B2) * rN
    ke = e2 * s if w == 0 else e if w == 1 else e2 * U2; px, py = (ke * U3) * y, (ke * U2) * x; c12, c13 = V['b'] * px, V['a'] * py; c23 = ((ke * U2) * U3) * ((x * y) * V['h'])        # PM m2 = m3v, m3 = m2v
    c0 = (m1 * m3) * c12 + (m1 * m2) * c13 + (m2 * m3) * c23; c1 = m1 + m3 * px + m2 * py; Eq = c0 * mu + c1; one = LN.cstT(P, LN.ONE); ns = -(m1 * m3 + m1 * m2 + m3 * m2); O = [pa, pb, xs, ys, mu, Bqq, Eq, one, ns]
    KP, KO, sd, new = prune(P.nodes, [o.i for o in O], list(range(len(O)))); assert sd == {0: 0, 1: 1}, sd
    CHK = {k: new[Bq[k].i] for k in BASE if Bq[k].i in new}; CHK.update({k: new[v.i] for k, v in dict(U3=V['U3'], pa=pa, pb=pb, xs=xs, ys=ys, x3=x3, N2=N2, B2=B2, Nq=Nq, rN=rN, mu=mu, Bq=Bqq, px=px, py=py, c12=c12, c13=c13, c23=c23, c0=c0, c1=c1, Eq=Eq, one=one, ns=ns).items()}); return KP, KO, CHK, [new[Nq.i]]


