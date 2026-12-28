"""prog_i_v1.py: programs of the lower-neck kind I = INVERSE unknowns for the eight large zeros O_40 .. O_47: pins e, s, v (joined rows) or e, s, v, U2, V3 (kind); unknowns p, q, al, be, ga.
  D = e^2:  xi = 1 / (D p), eta = 1 / (D q), a = D p al, b = D q be, h = D p q ga of kind W, weight 1;  PM y = e U2 / (D p), x = e U3 / (D q), c13 = al e U2, c12 = be e U3, c23 = ga U2 U3 / e
  prog_F()  -> FP, FO, CHK   row program of the kind (values gI 0 .. 4)          prog_K() -> KP, KO, CHK   exclusion program 'IK': KO = [e^2 U3^2, e^2 U2^2, p, q, K1, Kf1]
       K1 = kTn p q S - T nu,  Kf1 = - kTn p q S - T nu,  nu = G p q + m2 U2^3 q + m3 U3^3 p   (= p q x K, Kf of kind W, weight 1; valid at every point, no row used)
  joint()   -> FP, FO        short joined rows: root rows Q', B' (values of the root kind), then the five rows, unknowns fv0 .. fv6 = U2, V3, p, q, al, be, ga
The caller sets the path of ln_ptm_v2 and set_sc(96) first."""
import ln_ptm_v2 as LN
from prog_h_v1 import BASE, prune


def parts(B, U2, V3, p, q, a, b, g):
    e, e2, m2, m3, G, iu = B['e'], B['e2'], B['m2'], B['m3'], B['G'], B['iu']
    U3 = iu * U2 + G * V3; u, t = U2 * U2, U3 * U3; pb, pa = e2 * u, e2 * t; p2, q2 = p * p, q * q; d2 = e2 * e2; d3 = d2 * e2
    a2, b2, g2 = a * a, b * b, g * g; a3, b3, g3 = a2 * a, b2 * b, g2 * g; n2, n3 = m2 * U2, m3 * U3
    f1 = (a2 * (1 - pb)) * (d2 * p2 - 1) - 1
    f2 = (b2 * (1 - pa)) * (d2 * q2 - 1) - 1
    f3 = (g2 * (u - t)) * (q2 - p2) - 1
    p3, q3 = p2 * p, q2 * q
    f4 = n2 * q3 + n3 * p3 + (G * d3) * (p3 * q3)
    up, tq = u * p2, t * q2; A3, B3 = a3 * (d3 * up - 1), b3 * (d3 * tq - 1)
    f5 = (U2 * (m2 + (e2 * e * G) * u)) * A3 + n3 * B3 + (n3 * (u * U2)) * (g3 * (up - tq))
    return dict(U3=U3, u=u, t=t, pa=pa, pb=pb, A3=A3, B3=B3, n2=n2, n3=n3, rows=[f1, f2, f3, f4, f5])


def excl(B, D, p, q):
    S = D['n2'] * D['A3'] + D['n3'] * D['B3']; pq = p * q; nu = B['G'] * pq + ((D['n2'] * D['u']) * q + (D['n3'] * D['t']) * p); l1 = B['kTn'] * (pq * S); r1 = B['T'] * nu
    return S, nu, l1 - r1, -(l1 + r1)


def prog_F():
    P = LN.Prog(); B = LN.base_trace(P); U2, V3 = LN.pv(P, 3), LN.pv(P, 4); Z = [LN.fv(P, j) for j in range(5)]; D = parts(B, U2, V3, *Z); FP, FO, new = prune(P.nodes, [r.i for r in D['rows']], None)
    CHK = {k: new[B[k].i] for k in BASE if B[k].i in new}; CHK.update(U3=new[D['U3'].i], A3=new[D['A3'].i], B3=new[D['B3'].i]); CHK.update({'r%d' % i: FO[i] for i in range(5)}); return FP, FO, CHK


def prog_K():
    P = LN.Prog(); B = LN.base_trace(P); U2, V3 = LN.pv(P, 3), LN.pv(P, 4); Z = [LN.fv(P, j) for j in range(5)]; D = parts(B, U2, V3, *Z); S, nu, K1, Kf1 = excl(B, D, Z[0], Z[1])
    O = [D['pa'], D['pb'], Z[0], Z[1], K1, Kf1]; KP, KO, new = prune(P.nodes, [o.i for o in O], None)
    CHK = {k: new[B[k].i] for k in BASE if B[k].i in new}; CHK.update({k: new[v.i] for k, v in dict(U3=D['U3'], pa=D['pa'], pb=D['pb'], p=Z[0], q=Z[1], A3=D['A3'], B3=D['B3'], Sx=S, nu=nu, K1=K1, Kf1=Kf1).items()}); return KP, KO, CHK


def joint():
    P = LN.Prog(); B = LN.base_trace(P); Z = [LN.fv(P, j) for j in range(7)]; U2, V3 = Z[:2]; Q, w = LN.u_parts(B, U2); Br = B['m3'] * B['Tp'] * V3 + B['Tp'] + U2 * w; D = parts(B, *Z)
    FP, FO, _ = prune(P.nodes, [r.i for r in [Q, Br] + D['rows']], None); return FP, FO
