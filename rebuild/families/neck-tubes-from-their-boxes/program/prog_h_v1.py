"""prog_h_v1.py: programs of the lower-neck kind H for the four near zeros HR_00 .. HR_03: pins e, s, v (joined rows) or e, s, v, U2, V3 (kind); unknowns p, sg, al, be, gb.
  d = m1 = e^4 s^3, rho = i (1 + G sg), PM y = e U2 / (d p), x = e U3 / (d rho p), c13 = al u3, c12 = be u2
  prog_F()  -> FP, FO, CHK   row program of the kind (values gH 0 .. 4)          prog_K() -> KP, KO, CHK   exclusion program 'HK': KO = [e^2 U3^2, e^2 U2^2, p, rho, K1, Kf1]
       K1 = kTn rho p S - T e (e^2 s^3 rho p + kap2),  Kf1 = - kTn rho p S - T e (..)   (= rho p x K, Kf of kind W, weight number 1; valid at every point, no row used)
  joint()   -> FP, FO        short joined rows: root rows Q', B' (values of the root kind), then the five rows, unknowns fv0 .. fv6 = U2, V3, p, sg, al, be, gb
The caller sets the path of ln_ptm_v2 and set_sc(96) first."""
import ln_ptm_v2 as LN
BASE = ('S', 'C', 'Pv', 'Qv', 'G', 'm1', 'dl', 'm2', 'm3', 't', 'T', 'tau3', 'kTn')


def prune(nodes, outs, seeds):
    """keep what the outputs need; seeds renumbered"""
    need = set(); st = list(outs)
    AR = {'add': (1, 2), 'sub': (1, 2), 'mul': (1, 2), 'neg': (1,), 'smul': (2,), 'rcp': (1,), 'fv': (), 'pv': (), 'cst': ()}
    while st:
        k = st.pop()
        if k in need: continue
        need.add(k); st += [k - nodes[k][a] for a in AR[nodes[k][0]]]
    new, out = {}, []
    for k in sorted(need):
        n = list(nodes[k]); new[k] = len(out)
        for a in AR[n[0]]: n[a] = new[k] - new[k - n[a]]
        out.append(tuple(n))
    sd = sorted({n[2] for n in out if n[0] == 'rcp'}); assert sd == list(range(len(sd))), sd
    return out, [new[o] for o in outs], new


def parts(B, U2, V3, p, sg, a, b, g):
    """ring code of the rows and the exclusion; B = base values"""
    e, e2, m2, m3, G, iu, Pv, d = B['e'], B['e2'], B['m2'], B['m3'], B['G'], B['iu'], B['Pv'], B['m1']
    U3 = iu * U2 + G * V3; u, t = U2 * U2, U3 * U3; pb, pa = e2 * u, e2 * t; Gs = G * sg; rho = iu * (1 + Gs); q = rho * p; p2, q2 = p * p, q * q; d2 = d * d
    a2, b2, g2 = a * a, b * b, g * g; a3, b3, g3 = a2 * a, b2 * b, g2 * g
    f1 = (a2 * (1 - pb)) * (d2 * p2 - 1) - 1
    f2 = (b2 * (1 - pa)) * (d2 * q2 - 1) - 1
    f3 = (g2 * (u - t)) * (rho * rho - 1) - 1
    f4 = iu * (U2 * Pv) + m3 * V3 - iu * ((m2 * U2) * (sg * (3 + 3 * Gs + Gs * Gs))) + (d2 * d) * (q2 * q)
    kap = 2 * (iu * (U2 * V3)) + G * (V3 * V3) + t * (2 * sg + G * (sg * sg)); dp, dq = (d2 * e2) * (u * p2) - 1, (d2 * e2) * (t * q2) - 1; n3 = m3 * U3; A3, B3 = a3 * dp, b3 * dq
    f5 = p * ((U2 * (m2 + (e2 * e * G) * u)) * A3 + n3 * B3) + e * ((n3 * (u * U2)) * (g3 * kap))
    return dict(U3=U3, u=u, t=t, pa=pa, pb=pb, rho=rho, q=q, A3=A3, B3=B3, n3=n3, rows=[f1, f2, f3, f4, f5])


def excl(B, D, U2, V3, p, sg):
    e, e2, m2, m3, G, iu, Pv = B['e'], B['e2'], B['m2'], B['m3'], B['G'], B['iu'], B['Pv']; u = D['u']
    S = (m2 * U2) * D['A3'] + D['n3'] * D['B3']; g1 = G * V3
    kap2 = iu * ((u * U2) * (m2 * sg - Pv)) + (m3 * V3) * (g1 * (3 * (iu * U2) + g1) - 3 * u)
    q1 = B['kTn'] * (D['rho'] * (p * S)); r1 = B['T'] * (e * ((e2 * (B['s2'] * B['s'])) * D['q'] + kap2))
    return S, kap2, q1 - r1, -(q1 + r1)


def prog_F():
    P = LN.Prog(); B = LN.base_trace(P); U2, V3 = LN.pv(P, 3), LN.pv(P, 4); Z = [LN.fv(P, j) for j in range(5)]; D = parts(B, U2, V3, *Z); FP, FO, new = prune(P.nodes, [r.i for r in D['rows']], None)
    CHK = {k: new[B[k].i] for k in BASE if B[k].i in new}; CHK.update(U3=new[D['U3'].i], rho=new[D['rho'].i], q=new[D['q'].i], A3=new[D['A3'].i], B3=new[D['B3'].i]); CHK.update({'r%d' % i: FO[i] for i in range(5)}); return FP, FO, CHK


def prog_K():
    P = LN.Prog(); B = LN.base_trace(P); U2, V3 = LN.pv(P, 3), LN.pv(P, 4); Z = [LN.fv(P, j) for j in range(5)]; D = parts(B, U2, V3, *Z); S, kap2, K1, Kf1 = excl(B, D, U2, V3, Z[0], Z[1])
    O = [D['pa'], D['pb'], Z[0], D['rho'], K1, Kf1]; KP, KO, new = prune(P.nodes, [o.i for o in O], None)
    CHK = {k: new[B[k].i] for k in BASE if B[k].i in new}; CHK.update({k: new[v.i] for k, v in dict(U3=D['U3'], pa=D['pa'], pb=D['pb'], p=Z[0], rho=D['rho'], q=D['q'], A3=D['A3'], B3=D['B3'], Sx=S, kap2=kap2, K1=K1, Kf1=Kf1).items()}); return KP, KO, CHK


def joint():
    P = LN.Prog(); B = LN.base_trace(P); Z = [LN.fv(P, j) for j in range(7)]; U2, V3 = Z[:2]; Q, w = LN.u_parts(B, U2); Br = B['m3'] * B['Tp'] * V3 + B['Tp'] + U2 * w; D = parts(B, *Z)
    FP, FO, _ = prune(P.nodes, [r.i for r in [Q, Br] + D['rows']], None); return FP, FO


def fibre(FP):
    """number of products of a program"""
    return sum(n[0] == 'mul' for n in FP)
