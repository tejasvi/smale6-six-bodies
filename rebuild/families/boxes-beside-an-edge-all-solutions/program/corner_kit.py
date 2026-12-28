"""corner_kit.py: Case 1 near the corner x = t = 0, boxes with |t| >= 1/16 and tau down to 0; the unknowns are scaled so that every value stays of size 1:
FT (36): Zh = tau^3 s t = +-(1 - t^2 z)^(1/2);  FU (36): v t = +-i + t^2 tau^4 z, u13 = U13 / tau^2;  C (12): s = t^3 tau^3 z;  BV (36): v = z, s = tau^-3 cbrt((v^3 - mu3h) / m2h).
The tests are those of edge_kit."""
import edge_kit as CK
EK = CK.EK; mp = CK.mp; V = EK.V
W3 = EK.W3
NAMES = CK.NAMES; B = CK.B; NB = CK.NB
z = V(0)
(tau, tau2, tau3, tau4, tau6, tau9, t, it, a2, a3, A2, A3, mu2, m2h, im2h, mu3, w1, w2, w3, w2h, omA2, omA3, vUp, vUm,
 om, om2) = (B[n] for n in NAMES)
OMS = {1: om, 2: om2}
t2 = t * t; t3 = t2 * t; t4 = t2 * t2; it2 = it * it; it3 = it2 * it; it4 = it2 * it2
mu3h = mu3 * it2          # mu3 / t^2 = (1 - tau^9) / (1 + tau^9 t^3)
ii = vUp * t              # the constant i
def sgn(e, s): return e if s > 0 else -e

def n5h_F(zeta, vt, u12t, u13t, u23t, ivt):
    """at a root with zeta = tau^3 s: N5 = tau^6 N5h (ivt = 1 / v)"""
    G = a3 * zeta ** 3 * vt ** 3 * u12t ** 3 + vt ** 3 * (A3 * A3 - vt * vt) * u13t ** 3 - zeta ** 3 * vt * vt * u23t ** 3
    return A3 * zeta ** 2 * G * t * ivt ** 2 + A3 * zeta ** 3 * vt ** 3 * u12t ** 3 - omA3 * a3 ** 3 * vt ** 3 * u13t ** 3 \
        - a3 ** 3 * zeta ** 3 * u23t ** 3

def prog(fam, cons=()):
    """dict(steps, F, rot, sv(k), comps, zs, refs): env 0 = z, 1..26 = base, then steps (then rot steps)."""
    if fam == 'FT':
        eps = cons[0]
        steps = [('rsqrt', 1 - t2 * z)]
        r1 = V(NB); Zh = sgn((1 - t2 * z) * r1, eps)
        steps += [('cbrt', t3 * mu3h + m2h * Zh ** 3)]
        Vv = V(NB + 1)
        steps += [('rsqrt', omA2 * (Zh * Zh + Vv * Vv)), ('rsqrt', (1 + t2) * (1 + Vv * Vv)), ('rsqrt', -((1 - tau6 * t2) * z)),
                  ('inv', Vv)]
        U12, u13T, Y, iV = V(NB + 2), V(NB + 3), V(NB + 4), V(NB + 5)
        F = Zh * Vv * U12 ** 3 * (tau6 * Zh * Zh - Vv * Vv) + tau6 * t3 * Vv * u13T ** 3 * (1 - t2 * Vv * Vv) \
            + Zh * Y ** 3 * (1 - tau6 * Zh * Zh * t2)
        nx = NB + 6; rot = []; rv = {}
        for k in (1, 2):
            Vk = OMS[k] * Vv
            rot += [('rsqrt', omA2 * (Zh * Zh + Vk * Vk)), ('rsqrt', (1 + t2) * (1 + Vk * Vk))]
            rv[k] = (Vk, V(nx), V(nx + 1)); nx += 2
        zeta = Zh * it
        N5h = n5h_F(zeta, Vv * it, t * U12, t2 * u13T, t * Y, t * iV)
        def sv(k):
            Vk, Uk, uk = (Vv, U12, u13T) if k == 0 else rv[k]
            d = dict(s=(zeta, -3), v=(Vk * it, 0), u12=(t * Uk, 0), u13=(t2 * uk, 0), u23=(t * Y, 0),
                     D12=(it2 * (tau6 * Zh * Zh - Vk * Vk), 0), D13=(it4 * (1 - t2 * Vk * Vk), 0),
                     D23=(it4 * (1 - tau6 * Zh * Zh * t2), 0), N3h=(it3 * (tau9 * Vv ** 3 - Zh ** 3), -3))
            if k == 0: d['N5h'] = (N5h, 6)
            return d
        comps = dict(zeta=zeta, u12=t * U12, u13=t2 * u13T, u23=t * Y)
        return dict(steps=steps, F=F, rot=rot, sv=sv, comps=comps, zs=zeta)
    if fam == 'FU':
        sg = cons[0]
        Vv = sgn(ii, sg) + t2 * tau4 * z
        steps = [('cbrt', (Vv ** 3 - t3 * mu3h) * im2h)]
        Zh = V(NB)
        steps += [('rsqrt', omA2 * (Zh * Zh + Vv * Vv)), ('rsqrt', (1 + t2) * (sgn(2 * ii, sg) * z + t2 * tau4 * z * z)),
                  ('rsqrt', -((1 - tau6 * t2) * (1 - Zh * Zh)))]
        U12, U13h, u23 = V(NB + 1), V(NB + 2), V(NB + 3)
        F = Zh * Vv * U12 ** 3 * (tau6 * Zh * Zh - Vv * Vv) + Vv * U13h ** 3 * (1 - t2 * Vv * Vv) \
            + t3 * Zh * u23 ** 3 * (1 - tau6 * Zh * Zh * t2)
        nx = NB + 4; rot = []; rv = {}
        for k in (1, 2):
            Vk = OMS[k] * Vv
            rot += [('rsqrt', omA2 * (Zh * Zh + Vk * Vk)), ('rsqrt', (1 + t2) * (1 + Vk * Vk))]
            rv[k] = (Vk, V(nx), V(nx + 1)); nx += 2
        zeta = Zh * it
        vU = sgn(ii, sg) * it; zx = t * z          # v = vU + tau^4 zx
        C1h = w1 * zeta ** 2 * (tau * tau4 * m2h + mu3 * zx * (2 * vU + tau4 * zx)) + tau * tau4 * w2h * (Vv * it) ** 2
        def sv(k):
            if k == 0:
                return dict(s=(zeta, -3), v=(Vv * it, 0), u12=(t * U12, 0), u13=(t * U13h, -2), u23=(t2 * u23, 0),
                            D12=(it2 * (tau6 * Zh * Zh - Vv * Vv), 0), D13=(it4 * (1 - t2 * Vv * Vv), 0),
                            D23=(it4 * (1 - tau6 * Zh * Zh * t2), 0), N3h=(it3 * (tau9 * Vv ** 3 - Zh ** 3), -3), C1h=(C1h, -2))
            Vk, Uk, uk = rv[k]
            return dict(s=(zeta, -3), v=(Vk * it, 0), u12=(t * Uk, 0), u13=(t2 * uk, 0), u23=(t2 * u23, 0),
                        D12=(it2 * (tau6 * Zh * Zh - Vk * Vk), 0), D13=(it4 * (1 - t2 * Vk * Vk), 0),
                        D23=(it4 * (1 - tau6 * Zh * Zh * t2), 0), N3h=(it3 * (tau9 * Vv ** 3 - Zh ** 3), -3))
        comps = dict(zeta=zeta, u12=t * U12, U13=t * U13h, u23=t2 * u23)
        return dict(steps=steps, F=F, rot=rot, sv=sv, comps=comps, zs=zeta)
    if fam == 'C':
        s = t3 * tau3 * z
        steps = [('cbrt', mu3h + m2h * tau9 * s ** 3)]
        v = V(NB)
        steps += [('rsqrt', omA2 * (v * v + tau6 * s * s)), ('rsqrt', (1 + t2) * (1 + t2 * v * v)),
                  ('rsqrt', -((1 - tau6 * t2) * (1 - tau6 * t2 * s * s)))]
        u12, u13T, u23T = V(NB + 1), V(NB + 2), V(NB + 3)
        F = z * v * u12 ** 3 * (tau6 * tau6 * s * s - v * v) + v * u13T ** 3 * (1 - t4 * v * v) \
            + t3 * z * u23T ** 3 * (1 - tau6 * tau6 * s * s * t4)
        nx = NB + 4; rot = []; rv = {}
        for k in (1, 2):
            vk = OMS[k] * v
            rot += [('rsqrt', omA2 * (vk * vk + tau6 * s * s)), ('rsqrt', (1 + t2) * (1 + t2 * vk * vk))]
            rv[k] = (vk, V(nx), V(nx + 1)); nx += 2
        def sv(k):
            vk, Uk, uk = (v, u12, u13T) if k == 0 else rv[k]
            return dict(s=(t3 * z, 3), v=(vk, 0), u12=(Uk, 0), u13=(t2 * uk, 0), u23=(t2 * u23T, 0),
                        D12=(tau6 * tau6 * s * s - vk * vk, 0), D13=(it4 * (1 - t4 * vk * vk), 0),
                        D23=(it4 * (1 - tau6 * tau6 * s * s * t4), 0), N3h=(v ** 3 - t3 ** 3 * tau9 * z ** 3, 6))
        comps = dict(v=v, u12=u12, u13=t2 * u13T, u23=t2 * u23T)
        return dict(steps=steps, F=F, rot=rot, sv=sv, comps=comps, zs=tau6 * t3 * z)
    if fam == 'BV':
        v = z
        steps = [('cbrt', (v ** 3 - mu3h) * im2h)]
        sh = V(NB)
        steps += [('rsqrt', omA2 * (sh * sh + v * v)), ('rsqrt', (1 + t2) * (1 + t2 * v * v)),
                  ('rsqrt', -((1 - tau6 * t2) * (1 - t2 * sh * sh))), ('inv', v)]
        u12, u13T, u23T, iv = V(NB + 1), V(NB + 2), V(NB + 3), V(NB + 4)
        F = sh * (v ** 3 * u12 ** 3 - t3 * u23T ** 3) * (tau6 * sh * sh - v * v) \
            + tau6 * t3 * (v ** 3 * u13T ** 3 + sh ** 3 * u23T ** 3) * (1 - t4 * v * v)
        nx = NB + 5; rot = []; rv = {}
        for k in (1, 2):
            vk = OMS[k] * v
            rot += [('rsqrt', omA2 * (sh * sh + vk * vk)), ('rsqrt', (1 + t2) * (1 + t2 * vk * vk))]
            rv[k] = (vk, V(nx), V(nx + 1)); nx += 2
        N5h = n5h_F(sh, v, u12, t2 * u13T, t2 * u23T, iv)
        def sv(k):
            vk, Uk, uk = (v, u12, u13T) if k == 0 else rv[k]
            d = dict(s=(sh, -3), v=(vk, 0), u12=(Uk, 0), u13=(t2 * uk, 0), u23=(t2 * u23T, 0),
                     D12=(tau6 * sh * sh - vk * vk, 0), D13=(it4 * (1 - t4 * vk * vk), 0),
                     D23=(it4 * (1 - tau6 * sh * sh * t4), 0), N3h=(tau9 * v ** 3 - sh ** 3, -3))
            if k == 0: d['N5h'] = (N5h, 6)
            return d
        comps = dict(zeta=sh, u12=u12, u13=t2 * u13T, u23=t2 * u23T)
        return dict(steps=steps, F=F, rot=rot, sv=sv, comps=comps, zs=sh)
    raise ValueError(fam)

FAMS_ALL = ('FT', 'FU', 'C', 'BV')
CONS = {'FT': ((1,), (-1,)), 'FU': ((1,), (-1,)), 'C': ((),), 'BV': ((),)}
PROGS = {(f, c): prog(f, c) for f in FAMS_ALL for c in CONS[f]}

def seeds(b, fams=FAMS_ALL):
    """(family, sign, label, z0, steps) at the point b: formulas of leading order; BV roots from the cubic u12^3 v^3 - tau^6 sh^2 u12^3 v - t^3 u23^3 = 0 (3 per branch)."""
    tv, tauv = b['t'], b['tau']; ta6 = tauv ** 6
    m2hv = b['m2h']; im2hv = b['im2h']; m3 = b['mu3'] / tv ** 2
    I = mp.mpc(0, 1); SG = (1, -1); out = []
    if 'FT' in fams:
        for eps in SG:
            Zh0 = mp.mpf(eps)
            for k in range(3):
                V0 = mp.cbrt(m2hv * Zh0 ** 3) * W3 ** k
                for s12 in SG:
                    U0 = s12 / mp.sqrt((1 + ta6) * (Zh0 * Zh0 + V0 * V0))
                    for s13 in SG:
                        u13 = s13 / mp.sqrt((1 + tv * tv) * (1 + V0 * V0))
                        R = -V0 * U0 ** 3 * (ta6 * Zh0 * Zh0 - V0 * V0)
                        for j in range(3):
                            Y = mp.cbrt(R) * W3 ** j
                            q = -1 / ((1 - ta6 * tv * tv) * Y * Y)
                            out.append(('FT', (eps,), ('FT', eps, k, s12, s13, j), q,
                                        [1 / mp.sqrt(1 - tv * tv * q), V0, U0, u13, Y, 1 / V0]))
    if 'FU' in fams:
        for sg in SG:
            V0 = sg * I
            for k in range(3):
                Zh0 = mp.cbrt(V0 ** 3 * im2hv) * W3 ** k
                for s12 in SG:
                    U0 = s12 / mp.sqrt((1 + ta6) * (Zh0 * Zh0 + V0 * V0))
                    R = -Zh0 * U0 ** 3 * (ta6 * Zh0 * Zh0 + 1)
                    for j in range(3):
                        U13h = mp.cbrt(R) * W3 ** j
                        d = 1 / (2 * sg * I * U13h * U13h)
                        for s23 in SG:
                            out.append(('FU', (sg,), ('FU', sg, k, s12, j, s23), d,
                                        [Zh0, U0, U13h, s23 / mp.sqrt(-(1 - ta6 * tv * tv) * (1 - Zh0 * Zh0))]))
    T23 = lambda s2: -(1 - ta6 * tv * tv) * (1 - ta6 * tv * tv * s2)
    if 'C' in fams:
        for k in range(3):
            v0 = mp.cbrt(m3) * W3 ** k; c0 = 1 / mp.sqrt(T23(0))
            for s12 in SG:
                a0 = s12 / mp.sqrt((1 + ta6) * v0 * v0)
                for s13 in SG:
                    b0 = s13 / mp.sqrt((1 + tv * tv) * (1 + tv * tv * v0 * v0))
                    out.append(('C', (), ('C', k, s12, s13), b0 ** 3 / (v0 * v0 * a0 ** 3), [v0, a0, b0, c0]))
    if 'BV' in fams:
        for k in range(3):
            sh0 = mp.cbrt(-m3 * im2hv) * W3 ** k
            for s12 in SG:
                a0 = s12 / mp.sqrt((1 + ta6) * sh0 * sh0)
                for s13 in SG:
                    b0 = s13 / mp.sqrt(1 + tv * tv)
                    c0 = 1 / mp.sqrt(-(1 - ta6 * tv * tv) * (1 - tv * tv * sh0 * sh0))
                    rts = mp.polyroots([a0 ** 3, 0, -ta6 * sh0 * sh0 * a0 ** 3, -tv ** 3 * c0 ** 3], maxsteps=200, extraprec=100)
                    for j, v0 in enumerate(rts):
                        out.append(('BV', (), ('BV', k, s12, s13, j), v0, [sh0, a0, b0, c0, 1 / v0]))
    return out
