"""low_m.py: the 18 solutions Mm (s near i) and the 18 solutions Mp (s near -i) in programs that are regular at t = 0 and n1 = 0.  n1 = tau^3, v = V / tau, s = sM + t^2 y (sM^2 = A3 / A2), u12 = (tau / t) U12, u13 = tau U13, u23 = U23 / t.
Charts: tt: t = x0, tau = x1;  st: t = x0 x1, tau = x1;  tr: t = x0, tau = x0 x1.  C1 = w1 s^2 + w2 v^2 + w3 s^2 v^2 has a hidden cancellation and is an entry of its own."""
import end_kit as EK
mp = EK.mp; V = EK.V; W3 = EK.W3


def sc(chart, e, f):
    """t^e tau^f in the scales (x0, x1) of the chart"""
    return (e, f) if chart == 'tt' else (e, e + f) if chart == 'st' else (e + f, f)


def prog(chart, name, nm):
    IX = {n: i + 1 for i, n in enumerate(nm)}; B = {n: V(i) for n, i in IX.items()}; NB = len(nm) + 1; y = V(0); g = B.__getitem__
    x0, x1, t2, t3, tau2, tau3, a2, A2, eh, n2, n3, A3, a3, iA2, iS, w2, w3, om, om2 = map(g, ('x0', 'x1', 't2', 't3', 'tau2', 'tau3', 'a2', 'A2', 'eh', 'n2', 'n3', 'A3', 'a3', 'iA2', 'iS', 'w2', 'w3', 'om', 'om2')); sM = g('sMp' if name == 'Mp' else 'sMm')
    st = []; n = [NB]
    def step(kind, R): st.append((kind, R)); n[0] += 1; return V(n[0] - 1)
    s = sM + t2 * y; wy = y * (2 * sM + t2 * y); VV = step('cbrt', -(n2 * A2 * s ** 3 + n3 * A3)); U12 = step('rsqrt', eh * (tau2 * A2 * s ** 2 - VV ** 2)); U13 = step('rsqrt', (1 - A3) * (VV ** 2 - tau2 * A3)); U23 = step('rsqrt', (A2 - A3) * A2 * wy)
    D12h = tau2 * A2 * A2 * s ** 2 - VV ** 2; D13h = tau2 * A3 * A3 - VV ** 2; D23 = A3 * A3 - A2 * A2 * s ** 2
    F = a3 * s * VV * D12h * U12 ** 3 - t3 * a2 * VV * D13h * U13 ** 3 + s * D23 * U23 ** 3; S = lambda x, e, f: (x,) + sc(chart, e, f)
    if chart == 'st': C1 = (x0 * x0 * w3 * wy * VV ** 2 + x1 * iS * (tau2 * s ** 2 - VV ** 2 * iA2), 0, 0)                 # tau^-2 t^2 = x0^2, tau^-2 tau^3 = x1
    elif chart == 'tr': C1 = (w3 * wy * VV ** 2 + x0 * x1 ** 3 * iS * (tau2 * s ** 2 - VV ** 2 * iA2), 0, -2)              # tau^-2 t^2 = x1^-2, tau = x0 x1
    else: C1 = (t2 * w3 * wy * VV ** 2 + tau3 * iS * (tau2 * s ** 2 - VV ** 2 * iA2), 0, -2)
    q0 = dict(s=S(s, 0, 0), v=S(VV, 0, -1), u12=S(U12, -1, 1), u13=S(U13, 0, 1), u23=S(U23, -1, 0), D12=S(D12h, 0, -2), D13=S(D13h, 0, -2), D23=S(D23, 0, 0), N3h=S(-(A2 * (VV ** 3 - tau3 * s ** 3)), 0, -3), C1=C1)
    rot = []
    for k, o in ((1, om), (2, om2)):
        sk = o * s; rot += [('rsqrt', eh * (tau2 * A2 * sk ** 2 - VV ** 2)), ('rsqrt', (A2 - A3) * (A2 * sk ** 2 - A3))]
    pr = dict(name=name, chart=chart, steps=st, F=F, rot=rot, q0=q0, comps=dict(V=VV, U12=U12, U13=U13, U23=U23), s=s, V=VV)
    return pr


# ---------------- names (k, sign of u13, j) of the solutions at t = tau = 0 ----------------
def ref_start(name, lab):
    k, s13, j = lab; sg = -1 if name == 'Mp' else 1; g0 = mp.sqrt(mp.mpf(3) / 2); sM = sg * mp.mpc(0, 1); eh = -2j * g0; V0 = mp.power(mp.mpf(3) / 2 * (1 + 1j * sg), mp.mpf(1) / 3) * W3 ** k
    U12 = 1 / mp.sqrt(-eh * V0 ** 2); U13 = s13 / (mp.sqrt(2) * V0); c = V0 * U12 / (2 * eh); U23 = mp.power(c, mp.mpf(1) / 3) * W3 ** j; y = 1 / (4 * sM * U23 ** 2); return y, [V0, U12, U13, U23]


LABS = [(k, a, j) for k in range(3) for a in (1, -1) for j in range(3)]
