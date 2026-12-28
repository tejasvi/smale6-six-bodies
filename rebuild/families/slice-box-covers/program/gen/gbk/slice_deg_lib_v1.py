import os, importlib.util
HERE = os.path.dirname(os.path.abspath(__file__))

def _load(name, fn):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, fn))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m
STOP_NAMES = ['m2b', 'm2b_q', 'm02_qp', 'm0b_qp', 'aQuP', 'r30_p', 'm12_p0', 'm1b_p', 'm01_p', 'DY12', 'DY13', 'DY23', 'P2', 'P3']

def build_deg(SS, out, ino):
    byname = {}
    for n in SS.topo([out['Q13'], out['Q23'], out['Q12']]):
        if n.name:
            byname.setdefault(n.name, {})[n.uid] = n

    def N(nm):
        d = byname[nm]
        assert len(d) == 1, (nm, len(d))
        return list(d.values())[0]
    leaves = {}
    for n in SS.topo([out['Q13'], out['Q23']]):
        if n.op in ('varP', 'inQ', 'one'):
            leaves[n.op] = n
    P, Q, ONE = (leaves['varP'], leaves['inQ'], leaves['one'])
    m2b, m2b_q, m02_q, m0b_q = (N('m2b'), N('m2b_q'), N('m02_qp'), N('m0b_qp'))
    aQuP, r30, m12, m1b, m01 = (N('aQuP'), N('r30_p'), N('m12_p0'), N('m1b_p'), N('m01_p'))
    DY12, DY13, DY23, P2, P3 = (N('DY12'), N('DY13'), N('DY23'), N('P2'), N('P3'))
    a1, a3, a3_3, u, u2, u3 = (ino['a1'], ino['a3'], ino['a3_3'], ino['u'], ino['u2'], ino['u3'])
    apu, dX12, dX13, dX23 = (ino['apu'], ino['dX12_u'], ino['dX13_a'], ino['dX23_ua'])
    W = a1 * u2 * P2 + ONE
    A_ = -(dX12 * W * DY23 * apu) * m2b + DY12 * a3_3 * a1 * u2 * apu * dX12 * P2.sq()
    B_ = (a1.sq() * u2 * dX12 * P2).mulI() * m2b_q - aQuP.mulI() * m02_q + (a1 * u3 * (P3 * P2)).mulI() * m0b_q
    r31p = (u * dX13 * P).mulNegI()
    C_ = r30 * m12 - u3 * P * (r30 * m1b - DY12 * DY13 * apu * m01) - a1 * dX12 * u2 * apu * DY12 * DY13 * m12 - u3 * apu * DY12 * dX13 * dX12 * a3_3 * P3
    E_ = -(r31p * m02_q) + u3 * P * (r31p * P2) * m0b_q + a1 * dX12 * u2 * r31p * m2b_q
    det = A_ * E_ - B_ * C_
    for nd, nm in ((A_, 'degA'), (B_, 'degB'), (C_, 'degC'), (E_, 'degE'), (det, 'degDet'), (r31p, 'degR31p'), (W, 'degW')):
        nd.nm(nm)
    Q12 = out['Q12']
    lE = [E_, E_, a3, a3, Q12, Q12, u2, u2, apu, apu, dX12, dX12, dX12] + [DY12] * 5
    lD13 = [det, det, P, P, u3, u3, dX13, dX13, dX13] + [DY13] * 5
    lB = [B_, B_, a3, a3, Q12, Q12, u2, u2, apu, apu, dX12, dX12, dX12] + [DY12] * 5
    lD23 = [det, det, dX23] + [DY23] * 5
    stop = {N(nm).uid for nm in STOP_NAMES}
    return dict(A=A_, B=B_, C=C_, E=E_, det=det, r31p=r31p, W=W, Q12=Q12, P=P, Q=Q, ONE=ONE, DY12=DY12, DY13=DY13, DY23=DY23, lE=lE, lD13=lD13, lB=lB, lD23=lD23, stop=stop, byname=N, outs=[E_, B_, det, Q12, DY12, DY13, DY23, C_, A_])

def new_nodes(SS, dg, main_uids):
    return [n for n in SS.topo([dg['A'], dg['B'], dg['C'], dg['E'], dg['det']]) if n.uid not in main_uids]

def degQ_eval(L, TE, prodHi, prodLo, SS, dg, vals):
    order = SS.topo([dg['A'], dg['B'], dg['C'], dg['E'], dg['det']])
    v = TE.run([n for n in order if n.uid not in vals], {}, dict(vals))
    lists = [[v[n.uid] for n in dg[k]] for k in ('lE', 'lD13', 'lB', 'lD23')]
    if not all((t.ok for l in lists for t in l)):
        return False
    lE, lD13, lB, lD23 = lists
    if not 4 * prodHi([L.pHi(t) for t in lE]) < prodLo([L.pLo(t) for t in lD13]):
        return False
    return 4 * prodHi([L.pHi(t) for t in lB]) < prodLo([L.pLo(t) for t in lD23])
