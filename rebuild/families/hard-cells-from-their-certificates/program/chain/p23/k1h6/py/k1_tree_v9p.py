import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import k1_tree_v9m as M
TR, T, K, L = M.TR, M.T, M.K, M.TR.L
TV = L.TV
S2, G2, H, CE, mp, np = TV.S2, TV.G, TV.H, TV.CE, TV.mp, TV.np
T_ = L.T_


def patient(par, cid, xb, pcs, hs):
    ONE = S2.ONE; ch = par.cs.get(cid)[0]; cd, yd, gR, gM = par.cfg; prg, ou, k, _ = H.prog(cid, par.rec['cls'], 'rows'); Yf = np.linalg.inv(G2._cmat(ch.fJn(*[v / ONE for v in pcs], *xb), (6, 6))); Ks = H.kits(max(par.cfg), par.KW)
    x0 = [(int(round(z.real * ONE)), int(round(z.imag * ONE))) for z in xb]; y0 = [[(H.rnd20(Yf[i, j].real), H.rnd20(Yf[i, j].imag)) for j in range(6)] for i in range(6)]; X, Y = S2.C.newton(Ks, k, 6, cd, yd, pcs, hs, x0, y0, prg, ou)
    chk = lambda r: CE.checkE(Ks[gR], Ks[gM], Ks[cd], Ks[yd], k, 6, prg, ou, pcs, hs, r[:6], r[6:], X, Y, detail=True)[:4]
    img = lambda A, B, r: [A[i] + sum(B[i][j] * r[j] for j in range(12)) // ONE + 1 for i in range(12)]
    ok, wr, A, B = chk([1] * 12); rad = [max(1, 3 * a) for a in A]; ok, wr, A, B = chk(rad); n = 0; hist = [wr]
    while not ok and n < 14:
        rad = [max(1, (5 * v) // 4) for v in img(A, B, rad)]; ok, wr, A, B = chk(rad); n += 1; hist.append(wr)
        if not math.isfinite(wr) or wr > 1e6 or (n > 5 and wr > 1.5 * min(hist)): return None
    if not ok: return None
    r2 = [max(1, (5 * a) // 4) for a in A]
    for _ in range(8):
        if any(a > b for a, b in zip(r2, rad)): break
        o2, w2, A2, B2 = chk(r2)
        if o2: rad = r2; break
        r2 = [max(1, (5 * v) // 4) for v in img(A2, B2, r2)]
    return dict(x0=x0, y0=y0, X=X, Ks=Ks, rad=rad, n=n)


def relax(par, path):
    sp = S2.subPar(path, par.pc, par.h)
    if sp is None: return None
    pcs, hs = sp; uc = [(pcs[t] - par.pc[t]) / par.h[t] for t in range(3)]; X0 = []
    for z in par.rec['centre'][:6]: X0.append(complex(*[sum(d * uc[0] ** m[0] * uc[1] ** m[1] * uc[2] ** m[2] for d, m in zip(z[i], par.monos)) / S2.ONE for i in (0, 1)]))
    xb = np.array([complex(z) for z in G2.refine(par.ch, np.array(X0, dtype=complex), [mp.mpf(v) / S2.ONE for v in pcs])], dtype=complex); q = patient(par, par.cid, xb, pcs, hs)
    if q is None: return None
    rad = q['rad']; Q = CE.xR(par.KR, q['Ks'][par.cfg[0]], q['X'])
    for j in range(6):
        z = par.PR[j]
        for a, hi in path: z = TV.RT.cres(par.KR, a, hi, z)
        D = T_.csub(par.KR, z, Q[j])
        if not (T_.mag1(par.KR, D[0]) + rad[j] <= par.rRp[j] and T_.mag1(par.KR, D[1]) + rad[6 + j] <= par.rIp[j]): return None
    return dict(box=dict(pc=pcs, h=hs), seed=dict(x0=[list(v) for v in q['x0']], Y0=[[list(v) for v in row] for row in q['y0']]), radii=dict(rR=rad[:6], rI=rad[6:]), relaxed=q['n'])


class LiftP(M.LiftM):
    def fresh(self, path):
        nd = self.par.node(path)
        r = nd.get('record')
        if r is not None:
            if not nd.get('contB'): return None
        elif nd.get('parB'):
            try: r = relax(self.par, path)
            except Exception: r = None
            if r is None: return None
            r = dict(r, orders=self.rec['orders'], kit=self.rec['kit'], chart=self.rec['chart'])
            self.st['relaxed'] = self.st.get('relaxed', 0) + 1
        else: return None
        self.st['certs'] += 1
        return r, K.rec_env(r, self.W)


TR.Lift = LiftP

if __name__ == '__main__':
    TR.main()
