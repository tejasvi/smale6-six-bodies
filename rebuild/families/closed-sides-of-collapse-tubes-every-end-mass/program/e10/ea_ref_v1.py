import sys, os, math, copy; sys.dont_write_bytecode = True; sys.path[:0] = [os.path.dirname(os.path.abspath(__file__))]
from fractions import Fraction as Q
import numpy as np
import ea_side_v1 as E, ea_piece_v1 as P
from ea_side_v1 import ONE, digs
TK = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'kernel') + '/'; sys.path += [TK + 'pk2fast']
import pk2fast_v2 as F
KS = {}; G = 1 << 20
def ker(cls, prm):
    if (cls, prm) not in KS: KS[cls, prm] = F.Kernel(TK + 'rows/rows_coll_%s.py' % cls, *prm)
    return KS[cls, prm]
def cell2(s, p0, H, x0, old, facs=(1.3, 1.7), certout=False, its=5):
    np, G, SD, XT = F.np, F.G, F.SD, F.XT
    N = s.N; x0, r0 = s.zero(p0, x0)
    if not r0 < 1e-5: return dict(rc=2, worst=np.inf, why='centre')
    nd = s.nodes(p0, H, x0)
    if nd is None or not np.all(np.isfinite(nd[0])) or np.max(nd[1]) > 1e-6 * max(1., np.max(np.abs(nd[0]))): return dict(rc=2, worst=np.inf, why='nodes', x0=x0)
    Z, _, J = nd; Ys = F.digits.inverse(J); sc = s.PC @ Z; sy = s.PY @ Ys.reshape(len(Z), N * N); cen = [G.dy_poly({m: sc[i, l] for i, m in enumerate(s.msC)}) for l in range(N)]; cen = [old.get(l, c_) for l, c_ in enumerate(cen)]; Yd = [[G.dy_poly({m: sy[i, a * N + j] for i, m in enumerate(s.msY)}) for j in range(N)] for a in range(N)]
    fit = float(np.max(np.abs(Z - np.linalg.pinv(s.PC) @ sc))) if False else 0.
    pdy = [G.dy_poly({(0, 0, 0): complex(p0[b]), tuple(1 if i == b else 0 for i in range(3)): complex(H[b])}) for b in range(3)]; d = s.pack(cen, Yd, pdy); A = s.normA(d)
    if A is None: return dict(rc=4, worst=np.inf, why='range A', x0=x0)
    Af = np.array([a / 2.0 ** SD for a in A] * 2); best = None; tr = []
    for f in facs:
        rad = 1.2 * f * Af + 1e-18
        for it in range(its):
            radN = [max(1, int(np.ceil(r * 2.0 ** SD)) + 1) for r in rad]; B = s.normB(d, radN)
            if B is None: tr.append('range'); break
            ok, w, rin = s.test(A, B, radN); tr.append(round(w, 3)); Bf = np.array([b / 2.0 ** SD for b in B]).reshape(N, N); Bf = np.block([[Bf, Bf], [Bf, Bf]])
            if best is None or w < best[0]: best = (w, ok, radN, rin, float(np.max(np.abs(np.linalg.eigvals(Bf)))))
            if ok or not np.max(np.abs(np.linalg.eigvals(Bf))) < 1: break
            rad = f * F.digits.solve_real(np.eye(2 * N) - Bf, Af)
        if best and best[1]: break
    if best is None: return dict(rc=4, worst=np.inf, why='range B', x0=x0, Amax=float(np.max(Af)))
    w, ok, radN, rin, rho = best; r = dict(rc=0 if ok else 3, worst=w, x0=x0, Amax=float(np.max(Af)), rho=rho, tr=tr, sc=sc, d=d, radN=radN)
    if ok and certout:
        st = lambda dp, ts: [XT.enc_stream(96, ts, dp[0]), XT.enc_stream(96, ts, dp[1])]
        r['cert'] = dict(rows=s.rows, point='', N=N, p0=[float(a) for a in p0], H=[float(a) for a in H], DC=s.DC, DY=s.DY, radN=radN, row_ok=True, worst=w, float_rho=rho, float_rmax=0., rinN=rin, RADMUL=1.0, engine='mixtm5', builder='XGSingleV1.buildProg1', params='ppoly', gen='pk2fast_v2', prog=s.prog, out=s.out, body=s.body, outB=s.outB,
                         pcs=[[[list(t), int(c)] for t, c in sorted(pdy[b][0].items())] for b in range(3)], par_st=[[] for _ in range(N)], lam_st=[], cen_st=[[st(cen[l], s.ts6)] for l in range(N)], Y_st=[[[st(Yd[a][j], s.tsY)] for j in range(N)] for a in range(N)], LR=s.LR, LM=s.LM, SDATA=SD, wd=96, WD=96)
    return r

def grid(box):
    o = []
    for i in range(3): lo, hi = (box[2 * i] - box[2 * i + 1]) // G * G, -(-(box[2 * i] + box[2 * i + 1]) // G) * G; o += [(lo + hi) // 2, (hi - lo) // 2]
    return o
def need(T, box, cen):
    al = [Q(box[2 * i] - T.box[2 * i], T.box[2 * i + 1]) for i in range(3)]; be = [Q(box[2 * i + 1], T.box[2 * i + 1]) for i in range(3)]; o = [0] * 12
    import ea_fast_v1 as FA
    for l in range(6):
        for q in (0, 1):
            den, d = FA.exact_reexp(digs(T.cen[l][0][q], len(T.TS)), T.TS, al, be); o[l + 6 * q] = -(-sum(abs(d.get(t, 0) - w * den) for t, w in zip(T.TS, digs(cen[l][0][q], len(T.TS)))) // den)
    return o
def make(T0, box, prms=((6, 3, 8, 6), (8, 3, 8, 6))):
    b = grid(box); S = P.sub(T0, b); c, h = [b[2 * i] / ONE for i in range(3)], [b[2 * i + 1] / ONE for i in range(3)]
    old = {l: tuple({t: v for t, v in zip(T0.TS, digs(w, len(T0.TS))) if v} for w in S.cen[l][0]) for l in range(6) if max(T0.rad[l], T0.rad[6 + l]) < ONE * 1e-10}
    x = np.array([[complex(*(digs(w, len(T0.TS))[0] / ONE for w in S.cen[l][0])) for l in range(6)]]); why = 'other monomials'
    for prm in prms:
        K = ker(T0.cls, prm)
        if [tuple(t) for t in K.ts6] != [tuple(t) for t in T0.TS]: continue
        Z, r, _ = K.newton(x, np.array([c]), 12, 1e-14); z = list(Z[0]); best = None; why = 'no tube'
        for f in (1.3, 1.7, 4.):
            try: r = cell2(K, c, h, z, old, certout=True, facs=(f,), its=8)
            except Exception as e: why = 'cell %r' % (e,); continue
            if r['rc'] == 0: best = (r, f); break
        if best is None: continue
        r, f = best; e = r['cert']; cen = [[(int(e['cen_st'][q][0][0]), int(e['cen_st'][q][0][1]))] for q in range(6)]; wr, rin = [int(v) for v in e['radN']], [int(v) for v in e['rinN']]; D = need(T0, b, cen); sh = [(d + w) / max(1, a) for a, d, w in zip(T0.rad, D, wr)]
        if any(d + w > a for a, d, w in zip(T0.rad, D, wr)): j = max(range(12), key=lambda i: sh[i]); why = 'inclusion %.2g (unknown %d)' % (sh[j], j); continue
        R = copy.copy(T0); R.__dict__.pop('_F', None); R.box, R.cen, R.rad, R.wrad, R.cert, R.kit = b, cen, rin, wr, e, 'K%d' % prm[2]; R.meta = dict(prm=list(prm), fac=f, c=c, h=h, x=[[v.real, v.imag] for v in z], share=max(sh)); return R, None
    return None, why
def axis(T0, box):
    P0 = [(6, 3, 8, 6), (8, 3, 8, 6)]; K = next((ker(T0.cls, p) for p in P0 if [tuple(t) for t in ker(T0.cls, p).ts6] == [tuple(t) for t in T0.TS]), None)
    if K is None: return None
    w = [-9e9] * 3
    for i in range(3):
        if box[2 * i + 1] % 2: continue
        v = 0.
        for sg in (-1, 1):
            b = list(box); r = b[2 * i + 1] // 2; b[2 * i], b[2 * i + 1] = b[2 * i] + sg * r, r; b = grid(b); S = P.sub(T0, b); c, h = [b[2 * j] / ONE for j in range(3)], [b[2 * j + 1] / ONE for j in range(3)]; x = np.array([[complex(*(digs(q, len(T0.TS))[0] / ONE for q in S.cen[l][0])) for l in range(6)]])
            try: Z, r_, _ = K.newton(x, np.array([c]), 12, 1e-14); q = cell2(K, c, h, list(Z[0]), {}, facs=(1.3,), its=2); v = max(v, q.get('rho', 50.) + 1e3 * q.get('Amax', 1e3))
            except Exception: v = max(v, 9e8)
        w[i] = -v
    return w
if __name__ == '__main__':
    import ea_coll_v1 as EC, ea_cebx_v3 as X, time
    f, nm = sys.argv[1:3]; k = [int(v) for v in sys.argv[3].split(',')]
    for T in EC.tubes([f]):
        if nm != 'all' and T.name != nm: continue
        n = {}; t0 = time.time()
        for i in range(k[0]):
            for j in range(k[1]):
                for l in range(k[2]):
                    b = []
                    for a, (m, q) in enumerate(((i, k[0]), (j, k[1]), (l, k[2]))): b += [T.box[2 * a] - T.box[2 * a + 1] + (2 * m + 1) * T.box[2 * a + 1] // q, T.box[2 * a + 1] // q]
                    R, w = make(T, b)
                    if R is None: n[w] = n.get(w, 0) + 1; continue
                    s = ''.join('AB'[sd] if X.phase(R, sd) else '-' for sd in (0, 1)); key = 'rad %.0e share %.0e phase %s' % (max(R.rad) / ONE, R.meta['share'], s); n[key] = n.get(key, 0) + 1
        print(T.name, 'old rad %.1e' % (max(T.rad) / ONE), k, n, '%.1f s' % (time.time() - t0))
