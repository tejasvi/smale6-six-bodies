"""certificate.py: the certificate of a box with two zeros, out of the few numbers of data/boxes: certificate(record) -> dict with everything that box.py writes into the text.
A record: name, J (pivot of the pair form), chart (f or h), wall (0, 1, 2: form of the last test), digits (a, b, c: kit/digits.py), orders [DC, DY, LR, LM], box, start, fine.
box = [middle, half widths] (fractions), or [p0, A]: the parameters are p0 + A t with t in the cube [-1, 1]^3, A a 3 x 3 matrix (a slanted box along the fold).
start = the 22 unknowns of the doubled system; fine = true: the value is the zero at the middle as the first Newton steps left it, so these steps are not taken again."""
import os, sys
from fractions import Fraction
import numpy as np
np.seterr(all='ignore'); HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [HERE + '/kit', HERE + '/rows']
import digits, pk2fast_v2 as F
G, XT, KERNELS = F.G, F.XT, {}


class Box(F.Kernel):
    fine = False

    def zero(s, p, x, its=30):
        return (np.asarray(x, complex), 0.0) if s.fine else F.Kernel.zero(s, p, x, its)

    def nodes_slanted(s, p0, A, x0):
        p0, A = np.array(p0, float), np.array(A, float); Z = np.tile(x0, (27, 1))
        for t in (.5, 1.): Z, r, _ = s.newton(Z, p0 + (t * s.U27) @ A.T, 12, 1e-12)
        if not np.all(np.isfinite(Z)) or np.max(r) > 1e-6: return None
        return s.newton(s.Q @ (s.P27 @ Z), p0 + s.U @ A.T, 8, 1e-14)

    def slanted(s, p0, A, x0, facs=(1.3, 1.7), its=5):
        """as Kernel.cell for the box p0 + A t"""
        N = s.N; x0, r0 = s.zero(p0, x0); nd = s.nodes_slanted(p0, A, x0)
        if not r0 < 1e-9 or nd is None or not np.all(np.isfinite(nd[0])) or np.max(nd[1]) > 1e-6 * max(1., np.max(np.abs(nd[0]))): return None
        Z, _, J = nd; Ys = np.linalg.inv(J); sc = digits.product(s.PC, Z); sy = digits.product(s.PY, Ys.reshape(len(Z), N * N))
        cen = [G.dy_poly({m: sc[i, l] for i, m in enumerate(s.msC)}) for l in range(N)]; Yd = [[G.dy_poly({m: sy[i, a * N + j] for i, m in enumerate(s.msY)}) for j in range(N)] for a in range(N)]
        pdy = [G.dy_poly(dict([((0, 0, 0), complex(p0[b]))] + [(tuple(1 if i == k else 0 for i in range(3)), complex(A[b][k])) for k in range(3) if A[b][k] != 0])) for b in range(3)]; d = s.pack(cen, Yd, pdy); Aa = s.normA(d)
        if Aa is None: return None
        Af = np.array([a / 2.0 ** F.SD for a in Aa] * 2); best = None
        for f in facs:
            rad = 1.2 * f * Af + 1e-18
            for it in range(its):
                radN = [max(1, int(np.ceil(r * 2.0 ** F.SD)) + 1) for r in rad]; B = s.normB(d, radN)
                if B is None: break
                ok, w, rin = s.test(Aa, B, radN); Bf = np.array([b / 2.0 ** F.SD for b in B]).reshape(N, N); Bf = np.block([[Bf, Bf], [Bf, Bf]]); rho = float(np.max(np.abs(np.linalg.eigvals(Bf))))
                if best is None or w < best[0]: best = (w, ok, radN, rin)
                if ok or not rho < 1: break
                rad = f * np.linalg.solve(np.eye(2 * N) - Bf, Af)
            if best and best[1]: break
        if best is None or not best[1]: return None
        w, ok, radN, rin = best; st = lambda dp, ts: [XT.enc_stream(96, ts, dp[0]), XT.enc_stream(96, ts, dp[1])]
        return dict(rows=s.rows, N=N, DC=s.DC, DY=s.DY, LR=s.LR, LM=s.LM, radN=radN, rinN=rin, builder='XGSingleV1.buildProg1', params='ppoly', prog=s.prog, out=s.out, body=s.body, outB=s.outB, pcs=[[[list(t), int(c)] for t, c in sorted(pdy[b][0].items())] for b in range(3)],
                    par_st=[[] for _ in range(N)], lam_st=[], cen_st=[[st(cen[l], s.ts6)] for l in range(N)], Y_st=[[[st(Yd[a][j], s.tsY)] for j in range(N)] for a in range(N)], SDATA=F.SD, wd=96, WD=96)


def certificate(r):
    k = ('rows_%s_pair%d_v1.py' % (r['chart'], r['J']), *r['orders']); K = KERNELS.get(k) or KERNELS.setdefault(k, Box(HERE + '/rows/' + k[0], *r['orders'])); K.fine = r['fine']; X = np.array([complex(*a) for a in r['start']]); u, v = r['box']
    if isinstance(v[0], list): c = K.slanted(u, v, X)
    else: q = K.cell([float(Fraction(a)) for a in u], [float(Fraction(a)) for a in v], X, certout=True); c = q.get('cert') if q['rc'] == 0 else None
    if c is not None: c['al'] = r.get('al', 0)
    return c
