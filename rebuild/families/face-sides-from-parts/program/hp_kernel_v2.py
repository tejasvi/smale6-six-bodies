"""one of the programs behind write_sides.py; README.md says what they do"""
import os
import sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pk2fast_v2 as F
from pk2fast_v2 import G, XT, SD
import fixed_digits as DG
SF = 96

def _fx(v, S=SF):

    n, d = float(v).as_integer_ratio()
    e = d.bit_length() - 1
    if e <= S:
        return n << (S - e)
    return (n + (1 << (e - S - 1))) >> (e - S)

def run_fixed(prog, outB, env, S=SF):

    vr, vi = [], []
    for t in prog:
        op = t[0]
        if op == 'var':
            a, b = env[t[1]]
        elif op == 'cst':
            a, b = t[1] << S, t[2] << S
        elif op == 'cstD':
            a, b = (t[1] << S) >> t[3], (t[2] << S) >> t[3]
        elif op == 'add':
            a, b = vr[t[1]] + vr[t[2]], vi[t[1]] + vi[t[2]]
        elif op == 'sub':
            a, b = vr[t[1]] - vr[t[2]], vi[t[1]] - vi[t[2]]
        elif op == 'mul':
            xr, xi, yr, yi = vr[t[1]], vi[t[1]], vr[t[2]], vi[t[2]]
            a, b = (xr * yr - xi * yi) >> S, (xr * yi + xi * yr) >> S
        elif op == 'neg':
            a, b = -vr[t[1]], -vi[t[1]]
        elif op == 'kmul':
            xr, xi = vr[t[1]], vi[t[1]]
            a, b = t[2] * xr - t[3] * xi, t[2] * xi + t[3] * xr
        else:
            raise ValueError(t)
        vr.append(a)
        vi.append(b)
    return [(vr[o], vi[o]) for o in outB]

class KernelX(F.Kernel):
    REFINE = int(os.environ.get('HP_REFINE', '0'))

    def node_monos(s):

        if hasattr(s, '_NM'):
            return s._NM
        n = len(s.U)
        pw = [[None] * (s.DC + 1) for _ in range(3)]
        for c in range(3):
            col = [_fx(v) for v in s.U[:, c]]
            pw[c][0] = np.array([1 << SF] * n, dtype=object)
            pw[c][1] = np.array(col, dtype=object)
            for j in range(2, s.DC + 1):
                pw[c][j] = (pw[c][j - 1] * pw[c][1]) >> SF
        s._NM = [((pw[0][m[0]] * pw[1][m[1]]) >> SF) * pw[2][m[2]] >> SF for m in s.msC]
        s._UF = [np.array([_fx(v) for v in s.U[:, c]], dtype=object) for c in range(3)]
        return s._NM

    def resid_fixed(s, cen_i, p0, H):

        NM = s.node_monos()
        N = s.N
        env = []
        for l in range(N):
            ar = sum(cen_i[l][i][0] * NM[i] for i in range(len(s.msC)) if cen_i[l][i][0]) >> 64
            ai = sum(cen_i[l][i][1] * NM[i] for i in range(len(s.msC)) if cen_i[l][i][1]) >> 64
            env.append((ar, ai))
        for b in range(3):
            p0i, Hi = int(round(p0[b] * 2 ** 64)), int(round(H[b] * 2 ** 64))
            env.append(((p0i << (SF - 64)) + ((Hi * s._UF[b]) >> 64), 0))
        out = run_fixed(s.cprog, s.outB, env)
        R = np.zeros((len(s.U), N), complex)
        for l, (a, b) in enumerate(out):
            R[:, l] = np.array([x / (1 << SF) for x in np.broadcast_to(a, (len(s.U),))]) + 1j * np.array([x / (1 << SF) for x in np.broadcast_to(b, (len(s.U),))])
        return R

    def cell(s, p0, H, x0, facs=(1.3, 1.7), certout=False, its=5, box_int=None):
        N = s.N; x0, r0 = s.zero(p0, x0)
        if not r0 < 1e-9: return dict(rc=2, worst=np.inf, why='centre')
        nd = s.nodes(p0, H, x0)
        if nd is None or not np.all(np.isfinite(nd[0])) or np.max(nd[1]) > 1e-6 * max(1., np.max(np.abs(nd[0]))): return dict(rc=2, worst=np.inf, why='nodes', x0=x0)
        Z, _, J = nd; Ys = DG.inverse(J); sc = DG.product(s.PC, Z); sy = DG.product(s.PY, Ys.reshape(len(Z), N * N)); cen = [G.dy_poly({m: sc[i, l] for i, m in enumerate(s.msC)}) for l in range(N)]; Yd = [[G.dy_poly({m: sy[i, a * N + j] for i, m in enumerate(s.msY)}) for j in range(N)] for a in range(N)]
        cen_i = [[(cen[l][0].get(m, 0), cen[l][1].get(m, 0)) for m in s.msC] for l in range(N)]
        for _ in range(s.REFINE):
            R = s.resid_fixed(cen_i, p0, H)
            dZ = -np.einsum('kij,kj->ki', Ys, R)
            dsc = DG.product(s.PC, dZ)
            cen_i = [[(a + int(round(dsc[i, l].real * 2 ** 64)), b + int(round(dsc[i, l].imag * 2 ** 64))) for i, (a, b) in enumerate(cen_i[l])] for l in range(N)]
        cen = [({m: a for m, (a, b) in zip(s.msC, cen_i[l]) if a}, {m: b for m, (a, b) in zip(s.msC, cen_i[l]) if b}, {}) for l in range(N)]
        fit = float(np.max(np.abs(Z - np.linalg.pinv(s.PC) @ sc))) if False else 0.
        if box_int is not None:
            pdy = [({(0, 0, 0): int(box_int[2 * b]), tuple(1 if i == b else 0 for i in range(3)): int(box_int[2 * b + 1])}, {}, {}) for b in range(3)]
        else:
            pdy = [G.dy_poly({(0, 0, 0): complex(p0[b]), tuple(1 if i == b else 0 for i in range(3)): complex(H[b])}) for b in range(3)]
        d = s.pack(cen, Yd, pdy); A = s.normA(d)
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
                rad = f * DG.solve_real(np.eye(2 * N) - Bf, Af)
            if best and best[1]: break
        if best is None: return dict(rc=4, worst=np.inf, why='range B', x0=x0, Amax=float(np.max(Af)))
        w, ok, radN, rin, rho = best; r = dict(rc=0 if ok else 3, worst=w, x0=x0, Amax=float(np.max(Af)), rho=rho, tr=tr, sc=sc, d=d, radN=radN)
        if ok and certout:
            st = lambda dp, ts: [XT.enc_stream(96, ts, dp[0]), XT.enc_stream(96, ts, dp[1])]
            r['cert'] = dict(rows=s.rows, point='', N=N, p0=[float(a) for a in p0], H=[float(a) for a in H], DC=s.DC, DY=s.DY, radN=radN, row_ok=True, worst=w, float_rho=rho, float_rmax=0., rinN=rin, RADMUL=1.0, engine='mixtm5', builder='XGSingleV1.buildProg1', params='ppoly', gen='pk2fast_v2', prog=s.prog, out=s.out, body=s.body, outB=s.outB,
                             pcs=[[[list(t), int(c)] for t, c in sorted(pdy[b][0].items())] for b in range(3)], par_st=[[] for _ in range(N)], lam_st=[], cen_st=[[st(cen[l], s.ts6)] for l in range(N)], Y_st=[[[st(Yd[a][j], s.tsY)] for j in range(N)] for a in range(N)], LR=s.LR, LM=s.LM, SDATA=SD, wd=96, WD=96)
        return r
