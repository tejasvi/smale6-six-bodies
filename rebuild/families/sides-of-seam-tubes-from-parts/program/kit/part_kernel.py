"""the kernel for one part of a tube: the box of the part is given in whole numbers (units 2^-64), and the fitted centres get one correction, whose residual is worked out in exact arithmetic"""
import numpy as np
import pk2fast_v3 as F, digits
from pk2fast_v3 import G, XT, SD
SF = 96


def fx(v):
    """v 2^SF, rounded"""
    n, d = float(v).as_integer_ratio(); e = d.bit_length() - 1
    return n << (SF - e) if e <= SF else (n + (1 << (e - SF - 1))) >> (e - SF)


def run_fixed(prog, out, env):
    """the rows of a chart in whole numbers at scale 2^SF, real and imaginary parts apart"""
    vr, vi = [], []
    for t in prog:
        o = t[0]
        if o == 'var': a, b = env[t[1]]
        elif o == 'cst': a, b = t[1] << SF, t[2] << SF
        elif o == 'cstD': a, b = (t[1] << SF) >> t[3], (t[2] << SF) >> t[3]
        elif o == 'add': a, b = vr[t[1]] + vr[t[2]], vi[t[1]] + vi[t[2]]
        elif o == 'sub': a, b = vr[t[1]] - vr[t[2]], vi[t[1]] - vi[t[2]]
        elif o == 'mul': xr, xi, yr, yi = vr[t[1]], vi[t[1]], vr[t[2]], vi[t[2]]; a, b = (xr * yr - xi * yi) >> SF, (xr * yi + xi * yr) >> SF
        elif o == 'neg': a, b = -vr[t[1]], -vi[t[1]]
        elif o == 'kmul': xr, xi = vr[t[1]], vi[t[1]]; a, b = t[2] * xr - t[3] * xi, t[2] * xi + t[3] * xr
        else: raise ValueError(t)
        vr.append(a); vi.append(b)
    return [(vr[k], vi[k]) for k in out]


def times(A, x):
    """A x for many complex matrices A (count x n x n) and vectors x at once, one real product and one sum after the other, so that no processor fuses two of them"""
    re, im = np.zeros(A.shape[:2]), np.zeros(A.shape[:2])
    for j in range(A.shape[2]): a, b, c, d = A[:, :, j].real, A[:, :, j].imag, x[:, j, None].real, x[:, j, None].imag; re = re + (a * c - b * d); im = im + (a * d + b * c)
    y = np.empty(A.shape[:2], complex); y.real, y.imag = re, im; return y


class PartKernel(F.Kernel):
    def residual(s, cen, p0, H):
        """the rows at the nodes for whole-number centres cen[l][i] = (re, im) at scale 2^64, as complex doubles"""
        if not hasattr(s, 'NM'):
            pw = []
            for c in range(3):
                x = np.array([fx(v) for v in s.U[:, c]], dtype=object); P = [np.array([1 << SF] * len(s.U), dtype=object), x]
                for j in range(2, s.DC + 1): P.append((P[j - 1] * x) >> SF)
                pw.append(P)
            s.NM = [((pw[0][m[0]] * pw[1][m[1]]) >> SF) * pw[2][m[2]] >> SF for m in s.msC]; s.UF = [np.array([fx(v) for v in s.U[:, c]], dtype=object) for c in range(3)]
        env = [tuple(sum(cen[l][i][q] * s.NM[i] for i in range(len(s.msC)) if cen[l][i][q]) >> 64 for q in (0, 1)) for l in range(s.N)]
        for b in range(3): env.append(((int(round(p0[b] * 2 ** 64)) << (SF - 64)) + ((int(round(H[b] * 2 ** 64)) * s.UF[b]) >> 64), 0))
        R = np.zeros((len(s.U), s.N), complex)
        for l, v in enumerate(run_fixed(s.cprog, s.outB, env)):
            a, b = (np.array([x / (1 << SF) for x in np.broadcast_to(w, (len(s.U),))]) for w in v); R[:, l] = a + 1j * b
        return R

    def powers(s, q, top, off=None):
        """q, q^2, .., q^top for the values q of one parameter at the nodes, correctly rounded; off = a string with one sign for every power from the third on and every value: + and - are one unit in the last place more or less
        (the library that computed them first was that much off)"""
        v, at = np.unique(q, return_inverse=True); P = [np.ones(len(q)), q, q * q]
        for e in range(3, top + 1):
            n = np.array([a ** e / b ** e for a, b in (float(x).as_integer_ratio() for x in v)]); g = off[(e - 3) * len(v):(e - 2) * len(v)] if off else ''
            if g.strip('.'): n = (n.view(np.int64) + np.array(['-.+'.index(c) - 1 for c in g])).view(float)
            P.append(n[at.reshape(-1)])
        return P

    def from_tube(s, p0, H, tube, off):
        """the solution at the nodes of the box, every node started from the centres of the finished tube; None where it leaves the tube"""
        P = np.array(p0, float) + np.array(H, float) * s.U; U = 2. ** 64; b = tube['box']; q = (P - np.array([b[0], b[2], b[4]], float) / U) / (np.array([b[1], b[3], b[5]], float) / U)
        Z = np.zeros((len(q), s.N), complex); top = max(max(t) for t in tube['ts']); pw = [s.powers(q[:, c], top, off and off[c]) for c in range(3)]
        for i, t in enumerate(tube['ts']): w = pw[0][t[0]] * pw[1][t[1]] * pw[2][t[2]]; Z.real += np.array([v[0][i] / U for v in tube['cen']]) * w[:, None]; Z.imag += np.array([v[1][i] / U for v in tube['cen']]) * w[:, None]
        Z1, r, J = s.newton(Z, P, 12, 1e-14); far = np.array([1.5 * np.hypot(tube['rad'][j], tube['rad'][6 + j]) / U + 1e-12 for j in range(6)])
        return (Z1, r, J) if np.all(np.isfinite(Z1)) and np.max(r) <= 1e-6 * max(1., np.max(np.abs(Z1))) and np.all(np.abs(Z1 - Z) <= far) else None

    def follow(s, p0, H, x0, steps):
        """the solution at the nodes of the box, reached from the middle in 2 or 8 steps"""
        p0, H = np.array(p0, float), np.array(H, float); Z = np.tile(x0, (27, 1))
        for i in range(1, steps + 1): Z, r, _ = s.newton(Z, p0 + H * (i / steps) * s.U27, 12 if steps == 2 else 20, 1e-12)
        if not np.all(np.isfinite(Z)) or np.max(r) > 1e-6: return None
        return s.newton(s.Q @ (s.P27 @ Z), p0 + H * s.U, 8, 1e-14)

    def part(s, box, x0, refine=1, steps=2, tube=None, off=None, facs=(1.3, 1.7, 1.15, 2.2), its=8):
        """the certificate on the box (c0, h0, c1, h1, c2, h2), or None; refine = the number of corrections in exact arithmetic (0 or 1); steps = the number of steps from the middle to the edge (2 or 8), or 0: from the finished tube"""
        N = s.N; U = 2. ** 64; p0, H = [box[2 * b] / U for b in range(3)], [box[2 * b + 1] / U for b in range(3)]; x0, r0 = s.zero(p0, x0)
        if not r0 < 1e-9: return None
        nd = s.follow(p0, H, x0, steps) if steps else s.from_tube(p0, H, tube, off) or s.follow(p0, H, x0, 8)
        if nd is None or not np.all(np.isfinite(nd[0])) or np.max(nd[1]) > 1e-6 * max(1., np.max(np.abs(nd[0]))): return None
        Z, _, J = nd; Ys = digits.inverse(J); sc = s.PC @ Z; sy = s.PY @ Ys.reshape(len(Z), N * N); mono = lambda c, ms: G.dy_poly({m: c[i] for i, m in enumerate(ms)})
        cen = [mono(sc[:, l], s.msC) for l in range(N)]; Yd = [[mono(sy[:, a * N + j], s.msY) for j in range(N)] for a in range(N)]
        ci = [[(cen[l][0].get(m, 0), cen[l][1].get(m, 0)) for m in s.msC] for l in range(N)]
        for _ in range(refine):
            d = s.PC @ -times(Ys, s.residual(ci, p0, H))
            ci = [[(a + int(round(d[i, l].real * U)), b + int(round(d[i, l].imag * U))) for i, (a, b) in enumerate(ci[l])] for l in range(N)]
        cen = [({m: a for m, (a, b) in zip(s.msC, ci[l]) if a}, {m: b for m, (a, b) in zip(s.msC, ci[l]) if b}, {}) for l in range(N)]
        pdy = [({(0, 0, 0): box[2 * b], tuple(int(i == b) for i in range(3)): box[2 * b + 1]}, {}, {}) for b in range(3)]; d = s.pack(cen, Yd, pdy); A = s.normA(d)
        if A is None: return None
        Af = np.array([a / 2.0 ** SD for a in A] * 2); best = None
        for f in facs:
            rad = 1.2 * f * Af + 1e-18
            for _ in range(its):
                radN = [max(1, int(np.ceil(r * 2.0 ** SD)) + 1) for r in rad]; B = s.normB(d, radN)
                if B is None: break
                ok, w, rin = s.test(A, B, radN); Bf = np.array([b / 2.0 ** SD for b in B]).reshape(N, N); Bf = np.block([[Bf, Bf], [Bf, Bf]])
                if best is None or w < best[0]: best = (w, ok, radN, rin)
                if ok or not np.max(np.abs(np.linalg.eigvals(Bf))) < 1: break
                rad = f * digits.solve_real(np.eye(2 * N) - Bf, Af)
            if best and best[1]: break
        if best is None or not best[1]: return None
        st = lambda dp, ts: [XT.enc_stream(96, ts, dp[0]), XT.enc_stream(96, ts, dp[1])]
        return dict(rows=s.rows, point='', N=N, p0=p0, H=H, DC=s.DC, DY=s.DY, radN=best[2], row_ok=True, worst=best[0], float_rho=0., float_rmax=0., rinN=best[3], RADMUL=1.0, engine='mixtm5', builder='XGSingleV1.buildProg1', params='ppoly', gen='pk2fast_v2',
                    prog=s.prog, out=s.out, body=s.body, outB=s.outB, pcs=[[[list(t), int(c)] for t, c in sorted(pdy[b][0].items())] for b in range(3)], par_st=[[] for _ in range(N)], lam_st=[], cen_st=[[st(cen[l], s.ts6)] for l in range(N)],
                    Y_st=[[[st(Yd[a][j], s.tsY)] for j in range(N)] for a in range(N)], LR=s.LR, LM=s.LM, SDATA=SD, wd=96, WD=96)
