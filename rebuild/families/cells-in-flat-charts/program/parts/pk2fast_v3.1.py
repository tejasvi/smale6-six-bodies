#!/usr/bin/env python3
"""= v1 with a free centre degree DC (the Lean theorem takes any monomial list as ts6)): in-process version of pk2_gen1_v3 (single-zero PK2 cells, same certificate format and same exact test) with the exact row test in C (pk2k_v3.so, same integers as the twin; a value outside
its range -> the Python twin).  Differences: (1) no truncation-blind first radii: the residual row norms A do not depend on the radii, so they are computed first; (2) radii loop with several growth factors, cheap in C; (3) node zeros
from a quadratic predictor instead of 4 continuation steps (a node on another sheet makes the fit bad and the exact test fail).
use: K = Kernel(ROWS.py, DC=6, DY=3, LR=8, LM=6); r = K.cell(p0, H, x0) -> dict(rc, worst, A, x0, cert or None)"""
import ctypes, json, os, sys, time
import numpy as np
sys.set_int_max_str_digits(0)
HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path: sys.path.insert(0, HERE)
import pk2_exact_v1 as X, pk2_xg_twin_v2 as XT, pk2_mixtm5_twin_v1 as MT, pk2_gen_v7 as G, pk2_gen1_v3 as P1
OPC = dict(var=0, cst=1, add=2, sub=3, mul=4, neg=5, kmul=6, pow=7, cstD=8); SD = 64
lib = ctypes.CDLL(HERE + '/pk2k_v3.so'); lib.pk2_mem.restype = ctypes.c_void_p; lib.pk2_mem.argtypes = [ctypes.c_size_t]; CAP = 1 << 30; MEM = lib.pk2_mem(CAP)
i32 = lambda a: (ctypes.c_int * len(a))(*a); i64 = lambda a: (ctypes.c_int64 * len(a))(*a); b16 = lambda v: b''.join([int(a).to_bytes(16, 'little', signed=True) for a in v])
frb = lambda b, n: [int.from_bytes(b.raw[16 * i:16 * i + 16], 'little') for i in range(n)]


def beval(ins, env, k, nu):
    """batch values and gradients; None = zero gradient"""
    v, g = [], []
    for t in ins:
        op = t[0]
        if op == 'var':
            a = env[t[1]]; d = None
            if k <= t[1] < k + nu: d = np.zeros((nu, a.shape[0]), complex); d[t[1] - k] = 1
        elif op == 'cst': a = complex(t[1], t[2]); d = None
        elif op == 'cstD': a = complex(t[1], t[2]) / 2.0 ** t[3]; d = None
        elif op in ('add', 'sub'):
            x, y, gx, gy = v[t[1]], v[t[2]], g[t[1]], g[t[2]]
            if op == 'add': a = x + y; d = gy if gx is None else gx if gy is None else gx + gy
            else: a = x - y; d = (None if gy is None else -gy) if gx is None else gx if gy is None else gx - gy
        elif op == 'mul':
            x, y, gx, gy = v[t[1]], v[t[2]], g[t[1]], g[t[2]]; a = x * y; d = (None if gy is None else x * gy) if gx is None else gx * y if gy is None else gx * y + x * gy
        elif op == 'neg': a = -v[t[1]]; d = None if g[t[1]] is None else -g[t[1]]
        elif op == 'kmul': c = complex(t[2], t[3]); a = c * v[t[1]]; d = None if g[t[1]] is None else c * g[t[1]]
        else: raise ValueError(t)
        v.append(a); g.append(d)
    return v, g


class Kernel:
    def __init__(s, rows, DC=6, DY=3, LR=8, LM=6, nn=None):
        s.rows, s.DC, s.DY, s.LR, s.LM = os.path.abspath(rows), DC, DY, LR, LM; s.RM = G.load_rows(rows); s.N = N = s.RM.NX; s.body, s.outB = G.chart_body(s.RM, N); s.prog, s.out = P1.buildProg1(N, s.body), P1.buildOut1(N, s.outB); s.cprog = P1.varsP(N + 3) + s.body
        P = s.prog; assert all(t[0] in OPC for t in P); a, b, kr, ki = [], [], [], []
        for t in P:
            o = t[0]; q = (t[1], 0, 0, 0) if o in ('var', 'neg') else (0, 0, t[1], t[2]) if o == 'cst' else (t[3], 0, t[1], t[2]) if o == 'cstD' else (t[1], 0, t[2], t[3]) if o == 'kmul' else (t[1], t[2], 0, 0); a.append(q[0]); b.append(q[1]); kr.append(q[2]); ki.append(q[3])
        s.cop, s.ca, s.cb, s.ckr, s.cki, s.cout, s.np = i32([OPC[t[0]] for t in P]), i32(a), i32(b), i64(kr), i64(ki), i32(s.out), len(P)
        nn = nn or DC + 3; gs = np.cos(np.pi * (np.arange(nn) + .5) / nn); s.U = np.array([[u, v, w] for u in gs for v in gs for w in gs]); s.msC, s.msY, s.ts6, s.tsY = G.monos3(DC), G.monos3(DY), MT.monos(DC), MT.monos(DY); assert DC <= LR and DY <= LM; mon = lambda ms: np.array([[np.prod(nd ** np.array(m)) for m in ms] for nd in s.U])
        s.PC, s.PY = np.linalg.pinv(mon(s.msC)), np.linalg.pinv(mon(s.msY)); s.nn = nn; s.U27 = np.array([[u, v, w] for u in (-.9, 0, .9) for v in (-.9, 0, .9) for w in (-.9, 0, .9)]); q = G.monos3(2); s.P27 = np.linalg.pinv(np.array([[np.prod(nd ** np.array(m)) for m in q] for nd in s.U27])); s.Q = np.array([[np.prod(nd ** np.array(m)) for m in q] for nd in s.U]); s.calls = [0, 0]

    def FJ(s, Xb, Pm):
        v, g = beval(s.cprog, [Xb[:, j] for j in range(s.N)] + [Pm[:, b].astype(complex) for b in range(3)], 0, s.N); B = Xb.shape[0]; z = np.zeros((s.N, B), complex)
        return np.stack([np.broadcast_to(v[o], (B,)) for o in s.outB], 1), np.stack([(z if g[o] is None else g[o]) for o in s.outB], 0).transpose(2, 0, 1)

    def newton(s, Xb, Pm, its=30, tol=1e-15):
        Xb = Xb.copy()
        for _ in range(its):
            f, J = s.FJ(Xb, Pm); d = np.linalg.solve(J, f[..., None])[..., 0]; Xb = Xb - d
            if np.all(np.max(np.abs(d), 1) <= tol * np.maximum(1., np.max(np.abs(Xb), 1))): break
            if not np.all(np.isfinite(Xb)): break
        f, J = s.FJ(Xb, Pm); return Xb, np.max(np.abs(f), 1), J

    def zero(s, p, x, its=30):
        x, r, _ = s.newton(np.asarray(x, complex)[None], np.array([p], float), its); return x[0], float(r[0])

    def nodes(s, p0, H, x0):
        p0, H = np.array(p0, float), np.array(H, float); Z = np.tile(x0, (27, 1))
        for t in (.5, 1.): Z, r, _ = s.newton(Z, p0 + H * t * s.U27, 12, 1e-12)
        if not np.all(np.isfinite(Z)) or np.max(r) > 1e-6: return None
        return s.newton(s.Q @ (s.P27 @ Z), p0 + H * s.U, 8, 1e-14)

    def pack(s, cen, Yd, pdy):
        N = s.N; n6 = len(s.ts6); has = [1] * 3 + [0] * N + [1] * N; ec = []
        for b in range(3): ec += [pdy[b][0].get(t, 0) for t in s.ts6] + [0] * n6
        ec += [0] * (2 * n6 * N)
        for l in range(N): ec += [cen[l][0].get(t, 0) for t in s.ts6] + [cen[l][1].get(t, 0) for t in s.ts6]
        y = []
        for a in range(N):
            for j in range(N): y += [Yd[a][j][0].get(t, 0) for t in s.tsY] + [Yd[a][j][1].get(t, 0) for t in s.tsY]
        return i32(has), b16(ec), b16(y)

    def normA(s, d):
        o = ctypes.create_string_buffer(16 * s.N); rc = lib.pk2_A(s.LR, s.N, s.np, s.cop, s.ca, s.cb, s.ckr, s.cki, s.cout, d[0], d[1], s.DC, d[2], s.DY, ctypes.c_void_p(MEM), ctypes.c_size_t(CAP), o); s.calls[0] += 1; return frb(o, s.N) if rc == 0 else None

    def normB(s, d, radN):
        o = ctypes.create_string_buffer(16 * s.N * s.N); rad = b16([radN[l] + radN[s.N + l] for l in range(s.N)]); rc = lib.pk2_B(s.LM, s.N, s.np, s.cop, s.ca, s.cb, s.ckr, s.cki, s.cout, d[0], d[1], s.DC, d[2], s.DY, rad, ctypes.c_void_p(MEM), ctypes.c_size_t(CAP), o); s.calls[1] += 1; return frb(o, s.N * s.N) if rc == 0 else None

    def test(s, A, B, radN):
        N = s.N; w = 0.; ok = all(r > 0 for r in radN); rin = []
        for a in range(2 * N):
            lhs = (A[a % N] << SD) + sum(B[(a % N) * N + b % N] * radN[b] for b in range(2 * N)); rhs = radN[a] << SD; ok &= lhs < rhs; w = max(w, lhs / rhs if rhs else 9e9); rin.append(-(-lhs >> SD))
        return ok, w, rin

    def cell(s, p0, H, x0, facs=(1.3, 1.7), certout=False, its=5):
        N = s.N; x0, r0 = s.zero(p0, x0)
        if not r0 < 1e-9: return dict(rc=2, worst=np.inf, why='centre')
        nd = s.nodes(p0, H, x0)
        if nd is None or not np.all(np.isfinite(nd[0])) or np.max(nd[1]) > 1e-6 * max(1., np.max(np.abs(nd[0]))): return dict(rc=2, worst=np.inf, why='nodes', x0=x0)
        # the fields of a certificate hold numbers below 2^31; a slightly larger inverse is scaled down (the test stays exact)
        Z, _, J = nd; Ys = np.linalg.inv(J); ym = max(float(np.max(np.abs(Ys.real))), float(np.max(np.abs(Ys.imag)))); Ys = Ys * (.96 * 2. ** 31 / ym) if .96 * 2. ** 31 < ym < 1.4 * 2. ** 31 else Ys; sc = s.PC @ Z; sy = s.PY @ Ys.reshape(len(Z), N * N); cen = [G.dy_poly({m: sc[i, l] for i, m in enumerate(s.msC)}) for l in range(N)]; Yd = [[G.dy_poly({m: sy[i, a * N + j] for i, m in enumerate(s.msY)}) for j in range(N)] for a in range(N)]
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
                rad = f * np.linalg.solve(np.eye(2 * N) - Bf, Af)
            if best and best[1]: break
        if best is None: return dict(rc=4, worst=np.inf, why='range B', x0=x0, Amax=float(np.max(Af)))
        w, ok, radN, rin, rho = best; r = dict(rc=0 if ok else 3, worst=w, x0=x0, Amax=float(np.max(Af)), rho=rho, tr=tr, sc=sc, d=d, radN=radN)
        if ok and certout:
            st = lambda dp, ts: [XT.enc_stream(96, ts, dp[0]), XT.enc_stream(96, ts, dp[1])]
            r['cert'] = dict(rows=s.rows, point='', N=N, p0=[float(a) for a in p0], H=[float(a) for a in H], DC=s.DC, DY=s.DY, radN=radN, row_ok=True, worst=w, float_rho=rho, float_rmax=0., rinN=rin, RADMUL=1.0, engine='mixtm5', builder='XGSingleV1.buildProg1', params='ppoly', gen='pk2fast_v2', prog=s.prog, out=s.out, body=s.body, outB=s.outB,
                             pcs=[[[list(t), int(c)] for t, c in sorted(pdy[b][0].items())] for b in range(3)], par_st=[[] for _ in range(N)], lam_st=[], cen_st=[[st(cen[l], s.ts6)] for l in range(N)], Y_st=[[[st(Yd[a][j], s.tsY)] for j in range(N)] for a in range(N)], LR=s.LR, LM=s.LM, SDATA=SD, wd=96, WD=96)
        return r


def twin(cert):
    """the old exact twin on a certificate: (A, B, ok, worst)"""
    N, KR, KM = cert['N'], MT.mk_kit(cert['LR'], 64, 192), MT.mk_kit(cert['LM'], 64, 192); IR, IM = XT.MixI(KR), XT.MixI(KM); ts6, tsY = MT.monos(cert['DC']), MT.monos(cert['DY']); pcs = [[(tuple(t), c) for t, c in cs] for cs in cert['pcs']]; prog = [tuple(t) for t in cert['prog']]
    parR = [XT.gparX(KR, cs) for cs in pcs] + [XT.gdataX(KR, 96, ts6, st) for st in cert['par_st']]; parM = [XT.gparXM(KR, KM, cs) for cs in pcs] + [XT.gdataXM(KR, KM, 96, ts6, st) for st in cert['par_st']]; cR = [XT.gdataX(KR, 96, ts6, c) for c in cert['cen_st']]; cM = [XT.gdataXM(KR, KM, 96, ts6, c) for c in cert['cen_st']]
    YR = [[XT.gdataX(KR, 96, tsY, e) for e in row] for row in cert['Y_st']]; YM = [[XT.gdataXM(KR, KM, 96, tsY, e) for e in row] for row in cert['Y_st']]; OR, OM = XT.XOpsG(IR, 10), XT.XOpsG(IM, 6); Fx = X.resOuts(OR, parR + cR, prog, cert['out']); radN = cert['radN']
    Sm = X.slopeOuts(OM, N + 3, N, parM + [XT.gwiden(cM[l], radN[l] + radN[N + l]) for l in range(N)], prog, cert['out']); dg = {}; ok = XT.row_testG(IR, 10, IM, 6, N, YR, Fx, YM, Sm, radN, dg); return dg['A'][:N], [dg['B'][(a, b)] for a in range(N) for b in range(N)], ok, dg['worst']


if __name__ == '__main__':  # self test: ROWS.py CELLS_q.jsonl NMAX: old certificates replayed (A, B compared with the twin), then new certificates for the same boxes checked by the twin
    rows, cells, nm = sys.argv[1], sys.argv[2], int(sys.argv[3]); K = Kernel(rows); t0 = time.time(); bad = 0
    for l in list(open(cells))[:nm]:
        c = json.loads(l); h = c['h'] if isinstance(c['h'], list) else [c['h']] * 3; q = json.load(open(c['cert'] if os.path.exists(c['cert']) else os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(cells))), c['cert']))); pt = json.load(open(os.path.join(os.path.dirname(os.path.dirname(q['point'])), 'pts', os.path.basename(q['point']))))
        n6 = len(K.ts6); dec = lambda s, ts: [(-(f >> 1) if f & 1 else f >> 1) for f in [(s >> (96 * i)) & ((1 << 96) - 1) for i in range(len(ts))]]; ec = []
        for b in range(3): m = {tuple(t): v for t, v in q['pcs'][b]}; ec += [m.get(t, 0) for t in K.ts6] + [0] * n6
        ec += [0] * (2 * n6 * K.N)
        for l_ in range(K.N): ec += dec(q['cen_st'][l_][0][0], K.ts6) + dec(q['cen_st'][l_][0][1], K.ts6)
        y = []; [y.extend(dec(q['Y_st'][a][j][0][0], K.tsY) + dec(q['Y_st'][a][j][0][1], K.tsY)) for a in range(K.N) for j in range(K.N)]; d = (i32([1] * 3 + [0] * K.N + [1] * K.N), b16(ec), b16(y))
        t1 = time.time(); A = K.normA(d); t2 = time.time(); B = K.normB(d, q['radN']); t3 = time.time(); At, Bt, okt, wt = twin(q); t4 = time.time(); same = A == At and B == Bt; ok, w, rin = K.test(A, B, q['radN']); bad += not same or ok != okt or rin != q['rinN']
        r = K.cell(q['p0'], h, [complex(u, v) for u, v in pt['xE']], certout=True); t5 = time.time(); r2 = twin(json.loads(json.dumps(r['cert']))) if r['rc'] == 0 else (0, 0, None, 0); bad += r['rc'] == 0 and not r2[2]
        print('old cert: A equal %s, B equal %s, inner radii equal %s, worst %.4f / %.4f; C %.3f + %.3f s, twin %.1f s | new: rc %d worst %.4f tr %s %.3f s, twin says %s %.4f' % (A == At, B == Bt, rin == q['rinN'], w, wt, t2 - t1, t3 - t2, t4 - t3, r['rc'], r['worst'], r.get('tr'), t5 - t4, r2[2], r2[3]), flush=True)
    print('END bad', bad, 'secs %.1f' % (time.time() - t0))
