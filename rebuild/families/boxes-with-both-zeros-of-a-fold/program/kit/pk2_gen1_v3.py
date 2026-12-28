#!/usr/bin/env python3
"""pk2_gen1_v3.py (= pk2_gen1_v2 + INNER RADII rinN (Lean PK2.XGLocS1.chart_loc1 / rowRinTestG) and an
optional radius multiplier PK2_RADMUL (e.g. 3: box radii ~3x the passing radii, re-checked exactly; junction margin)).
v2 header: pk2_gen1_v2.py (): SINGLE-ZERO cell certificate generator + exact twin (Lean PK2.XGSingleV1.chart_tube1).
Same certificate format, Lean statement and CLI as pk2_gen1_v1.py.  What changed: the float stage is VECTORIZED.  All node zeros
(continuation + Newton) and the float contraction sample are now computed together, on the traced chart body (the program the
Lean check sees), with numpy batch arithmetic (values + forward gradients).  v1 spent ~245 s per ESC cell here; v2 needs seconds.
One parametric Krawczyk covers a whole parameter cell (all N unknowns, no kernel coordinate, no exclusion).
Cell: p_b = c_b + h_b u_b (u in [-1, 1]^3), c = the point's parameters, h = half-widths (explicit polynomial parameters `pcs`).
usage: pk2_gen1_v3.py ROWS.py POINT.json H0 H1 H2 OUT_JSON   env PK2_DC (6) PK2_DY (2) PK2_RADF (2.0) PK2_LR (6) PK2_LM (2)
       PK2_NS (512 float contraction samples), PK2_WD (96)
exit codes: 0 pass; 1 float contraction fails; 2 node solve failed; 3 exact row test failed"""
import json
import os
import sys
import time
import numpy as np

sys.dont_write_bytecode = True
sys.set_int_max_str_digits(0)
sys.path.insert(0, __file__.rsplit('/', 1)[0] if '/' in __file__ else '.')
import pk2_exact_v1 as X  # noqa: E402
import pk2_xg_twin_v2 as XT  # noqa: E402
import pk2_mixtm5_twin_v1 as MT  # noqa: E402
import pk2_gen_v7 as G  # noqa: E402

SDATA = 64
T0 = time.time()


def log(*a):
    print('%7.1f' % (time.time() - T0), *a, flush=True)


def varsP(n):
    return [('var', i) for i in range(n)]


def buildProg1(N, body):
    """mirror of PK2.XGSingleV1.buildProg1"""
    inp = lambda a: 2 * N + 3 + a if a < N else a - N  # noqa: E731
    return (varsP(2 * N + 3) + [('add', 3 + j, N + 3 + j) for j in range(N)]
            + [G.relocIns(N + 3, 3 * N + 3, inp, t) for t in body])


def buildOut1(N, outB):
    inp = lambda a: 2 * N + 3 + a if a < N else a - N  # noqa: E731
    return [G.rmap(N + 3, 3 * N + 3, inp, outB[i]) for i in range(N)]


def eval_batch(ins, env, nu, k, B):
    """batch twin of pk2_gen_v7.eval_prog(jac=True): env = list of (B,) complex arrays; values (B,), gradients (B, nu) w.r.t. the
    inputs k .. k + nu - 1"""
    regs, grads = [], []
    zg = np.zeros((B, nu), dtype=complex)
    for t in ins:
        op = t[0]
        if op == 'var':
            v = np.broadcast_to(np.asarray(env[t[1]], dtype=complex), (B,))
            if k <= t[1] < k + nu:
                g = np.zeros((B, nu), dtype=complex)
                g[:, t[1] - k] = 1.0
            else:
                g = zg
        elif op == 'cst':
            v = np.full(B, complex(t[1], t[2]))
            g = zg
        elif op == 'cstD':
            v = np.full(B, complex(t[1], t[2]) / 2.0 ** t[3])
            g = zg
        elif op == 'add':
            v = regs[t[1]] + regs[t[2]]
            g = grads[t[1]] + grads[t[2]]
        elif op == 'sub':
            v = regs[t[1]] - regs[t[2]]
            g = grads[t[1]] - grads[t[2]]
        elif op == 'mul':
            a, b = regs[t[1]], regs[t[2]]
            v = a * b
            g = grads[t[1]] * b[:, None] + a[:, None] * grads[t[2]]
        elif op == 'neg':
            v = -regs[t[1]]
            g = -grads[t[1]]
        elif op == 'kmul':
            c = complex(t[2], t[3])
            v = c * regs[t[1]]
            g = c * grads[t[1]]
        else:
            raise ValueError(t)
        regs.append(v)
        grads.append(g)
    return regs, grads


def poly_eval_b(coef, U):
    out = np.zeros(U.shape[0], dtype=complex)
    for t, c in coef.items():
        out = out + c * U[:, 0] ** t[0] * U[:, 1] ** t[1] * U[:, 2] ** t[2]
    return out


def main():
    a = sys.argv
    RM = G.load_rows(a[1])
    D = json.load(open(a[2]))
    H = [float(D['h'][b]) if a[3 + b] == '-' else float(a[3 + b]) for b in range(3)]
    outp = a[6]
    DC = int(os.environ.get('PK2_DC', '6'))
    DY = int(os.environ.get('PK2_DY', '2'))
    RADF = float(os.environ.get('PK2_RADF', '2.0'))
    NS = int(os.environ.get('PK2_NS', '512'))
    N = RM.NX
    p0 = list(RM.dz_p(D)) if hasattr(RM, 'dz_p') else [float(v) for v in D['p']]
    xc = np.array([complex(u, v) for u, v in D.get('xE', D.get('x'))])
    KP = N + 3
    body, outB = G.chart_body(RM, N)
    prog, out = buildProg1(N, body), buildOut1(N, outB)
    log('chart body %d ins (%d mul); program %d ins' % (len(body), sum(1 for t in body if t[0] == 'mul'), len(prog)))
    Hn, p0n = np.array(H), np.array(p0)
    cprog = varsP(N + 3) + body  # the chart program: inputs x_0 .. x_{N-1}, p_0, p_1, p_2, then the body (absolute registers)

    def FJ(Xb, U):
        """chart rows and x-Jacobians at the batch Xb (B, N), parameters p = p0 + H u for U (B, 3)"""
        B = Xb.shape[0]
        Pm = p0n[None, :] + Hn[None, :] * U
        env = [Xb[:, j] for j in range(N)] + [Pm[:, b].astype(complex) for b in range(3)]
        regs, grads = eval_batch(cprog, env, N, 0, B)
        return np.stack([regs[o] for o in outB], axis=1), np.stack([grads[o] for o in outB], axis=1)

    def newton_b(Xb, U, its=60):
        Xb = Xb.copy()
        for it in range(its):
            Fv, Jm = FJ(Xb, U)
            dx = np.linalg.solve(Jm, Fv[..., None])[..., 0]
            Xb = Xb - dx
            sc = np.maximum(1.0, np.max(np.abs(Xb), axis=1))
            if np.all(np.max(np.abs(dx), axis=1) <= 1e-15 * sc):
                break
        Fv, Jm = FJ(Xb, U)
        return Xb, np.max(np.abs(Fv), axis=1), Jm, it + 1
    X0, r0, _, it0 = newton_b(xc[None, :], np.zeros((1, 3)))
    x0 = X0[0]
    log('rows %s N %d  cell centre p %s  half-widths %s  centre zero res %.1e (%d its)' % (a[1], N, p0, H, r0[0], it0))
    nn = DC + 3
    gs = np.cos(np.pi * (np.arange(nn) + 0.5) / nn)
    U = np.array([[u0, u1, u2] for u0 in gs for u1 in gs for u2 in gs])
    Zb = np.tile(x0, (U.shape[0], 1))
    its = []
    for t in np.linspace(0, 1, 5)[1:]:
        Zb, rr, Jm, itn = newton_b(Zb, t * U)
        its.append(itn)
    worst = float(np.max(rr))
    Ys = np.linalg.inv(Jm)
    dmax = float(np.max(np.abs(Zb - x0[None, :])))
    log('node zeros solved: %d nodes, worst res %.1e, max |x - x0| %.3e, Newton its per step %s' % (U.shape[0], worst, dmax, its))
    if not np.all(np.isfinite(Zb)) or not worst < 1e-6 * max(1.0, float(np.max(np.abs(Zb)))):
        print('rc 2 (node solve failed)', flush=True)
        sys.exit(2)
    msC, msY = G.monos3(DC), G.monos3(DY)
    A = np.array([[nd[0] ** m[0] * nd[1] ** m[1] * nd[2] ** m[2] for m in msC] for nd in U])
    AY = np.array([[nd[0] ** m[0] * nd[1] ** m[1] * nd[2] ** m[2] for m in msY] for nd in U])
    solC = np.linalg.lstsq(A, Zb, rcond=None)[0]
    cen = [G.dy_poly({m: solC[i, l] for i, m in enumerate(msC)}) for l in range(N)]
    solY = np.linalg.lstsq(AY, Ys.reshape(U.shape[0], N * N), rcond=None)[0]
    Yd = [[G.dy_poly({m: solY[i, a_ * N + j] for i, m in enumerate(msY)}) for j in range(N)] for a_ in range(N)]
    pm = [{(0, 0, 0): p0[b], tuple(1 if i == b else 0 for i in range(3)): H[b]} for b in range(3)]
    pdy = [G.dy_poly({k: complex(v) for k, v in pm[b].items()}) for b in range(3)]
    pcs = [sorted(pdy[b][0].items()) for b in range(3)]
    rng = np.random.default_rng(5)
    corners = np.array([[(-1) ** (i & 1), (-1) ** ((i >> 1) & 1), (-1) ** ((i >> 2) & 1)] for i in range(8)], float)
    US = np.vstack([corners, rng.uniform(-1, 1, (max(NS, 8) - 8, 3))])
    BS = US.shape[0]
    Cb = np.stack([poly_eval_b(cen[l][2], US) for l in range(N)], axis=1)
    env = [poly_eval_b(pdy[b][2], US).real.astype(complex) for b in range(3)] + [np.zeros(BS, dtype=complex)] * N + \
        [Cb[:, l] for l in range(N)]
    regs, grads = eval_batch(prog, env, N, KP, BS)
    Fv = np.stack([regs[o] for o in out], axis=1)
    Jm = np.stack([grads[o] for o in out], axis=1)
    Yp = np.stack([np.stack([poly_eval_b(Yd[a_][j][2], US) for j in range(N)], axis=1) for a_ in range(N)], axis=1)
    Fmax = float(np.max(np.abs(Fv)))
    Ymax = np.max(np.abs(np.einsum('bij,bj->bi', Yp, Fv)), axis=0)
    Mmax = np.max(np.abs(np.eye(N)[None, :, :] - np.einsum('bij,bjk->bik', Yp, Jm)), axis=0)
    rho = float(np.max(np.abs(np.linalg.eigvals(Mmax))))
    r = np.linalg.solve(np.eye(N) - Mmax, Ymax) if rho < 1 else np.full(N, np.inf)
    log('float (%d samples): |F(c)| %.2e |YF| %.2e rho %.3g rmax %.2e' % (BS, Fmax, np.max(Ymax), rho, np.max(r)))
    if not rho < 1:
        print('rc 1 (float contraction fails)')
        sys.exit(1)
    radN = [max(1, int(np.ceil(RADF * r[l] * 2 ** SDATA))) for l in range(N)] * 2
    WD = int(os.environ.get('PK2_WD', '96'))
    ts6, tsY = MT.monos(6), MT.monos(DY)
    assert DC <= 6
    st6 = lambda dp: (XT.enc_stream(WD, ts6, dp[0]), XT.enc_stream(WD, ts6, dp[1]))  # noqa: E731
    stY = lambda dp: (XT.enc_stream(WD, tsY, dp[0]), XT.enc_stream(WD, tsY, dp[1]))  # noqa: E731
    par_st = [[] for _ in range(N)]
    lam_st = []
    cen_st = [[st6(cen[l])] for l in range(N)]
    Y_st = [[[stY(Yd[a_][j])] for j in range(N)] for a_ in range(N)]
    KR = MT.mk_kit(int(os.environ.get('PK2_LR', '6')), SDATA, 192)
    KM = MT.mk_kit(int(os.environ.get('PK2_LM', '2')), SDATA, 192)
    IR, IM = XT.MixI(KR), XT.MixI(KM)
    assert all(XT.inMF(KR, cs) for cs in pcs)
    parR = [XT.gparX(KR, cs) for cs in pcs] + [XT.gdataX(KR, WD, ts6, st) for st in par_st]
    parM = [XT.gparXM(KR, KM, cs) for cs in pcs] + [XT.gdataXM(KR, KM, WD, ts6, st) for st in par_st]
    cenR = [XT.gdataX(KR, WD, ts6, cen_st[l]) for l in range(N)]
    cenM = [XT.gdataXM(KR, KM, WD, ts6, cen_st[l]) for l in range(N)]
    YR = [[XT.gdataX(KR, WD, tsY, Y_st[a_][j]) for j in range(N)] for a_ in range(N)]
    YM = [[XT.gdataXM(KR, KM, WD, tsY, Y_st[a_][j]) for j in range(N)] for a_ in range(N)]
    OR, OM = XT.XOpsG(IR, 10), XT.XOpsG(IM, 6)
    Fx = X.resOuts(OR, parR + cenR, prog, out)
    log('exact residual pass: gmagN max %.3e' % (max(XT.gmagN(IR, t) for t in Fx) / 2.0 ** SDATA))
    ok_row, diag = False, {'worst': float('inf')}
    for it_r in range(4):
        envM = parM + [XT.gwiden(cenM[l], radN[l] + radN[N + l]) for l in range(N)]
        Sm = X.slopeOuts(OM, KP, N, envM, prog, out)
        diag = {}
        ok_row = XT.row_testG(IR, 10, IM, 6, N, YR, Fx, YM, Sm, radN, diag)
        Ar = np.array([diag['A'][a_] / 2.0 ** SDATA for a_ in range(2 * N)])
        Br = np.array([[diag['B'][(a_ % N, b_ % N)] / 2.0 ** SDATA for b_ in range(2 * N)] for a_ in range(2 * N)])
        rhoB = float(np.max(np.abs(np.linalg.eigvals(Br))))
        log('row test iter %d: %s worst %.4f; A max %.3e, B rho %.4f, radN max %.3e' % (
            it_r, ok_row, diag['worst'], np.max(Ar), rhoB, max(radN) / 2.0 ** SDATA))
        if ok_row or not rhoB < 1:
            break
        rnew = np.linalg.solve(np.eye(2 * N) - Br, Ar)
        radN = [max(1, int(np.ceil(1.3 * rnew[a_] * 2 ** SDATA)) + 1) for a_ in range(2 * N)]
    log('ROW TEST %s worst %.4f' % (ok_row, diag['worst']))
    RADMUL = float(os.environ.get('PK2_RADMUL', '1.0'))
    if ok_row and RADMUL > 1.0:
        radN2 = [int(np.ceil(RADMUL * r_)) for r_ in radN]
        envM2 = parM + [XT.gwiden(cenM[l], radN2[l] + radN2[N + l]) for l in range(N)]
        Sm2 = X.slopeOuts(OM, KP, N, envM2, prog, out)
        diag2 = {}
        ok2 = XT.row_testG(IR, 10, IM, 6, N, YR, Fx, YM, Sm2, radN2, diag2)
        log('RADMUL %.3g re-check: %s worst %.4f (radN max %.3e)' % (RADMUL, ok2, diag2['worst'], max(radN2) / 2.0 ** SDATA))
        if ok2:
            radN, diag = radN2, diag2
    rinN = None
    if ok_row:
        rinN = XT.rin_from_diag(SDATA, N, diag, radN)
        okr = XT.rin_testG(SDATA, N, lambda a_: diag['A'][a_], lambda a_, b_: diag['B'][(a_ % N, b_ % N)], radN, rinN)
        assert okr, 'inner-radius test failed on its own radii'
        log('INNER radii: max rin / rad %.4f (rin max %.3e, rad max %.3e)' % (
            max(rinN[a_] / radN[a_] for a_ in range(2 * N)), max(rinN) / 2.0 ** SDATA, max(radN) / 2.0 ** SDATA))
    res = dict(rows=os.path.abspath(a[1]), point=os.path.abspath(a[2]), N=N, p0=p0, H=H, DC=DC, DY=DY, radN=radN,
               row_ok=bool(ok_row), worst=diag['worst'], float_rho=rho, float_rmax=float(np.max(r)), rinN=rinN,
               RADMUL=float(os.environ.get('PK2_RADMUL', '1.0')))
    log('RESULT', json.dumps(res))
    cert = dict(res, engine='mixtm5', builder='XGSingleV1.buildProg1', params='ppoly', gen='pk2_gen1_v3', prog=prog, out=out,
                body=body, outB=outB, pcs=[[[list(t), int(c)] for t, c in cs] for cs in pcs],
                par_st=par_st, lam_st=lam_st, cen_st=[[list(p) for p in st] for st in cen_st],
                Y_st=[[[list(p) for p in ent] for ent in row] for row in Y_st], LR=KR.L.D, LM=KM.L.D, SDATA=SDATA, wd=WD, WD=WD)
    json.dump(cert, open(outp, 'x'))
    print('rc 0' if ok_row else 'rc 3 (exact test failed)', flush=True)
    if not ok_row:
        sys.exit(3)


if __name__ == '__main__':
    main()
